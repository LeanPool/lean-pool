/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p89 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool89` for the quad geo pool8p89 case. -/
noncomputable abbrev gPool8p89_pool89Part0000 : BasePool := (.leaf ⟨((1421, 6500, -7472), (9628,
    -2675, -496), (-2320, -7120, -6635)), 2, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0001 : BasePool := (.leaf ⟨((-6931, -580, 7192), (892,
    -9965, 56), (7160, 680, 6955)), 2, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0002 : BasePool := (.node gPool8p89_pool89Part0000
    gPool8p89_pool89Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0003 : BasePool := (.leaf ⟨((8525, 620, 5200), (-4756,
    5075, 7192), (-2192, -8600, 4619)), 2, 2, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0004 : BasePool := (.leaf ⟨((-2165, 8680, -4480), (1624,
    -4205, -8932), (-9632, -2660, -499)), 2, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0005 : BasePool := (.node gPool8p89_pool89Part0003
    gPool8p89_pool89Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0006 : BasePool := (.node gPool8p89_pool89Part0002
    gPool8p89_pool89Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0007 : BasePool := (.leaf ⟨((8459, -4360,
    3088), (4088, 9005, 1516), (-3440, -20, 9395)), 2, 3, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0008 : BasePool := (.leaf ⟨((2245, -5180, -8260),
    (-7756, -6085, 1708), (-5908, 6020, -5381)), 2, 3, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0009 : BasePool := (.node gPool8p89_pool89Part0007
    gPool8p89_pool89Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0010 : BasePool := (.leaf ⟨((7301, -6268,
    2740), (-6380, -7685, -580), (2468, -1324, -9605)), 2, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0011 : BasePool := (.leaf ⟨((-763, 6884,
    -7220), (1516, 7237, 6740), (9860, -580, -1595)), 2, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0012 : BasePool := (.node gPool8p89_pool89Part0010
    gPool8p89_pool89Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0013 : BasePool := (.node gPool8p89_pool89Part0009
    gPool8p89_pool89Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0014 : BasePool := (.node gPool8p89_pool89Part0006
    gPool8p89_pool89Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0015 : BasePool := (.leaf ⟨((3563, 6416, -6800), (-2384,
    -6413, -7300), (-9040, 4220, -755)), 2, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0016 : BasePool := (.leaf ⟨((13, 316, -10000), (-7484,
    6637,
    200), (6640, 7480, 245)), 2, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0017 : BasePool := (.node gPool8p89_pool89Part0015
    gPool8p89_pool89Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0018 : BasePool := (.leaf ⟨((2245, -9716, 812), (-9380,
    -1925, 2900), (-2660, -1412, -9541)), 2, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0019 : BasePool := (.leaf ⟨((5755, -7748, 2636), (-7340,
    -3461, 5852), (-3620, -5300, -7675)), 2, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0020 : BasePool := (.node gPool8p89_pool89Part0018
    gPool8p89_pool89Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0021 : BasePool := (.node gPool8p89_pool89Part0017
    gPool8p89_pool89Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0022 : BasePool := (.leaf ⟨((-245, -4280, -9040), (-200,
    9043, -4276), (10000, 76, -307)), 2, 5,
    21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0023 : BasePool := (.leaf ⟨((5755, 1420, 8060), (4700,
    7493,
    -4676), (-6700, 6476, 3643)), 2, 5, 23,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0024 : BasePool := (.node gPool8p89_pool89Part0022
    gPool8p89_pool89Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0025 : BasePool := (.leaf ⟨((3595, -9104, 2072), (-4880,
    -3725, -7900), (7960, 1828, -5779)), 2, 6,
    21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0026 : BasePool := (.leaf ⟨((5555, -7540, 3520), (-140,
    4147, 9104), (-8320, -5104, 2197)), 2, 6, 23,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0027 : BasePool := (.node gPool8p89_pool89Part0025
    gPool8p89_pool89Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0028 : BasePool := (.node gPool8p89_pool89Part0024
    gPool8p89_pool89Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0029 : BasePool := (.node gPool8p89_pool89Part0021
    gPool8p89_pool89Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0030 : BasePool := (.node gPool8p89_pool89Part0014
    gPool8p89_pool89Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0031 : BasePool := (.leaf ⟨((4235, 392, -9056), (-7880,
    -4781, -3892),
    (-4480, 8780, -1715)), 2, 6, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0032 : BasePool := (.leaf ⟨((5845, -4840, 6520), (5128,
    8429, 1660), (-6296,
    2372, 7405)), 3, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0033 : BasePool := (.node gPool8p89_pool89Part0031
    gPool8p89_pool89Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0034 : BasePool := (.leaf ⟨((-2933, 9440, -1544), (640,
    1805, 9820), (9544,
    2780, -1133)), 3, 2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0035 : BasePool := (.leaf ⟨((5645, 4480, -6940), (-6656,
    7445, -608), (4892, 4960,
    7181)), 3, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0036 : BasePool := (.node gPool8p89_pool89Part0034
    gPool8p89_pool89Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0037 : BasePool := (.node gPool8p89_pool89Part0033
    gPool8p89_pool89Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0038 : BasePool := (.leaf ⟨((-6349, -80, -7732), (2768,
    -9365, -2176),
    (-7220, -3520, 5965)), 3, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0039 : BasePool := (.leaf ⟨((7405, -6520, 1660), (6296,
    5845, -5128),
    (2372, 4840, 8429)), 3, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0040 : BasePool := (.node gPool8p89_pool89Part0038
    gPool8p89_pool89Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0041 : BasePool := (.leaf ⟨((-2989, -6248, 7220), (-8600,
    -1525,
    -4880), (4148, -7664, -4915)), 3, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0042 : BasePool := (.leaf ⟨((-8635, -308, -5044), (-5020,
    1669,
    8492), (580, 9860, -1595)), 3, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0043 : BasePool := (.node gPool8p89_pool89Part0041
    gPool8p89_pool89Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0044 : BasePool := (.node gPool8p89_pool89Part0040
    gPool8p89_pool89Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0045 : BasePool := (.node gPool8p89_pool89Part0037
    gPool8p89_pool89Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0046 : BasePool := (.leaf ⟨((1285, 7004,
    -7028), (8980, -3835, -2180), (-4220, -6028, -6779)), 3, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0047 : BasePool := (.leaf ⟨((-5995, -1856,
    -7792), (-4480, 8845, 1340), (6640, 4292, -6131)), 3, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0048 : BasePool := (.node gPool8p89_pool89Part0046
    gPool8p89_pool89Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0049 : BasePool := (.leaf ⟨((-2295,
    -2790, 9330), (-4770, 8679, 1422), (-8490, -4122, -3321)), 0, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0050 : BasePool := (.leaf ⟨((-1675,
    5600, -8120), (8512, -3341, -4060), (-4984, -7588, -4205)), 2, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0051 : BasePool := (.node gPool8p89_pool89Part0049
    gPool8p89_pool89Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0052 : BasePool := (.node gPool8p89_pool89Part0048
    gPool8p89_pool89Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0053 : BasePool := (.leaf ⟨((1141, 1088, 9880), (-9440,
    -2995, 1420), (3112, -9484, 685)), 3, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0054 : BasePool := (.leaf ⟨((1675, 5600, -8120), (7168,
    -6349, -2900), (-6776, -5332, -5075)), 3, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0055 : BasePool := (.node gPool8p89_pool89Part0053
    gPool8p89_pool89Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0056 : BasePool := (.leaf ⟨((133, 9956, -980), (-9644,
    -133,
    -2660), (-2660, 980, 9595)), 3, 4, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0057 : BasePool := (.leaf ⟨((-9605, 2540, 1180), (-1180,
    -7493, 6524), (2540, 6124, 7493)), 3, 6, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0058 : BasePool := (.node gPool8p89_pool89Part0056
    gPool8p89_pool89Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0059 : BasePool := (.node gPool8p89_pool89Part0055
    gPool8p89_pool89Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0060 : BasePool := (.node gPool8p89_pool89Part0052
    gPool8p89_pool89Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0061 : BasePool := (.node gPool8p89_pool89Part0045
    gPool8p89_pool89Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0062 : BasePool := (.node gPool8p89_pool89Part0030
    gPool8p89_pool89Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0063 : BasePool := (.leaf ⟨((-8855, -4462, -1334),
    (-2530,
    7015, -6670), (3910,
    -5566, -7337)), 3, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0064 : BasePool := (.leaf ⟨((-5075, -6380, -5800),
    (-7700,
    325, 6380), (-3880, 7700,
    -5075)), 2, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0065 : BasePool := (.node gPool8p89_pool89Part0063
    gPool8p89_pool89Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0066 : BasePool := (.leaf ⟨((-6989, 748, -7120), (-6380,
    -5165, 5720), (-3248,
    8536, 4085)), 2, 1, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0067 : BasePool := (.leaf ⟨((755, -1060, -9920), (-7132,
    6899, -1280), (6976, 7168,
    -235)), 2, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0068 : BasePool := (.node gPool8p89_pool89Part0066
    gPool8p89_pool89Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0069 : BasePool := (.node gPool8p89_pool89Part0065
    gPool8p89_pool89Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0070 : BasePool := (.leaf ⟨((1613, -4816, 8620), (7216,
    -5387, -4360),
    (6740, 6920, 2605)), 2, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0071 : BasePool := (.leaf ⟨((-755, 6976, -7132), (9920,
    -235, -1280), (-1060,
    -7168, -6899)), 2, 5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0072 : BasePool := (.node gPool8p89_pool89Part0070
    gPool8p89_pool89Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0073 : BasePool := (.leaf ⟨((3661, -7252, -5840), (2900,
    -5075, 8120),
    (-8848, -4664, 245)), 3, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0074 : BasePool := (.leaf ⟨((4045, 8240, -3980), (-1168,
    -3851, -9160),
    (-9076, 4168, -595)), 3, 4, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0075 : BasePool := (.node gPool8p89_pool89Part0073
    gPool8p89_pool89Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0076 : BasePool := (.node gPool8p89_pool89Part0072
    gPool8p89_pool89Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0077 : BasePool := (.node gPool8p89_pool89Part0069
    gPool8p89_pool89Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0078 : BasePool := (.leaf ⟨((1675, -3136, 9352),
    (1120, 9485, 2980), (-9800, 548, 1939)), 3, 5, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0079 : BasePool := (.leaf ⟨((-3245, -3688, 8716), (-9160,
    3541, -1912), (-2380, -8600, -4525)), 3, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0080 : BasePool := (.node gPool8p89_pool89Part0078
    gPool8p89_pool89Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0081 : BasePool := (.leaf ⟨((8005, 1100, -5900),
    (4420, 5573, 7036), (4060, -8236, 3973)), 3, 6, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0082 : BasePool := (.leaf ⟨((-5435, -7444, 3892), (8380,
    -5125, 1900), (580, 4292, 9019)), 3, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0083 : BasePool := (.node gPool8p89_pool89Part0081
    gPool8p89_pool89Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0084 : BasePool := (.node gPool8p89_pool89Part0080
    gPool8p89_pool89Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0085 : BasePool := (.leaf ⟨((-7979, 1672,
    -5800), (-5720, -5165, 6380), (-1928, 8404, 5075)), 2, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0086 : BasePool := (.leaf ⟨((-1555, 8060,
    -5720), (8060, -2317, -5456), (-5720, -5456, -6133)), 2, 5, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0087 : BasePool := (.node gPool8p89_pool89Part0085
    gPool8p89_pool89Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0088 : BasePool := (.leaf ⟨((2197,
    9104, 3520), (-5104, 4147, -7540), (-8320, -140, 5555)), 3, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0089 : BasePool := (.leaf ⟨((-2555, -8780,
    -4060), (-6820, 4613, -5684), (6860, 1316, -7163)), 2, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0090 : BasePool := (.node gPool8p89_pool89Part0088
    gPool8p89_pool89Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0091 : BasePool := (.node gPool8p89_pool89Part0087
    gPool8p89_pool89Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0092 : BasePool := (.node gPool8p89_pool89Part0084
    gPool8p89_pool89Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0093 : BasePool := (.node gPool8p89_pool89Part0077
    gPool8p89_pool89Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0094 : BasePool := (.leaf ⟨((-9293, -3424, 1420), (224,
    3307, 9440), (-3700, 8800, -2995)), 3, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0095 : BasePool := (.leaf ⟨((-4613, -1316, 8780), (5684,
    7163, 4060), (-6820, 6860, -2555)), 2, 4, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0096 : BasePool := (.node gPool8p89_pool89Part0094
    gPool8p89_pool89Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0097 : BasePool := (.leaf ⟨((2509, 5620, -7888), (6388,
    -7085, -3016), (-7280, -4280, -5365)), 2, 2, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0098 : BasePool := (.leaf ⟨((4883, -1240, 8644), (8680,
    -395, -4960), (956, 9920, 883)), 2, 2, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0099 : BasePool := (.node gPool8p89_pool89Part0097
    gPool8p89_pool89Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0100 : BasePool := (.node gPool8p89_pool89Part0096
    gPool8p89_pool89Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0101 : BasePool := (.leaf ⟨((9541, 2588, 1540), (-2900,
    9275, 2380), (-812, -2716, 9595)), 3, 1,
    17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0102 : BasePool := (.leaf ⟨((-5491, 7888, 2780), (-3920,
    -5365, 7480), (7388, 3016, 6035)), 3, 4, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0103 : BasePool := (.node gPool8p89_pool89Part0101
    gPool8p89_pool89Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0104 : BasePool := (.leaf ⟨((4617, 2850, -8406), (4794,
    -8775, -342), (-7470, -3870, -5415)), 0, 3,
    1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0105 : BasePool := (.leaf ⟨((-9, -6090, -7938), (-9870,
    1305, -990), (1638, 7830, -6009)), 0, 3, 5,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0106 : BasePool := (.node gPool8p89_pool89Part0104
    gPool8p89_pool89Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0107 : BasePool := (.node gPool8p89_pool89Part0103
    gPool8p89_pool89Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0108 : BasePool := (.node gPool8p89_pool89Part0100
    gPool8p89_pool89Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0109 : BasePool := (.leaf ⟨((-4617, 4794, -7470), (-2850,
    -8775, -3870), (-8406, 342,
    5415)), 0, 1, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0110 : BasePool := (.leaf ⟨((-1959, 162, -9810), (9162,
    3609, -1770), (3510, -9330,
    -855)), 0, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0111 : BasePool := (.node gPool8p89_pool89Part0109
    gPool8p89_pool89Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0112 : BasePool := (.leaf ⟨((6615, -4470, -6030), (6846,
    297, 7290), (-3078, -8946,
    3255)), 0, 4, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0113 : BasePool := (.leaf ⟨((-2199, 7218, 6570), (-6282,
    -6201, 4710), (7470, -3090,
    5895)), 0, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0114 : BasePool := (.node gPool8p89_pool89Part0112
    gPool8p89_pool89Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0115 : BasePool := (.node gPool8p89_pool89Part0111
    gPool8p89_pool89Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0116 : BasePool := (.leaf ⟨((-1431, -5310, 8358), (-9450,
    3255, 450),
    (-2958, -7830, -5481)), 0, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0117 : BasePool := (.leaf ⟨((-6139, 6548, -4420), (7900,
    5125, -3380),
    (52, -5564, -8315)), 1, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0118 : BasePool := (.node gPool8p89_pool89Part0116
    gPool8p89_pool89Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0119 : BasePool := (.leaf ⟨((-3923, -7064, -5900), (6136,
    2773,
    -7400), (6860, -6520, 3245)), 1, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0120 : BasePool := (.leaf ⟨((7795, 6160, 1180), (5872,
    -7829, 2080),
    (2204, -928, -9715)), 1, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0121 : BasePool := (.node gPool8p89_pool89Part0119
    gPool8p89_pool89Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0122 : BasePool := (.node gPool8p89_pool89Part0118
    gPool8p89_pool89Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0123 : BasePool := (.node gPool8p89_pool89Part0115
    gPool8p89_pool89Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0124 : BasePool := (.node gPool8p89_pool89Part0108
    gPool8p89_pool89Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0125 : BasePool := (.node gPool8p89_pool89Part0093
    gPool8p89_pool89Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0126 : BasePool := (.node gPool8p89_pool89Part0062
    gPool8p89_pool89Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0127 : BasePool := (.leaf ⟨((6101, -2632, -7480), (1240,
    -9005, 4180), (-7832, -3476, -5165)), 1, 1, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0128 : BasePool := (.leaf ⟨((-8813, -584, -4700), (-4616,
    -1163, 8800), (-1060, 9920, 755)), 1, 1, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0129 : BasePool := (.node gPool8p89_pool89Part0127
    gPool8p89_pool89Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0130 : BasePool := (.leaf ⟨((-7693, 2000, -6076), (6160,
    -245, -7880), (-1724, -9800, -1043)), 1, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0131 : BasePool := (.leaf ⟨((6541, -2660, -7088), (5788,
    7795, 2416), (4880, -5680, 6635)), 1, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0132 : BasePool := (.node gPool8p89_pool89Part0130
    gPool8p89_pool89Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0133 : BasePool := (.node gPool8p89_pool89Part0129
    gPool8p89_pool89Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0134 : BasePool := (.leaf ⟨((3245, -2380, -9160), (8716,
    4525, 1912), (3688, -8600, 3541)), 1, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0135 : BasePool := (.leaf ⟨((6293, 6800, 3776), (2320,
    2995,
    -9260), (-7424, 6700, 307)), 1, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0136 : BasePool := (.node gPool8p89_pool89Part0134
    gPool8p89_pool89Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0137 : BasePool := (.leaf ⟨((-7181, 4960, -4892), (-608,
    -7445, -6656), (-6940, -4480, 5645)), 1, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0138 : BasePool := (.leaf ⟨((8939, -640, 4448), (-2048,
    -9395, 2764), (4000, -3380, -8525)), 1, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0139 : BasePool := (.node gPool8p89_pool89Part0137
    gPool8p89_pool89Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0140 : BasePool := (.node gPool8p89_pool89Part0136
    gPool8p89_pool89Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0141 : BasePool := (.node gPool8p89_pool89Part0133
    gPool8p89_pool89Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0142 : BasePool := (.leaf ⟨((-725, -1880, -9800), (9976,
    -365, -668), (-232, -9820, 1901)),
    1, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0143 : BasePool := (.leaf ⟨((-8149, 4040, -4168), (-232,
    -7405, -6724), (-5800, -5380, 6125)), 1,
    3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0144 : BasePool := (.node gPool8p89_pool89Part0142
    gPool8p89_pool89Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0145 : BasePool := (.leaf ⟨((9467, 3044, 1100), (1844,
    -7867, 5900), (2660, -5380, -8005)),
    1, 4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0146 : BasePool := (.leaf ⟨((5261, 6752, 5180), (-2080,
    -4885, 8480), (8252, -5536, -1165)), 1, 4,
    3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0147 : BasePool := (.node gPool8p89_pool89Part0145
    gPool8p89_pool89Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0148 : BasePool := (.node gPool8p89_pool89Part0144
    gPool8p89_pool89Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0149 : BasePool := (.leaf ⟨((2245, -3500, 9100), (-5180,
    7483, 4156), (-8260, -5644,
    -133)), 1, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0150 : BasePool := (.leaf ⟨((-4795, 4820, 7340), (5380,
    -4997, 6796), (6940, 7204, -197)),
    1, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0151 : BasePool := (.node gPool8p89_pool89Part0149
    gPool8p89_pool89Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0152 : BasePool := (.leaf ⟨((3445, -1856, 9208), (2080,
    9715, 1180), (-9160, 1508, 3731)),
    1, 6, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0153 : BasePool := (.leaf ⟨((-3245, -1100, 9400), (-2380,
    -9523, -1936), (9160, -2864, 2827)), 1, 6,
    4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0154 : BasePool := (.node gPool8p89_pool89Part0152
    gPool8p89_pool89Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0155 : BasePool := (.node gPool8p89_pool89Part0151
    gPool8p89_pool89Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0156 : BasePool := (.node gPool8p89_pool89Part0148
    gPool8p89_pool89Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0157 : BasePool := (.node gPool8p89_pool89Part0141
    gPool8p89_pool89Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0158 : BasePool := (.leaf ⟨((365, 2696, -9628), (6280,
    7435,
    2320),
    (7780, -6128, -1421)), 1, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0159 : BasePool := (.leaf ⟨((2885, -1828, 9404), (-9580,
    -571, 2828), (20,
    -9820, -1915)), 1, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0160 : BasePool := (.node gPool8p89_pool89Part0158
    gPool8p89_pool89Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0161 : BasePool := (.leaf ⟨((6955, 7192, -56), (7160,
    -6931,
    -892), (-680,
    580, -9965)), 1, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0162 : BasePool := (.leaf ⟨((-4435, -8968, -76), (-5320,
    2699, -8032), (7220, -3520,
    -5965)), 1, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0163 : BasePool := (.node gPool8p89_pool89Part0161
    gPool8p89_pool89Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0164 : BasePool := (.node gPool8p89_pool89Part0160
    gPool8p89_pool89Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0165 : BasePool := (.leaf ⟨((2555, 9572, -1396), (9460,
    -2171, 2428),
    (2020, -1940, -9605)), 1, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0166 : BasePool := (.leaf ⟨((2605, 9580, -1240), (1684,
    -1715, -9712),
    (-9512, 2320, -2059)), 2, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0167 : BasePool := (.node gPool8p89_pool89Part0165
    gPool8p89_pool89Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0168 : BasePool := (.leaf ⟨((-187, -1540, -9884), (-2380,
    -9595,
    1540), (-9716, 2380, -187)), 2, 3, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0169 : BasePool := (.leaf ⟨((3307, 1120, -9376), (4640,
    -8845, 580),
    (-8224, -4540, -3443)), 2, 3, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0170 : BasePool := (.node gPool8p89_pool89Part0168
    gPool8p89_pool89Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0171 : BasePool := (.node gPool8p89_pool89Part0167
    gPool8p89_pool89Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0172 : BasePool := (.node gPool8p89_pool89Part0164
    gPool8p89_pool89Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0173 : BasePool := (.leaf ⟨((8429, -1660, 5128),
    (2372, -7405, -6296), (4840, 6520, -5845)), 2, 3, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0174 : BasePool := (.leaf ⟨((-3667, 8756, 3160),
    (6644, 83, 7480), (6520, 4840, -5845)), 2, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0175 : BasePool := (.node gPool8p89_pool89Part0173
    gPool8p89_pool89Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0176 : BasePool := (.leaf ⟨((-1915, 20, 9820),
    (5348, -8389, 1060), (8236, 5452, 1595)), 2, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0177 : BasePool := (.leaf ⟨((-6971, -7172, 260), (3980,
    -4165, -8180), (5972, -5596, 5755)), 2, 4, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0178 : BasePool := (.node gPool8p89_pool89Part0176
    gPool8p89_pool89Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0179 : BasePool := (.node gPool8p89_pool89Part0175
    gPool8p89_pool89Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0180 : BasePool := (.leaf ⟨((-3451, -8932,
    -2900), (-8780, 4165, -2380), (3332, 1724, -9275)), 2, 4, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0181 : BasePool := (.leaf ⟨((1555, 9640, 2180),
    (-5240, -1067, 8456), (8380, -2456, 4883)), 2, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0182 : BasePool := (.node gPool8p89_pool89Part0180
    gPool8p89_pool89Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0183 : BasePool := (.leaf ⟨((-6805, -304,
    -7328), (7120, 2125, -6700), (1760, -9772, -1229)), 2, 6, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0184 : BasePool := (.leaf ⟨((-685, 8756,
    4792), (-8180, -3245, 4760), (5720, -3592, 7381)), 2, 6, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0185 : BasePool := (.node gPool8p89_pool89Part0183
    gPool8p89_pool89Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0186 : BasePool := (.node gPool8p89_pool89Part0182
    gPool8p89_pool89Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0187 : BasePool := (.node gPool8p89_pool89Part0179
    gPool8p89_pool89Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0188 : BasePool := (.node gPool8p89_pool89Part0172
    gPool8p89_pool89Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0189 : BasePool := (.node gPool8p89_pool89Part0157
    gPool8p89_pool89Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0190 : BasePool := (.leaf ⟨((1421, 928, 9860), (8320,
    -5515,
    -680), (5372, 8296, -1555)), 3, 1, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0191 : BasePool := (.leaf ⟨((2005, -7960, -5720), (-2552,
    -6061, 7540), (-9464, -52, -3245)), 3, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0192 : BasePool := (.node gPool8p89_pool89Part0190
    gPool8p89_pool89Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0193 : BasePool := (.leaf ⟨((7795, 2660, 5680), (-5788,
    6541, 4880), (-2416, -7088, 6635)), 3, 1, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0194 : BasePool := (.leaf ⟨((4907, -824, -8680), (-3176,
    9107, -2660), (8120, 4060, 4205)), 3, 1, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0195 : BasePool := (.node gPool8p89_pool89Part0193
    gPool8p89_pool89Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0196 : BasePool := (.node gPool8p89_pool89Part0192
    gPool8p89_pool89Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0197 : BasePool := (.leaf ⟨((4165, 6020, 6820), (-6508,
    -3269, 6860), (6356, -7292, 2555)), 3, 1,
    17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0198 : BasePool := (.leaf ⟨((-1525, 400, -9880), (-3952,
    9139, 980), (9064, 4052, -1235)), 3, 1, 19,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0199 : BasePool := (.node gPool8p89_pool89Part0197
    gPool8p89_pool89Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0200 : BasePool := (.leaf ⟨((8243, 5524, 1280), (3476,
    -6707, 6560), (4480, -4960, -7445)), 3, 1, 24,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0201 : BasePool := (.leaf ⟨((-1229, -6700, -7328), (9772,
    -2125, 304), (-1760, -7120, 6805)), 3, 3, 2,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0202 : BasePool := (.node gPool8p89_pool89Part0200
    gPool8p89_pool89Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0203 : BasePool := (.node gPool8p89_pool89Part0199
    gPool8p89_pool89Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0204 : BasePool := (.node gPool8p89_pool89Part0196
    gPool8p89_pool89Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0205 : BasePool := (.leaf ⟨((-1291, 9040, 4088), (-8912,
    755, -4484), (-4360, -4220,
    7955)), 3, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0206 : BasePool := (.leaf ⟨((3221, -8000, 5072), (9472,
    2675, -1796), (80, 5380, 8435)), 3,
    3, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0207 : BasePool := (.node gPool8p89_pool89Part0205
    gPool8p89_pool89Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0208 : BasePool := (.leaf ⟨((-9043, -4280, -76), (-200,
    245,
    10000), (-4276, 9040, -307)), 3,
    3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0209 : BasePool := (.leaf ⟨((-9901, -140, -1432), (1268,
    -5555, -8224), (-680, -8320, 5515)), 3, 3,
    16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0210 : BasePool := (.node gPool8p89_pool89Part0208
    gPool8p89_pool89Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0211 : BasePool := (.node gPool8p89_pool89Part0207
    gPool8p89_pool89Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0212 : BasePool := (.leaf ⟨((-3973, 4060, -8236), (6740,
    -4805, -5620), (-6236, -7780,
    -827)), 3, 3, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0213 : BasePool := (.leaf ⟨((811, 1352, 9880), (9880,
    1235,
    -980), (-1352, 9836, -1235)),
    3, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0214 : BasePool := (.node gPool8p89_pool89Part0212
    gPool8p89_pool89Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0215 : BasePool := (.leaf ⟨((-1043, 1724, -9800), (6076,
    -7693, -2000), (-7880, -6160,
    -245)), 3, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0216 : BasePool := (.leaf ⟨((-3451, 4468, -8260), (4060,
    8645, 2980), (8468, -2324,
    -4795)), 3, 4, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0217 : BasePool := (.node gPool8p89_pool89Part0215
    gPool8p89_pool89Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0218 : BasePool := (.node gPool8p89_pool89Part0214
    gPool8p89_pool89Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0219 : BasePool := (.node gPool8p89_pool89Part0211
    gPool8p89_pool89Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0220 : BasePool := (.node gPool8p89_pool89Part0204
    gPool8p89_pool89Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0221 : BasePool := (.leaf ⟨((6469, -892, -7580), (-5300,
    -7675, -3620), (-5492, 6356, -5435)), 3, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0222 : BasePool := (.leaf ⟨((-6779, -6028, -4220), (2180,
    3835, -8980), (7028, -7004, -1285)), 3, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0223 : BasePool := (.node gPool8p89_pool89Part0221
    gPool8p89_pool89Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0224 : BasePool := (.leaf ⟨((4469, 1408, 8840),
    (-4000, -8525, 3380), (8008, -5044, -3245)), 3, 4, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0225 : BasePool := (.leaf ⟨((-3277, 8236, 4640),
    (5036, 5677, -6520), (-8000, 200, -6005)), 3, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0226 : BasePool := (.node gPool8p89_pool89Part0224
    gPool8p89_pool89Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0227 : BasePool := (.node gPool8p89_pool89Part0223
    gPool8p89_pool89Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0228 : BasePool := (.leaf ⟨((5491,
    5312, 6460), (-5600, 8075, -1880), (-6212, -2584, 7405)), 3, 4, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0229 : BasePool := (.leaf ⟨((-1555, 4420,
    8840), (4420, -7693, 4624), (8840, 4624, -757)), 3, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0230 : BasePool := (.node gPool8p89_pool89Part0228
    gPool8p89_pool89Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0231 : BasePool := (.leaf ⟨((-3245, 3380,
    -8840), (9100, -1453, -3896), (-2600, -9304, -2603)), 3, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0232 : BasePool := (.leaf ⟨((-3475, 5788,
    -7384), (4700, -5741, -6712), (-8120, -5800, -725)), 3, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0233 : BasePool := (.node gPool8p89_pool89Part0231
    gPool8p89_pool89Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0234 : BasePool := (.node gPool8p89_pool89Part0230
    gPool8p89_pool89Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0235 : BasePool := (.node gPool8p89_pool89Part0227
    gPool8p89_pool89Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0236 : BasePool := (.leaf ⟨((6355, -340, 7720), (-4820,
    -7987, 3616), (6040, -6016, -5237)), 3, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0237 : BasePool := (.leaf ⟨((-5125, -7844, -3508), (3380,
    1915, -9220), (7900, -5908, 1669)), 3, 6, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0238 : BasePool := (.node gPool8p89_pool89Part0236
    gPool8p89_pool89Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0239 : BasePool := (.leaf ⟨((827, 8236, 5620), (-6236,
    -3973, 6740), (7780, -4060, 4805)), 4, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0240 : BasePool := (.leaf ⟨((2675, -6500, 7120), (3172,
    7571, 5720), (-9104, 728, 4085)), 4, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0241 : BasePool := (.node gPool8p89_pool89Part0239
    gPool8p89_pool89Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0242 : BasePool := (.node gPool8p89_pool89Part0238
    gPool8p89_pool89Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0243 : BasePool := (.leaf ⟨((3221, -5072, -8000), (-80,
    8435, -5380), (9472, 1796, 2675)), 4, 1, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0244 : BasePool := (.leaf ⟨((-6349, 3568, -6860), (5840,
    -3605, -7280), (-5068, -8624, 205)), 4, 1, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0245 : BasePool := (.node gPool8p89_pool89Part0243
    gPool8p89_pool89Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0246 : BasePool := (.leaf ⟨((4421, -5972, 6700), (-2660,
    -8005, -5380), (8572, 596, -5125)), 4, 1, 17,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0247 : BasePool := (.leaf ⟨((5755, 8180, 260), (5596,
    -4165,
    7172), (5972, -3980, -6971)), 4, 3, 2,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0248 : BasePool := (.node gPool8p89_pool89Part0246
    gPool8p89_pool89Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0249 : BasePool := (.node gPool8p89_pool89Part0245
    gPool8p89_pool89Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0250 : BasePool := (.node gPool8p89_pool89Part0242
    gPool8p89_pool89Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0251 : BasePool := (.node gPool8p89_pool89Part0235
    gPool8p89_pool89Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0252 : BasePool := (.node gPool8p89_pool89Part0220
    gPool8p89_pool89Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0253 : BasePool := (.node gPool8p89_pool89Part0189
    gPool8p89_pool89Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0254 : BasePool := (.node gPool8p89_pool89Part0126
    gPool8p89_pool89Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0255 : BasePool := (.leaf ⟨((757, 80, -9976), (8240,
    -5645, 580), (-5624, -8260, -493)), 4, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0256 : BasePool := (.leaf ⟨((-4421, 2660, -8572), (-5972,
    -8005,
    596), (-6700, 5380, 5125)), 4, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0257 : BasePool := (.node gPool8p89_pool89Part0255
    gPool8p89_pool89Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0258 : BasePool := (.leaf ⟨((3973, -2740, -8764), (580,
    9605,
    -2740), (9164, 580, 3973)), 4, 3, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0259 : BasePool := (.leaf ⟨((6005, 6280, 4960), (-7624,
    2605, 5932),
    (2432, -7340, 6349)), 4, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0260 : BasePool := (.node gPool8p89_pool89Part0258
    gPool8p89_pool89Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0261 : BasePool := (.node gPool8p89_pool89Part0257
    gPool8p89_pool89Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0262 : BasePool := (.leaf ⟨((-5459, 1100, 8312), (3788,
    -8525, 3616), (7480, 5120, 4235)), 4, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0263 : BasePool := (.leaf ⟨((-8525, 3380, -4000), (2764,
    9395,
    2048), (4448, 640, -8939)), 4, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0264 : BasePool := (.node gPool8p89_pool89Part0262
    gPool8p89_pool89Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0265 : BasePool := (.leaf ⟨((-365, -6280, -7780), (2696,
    7435,
    -6128), (9628, -2320, 1421)), 4, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0266 : BasePool := (.leaf ⟨((-9019, -3380, -2708),
    (-1508,
    8315,
    -5356), (4060, -4420, -8005)), 4, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0267 : BasePool := (.node gPool8p89_pool89Part0265
    gPool8p89_pool89Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0268 : BasePool := (.node gPool8p89_pool89Part0264
    gPool8p89_pool89Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0269 : BasePool := (.node gPool8p89_pool89Part0261
    gPool8p89_pool89Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0270 : BasePool := (.leaf ⟨((499, -700,
    9968), (-7868, 6125, 824), (-6160, -7880, -245)), 4, 3, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0271 : BasePool := (.leaf ⟨((-6293, -2320,
    7424), (-6800, -2995, -6700), (3776, -9260, 307)), 4, 3, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0272 : BasePool := (.node gPool8p89_pool89Part0270
    gPool8p89_pool89Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0273 : BasePool := (.leaf ⟨((-6133,
    -5456, -5720), (5456, 2317, -8060), (5720, -8060, 1555)), 4, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0274 : BasePool := (.leaf ⟨((-6125, -700,
    7880), (1412, 9709, 1960), (-7784, 2312, -5845)), 4, 4, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0275 : BasePool := (.node gPool8p89_pool89Part0273
    gPool8p89_pool89Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0276 : BasePool := (.node gPool8p89_pool89Part0272
    gPool8p89_pool89Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0277 : BasePool := (.leaf ⟨((8819, 2608, 3940), (400,
    -8725,
    4880), (4708, -4144, -7795)), 4, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0278 : BasePool := (.leaf ⟨((-5621, -8272, -280), (-6160,
    3955, 6820), (-5528, 4004, -7315)), 4, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0279 : BasePool := (.node gPool8p89_pool89Part0277
    gPool8p89_pool89Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0280 : BasePool := (.leaf ⟨((-6317, 4556, -6280), (-7756,
    -3917, 4960), (-200, 8000, 6005)), 4, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0281 : BasePool := (.leaf ⟨((5165, 7480, 4180), (7832,
    -6101, 1240), (3476, 2632, -9005)), 4, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0282 : BasePool := (.node gPool8p89_pool89Part0280
    gPool8p89_pool89Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0283 : BasePool := (.node gPool8p89_pool89Part0279
    gPool8p89_pool89Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0284 : BasePool := (.node gPool8p89_pool89Part0276
    gPool8p89_pool89Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0285 : BasePool := (.node gPool8p89_pool89Part0269
    gPool8p89_pool89Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0286 : BasePool := (.leaf ⟨((-133, 5644, 8260), (4156,
    -7483, 5180), (9100, 3500, -2245)),
    4, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0287 : BasePool := (.leaf ⟨((-3973, -6236, -6740), (8236,
    827, -5620), (4060, -7780, 4805)), 4, 4,
    9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0288 : BasePool := (.node gPool8p89_pool89Part0286
    gPool8p89_pool89Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0289 : BasePool := (.leaf ⟨((1555, 260, -9880), (-9412,
    3091, -1400), (3016, 9512, 725)), 4, 4,
    12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0290 : BasePool := (.leaf ⟨((-3115, 5320, -7880), (9368,
    301, -3500), (-1624, -8468, -5075)), 4, 4, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0291 : BasePool := (.node gPool8p89_pool89Part0289
    gPool8p89_pool89Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0292 : BasePool := (.node gPool8p89_pool89Part0288
    gPool8p89_pool89Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0293 : BasePool := (.leaf ⟨((-365, -6280, -7780), (-8488,
    4309, -3080), (5284, 6488,
    -5485)), 4, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0294 : BasePool := (.leaf ⟨((5621, -5528, 6160), (-280,
    7315, 6820), (-8272, -4004,
    3955)), 4, 4, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0295 : BasePool := (.node gPool8p89_pool89Part0293
    gPool8p89_pool89Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0296 : BasePool := (.leaf ⟨((1939, -9352, -2980), (9800,
    1675, 1120), (-548,
    -3136, 9485)), 4, 4, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0297 : BasePool := (.leaf ⟨((3541, -3688, 8600), (9160,
    3245, -2380), (-1912, 8716,
    4525)), 4, 4, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0298 : BasePool := (.node gPool8p89_pool89Part0296
    gPool8p89_pool89Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0299 : BasePool := (.node gPool8p89_pool89Part0295
    gPool8p89_pool89Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0300 : BasePool := (.node gPool8p89_pool89Part0292
    gPool8p89_pool89Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0301 : BasePool := (.leaf ⟨((1331, 8992, 4180), (5120,
    -4235,
    7480), (8492, 1144, -5165)), 4, 4, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0302 : BasePool := (.leaf ⟨((-8525, -1172, -5104),
    (-1900,
    9779,
    928), (4880, 1760, -8555)), 2, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0303 : BasePool := (.node gPool8p89_pool89Part0301
    gPool8p89_pool89Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0304 : BasePool := (.leaf ⟨((-8315, 5116, -2188), (1420,
    5755,
    8060), (5380, 6388, -5509)), 2, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0305 : BasePool := (.leaf ⟨((-8467, 3256, 4220), (-1256,
    -8917, 4360),
    (5180, 3160, 7955)), 3, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0306 : BasePool := (.node gPool8p89_pool89Part0304
    gPool8p89_pool89Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0307 : BasePool := (.node gPool8p89_pool89Part0303
    gPool8p89_pool89Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0308 : BasePool := (.leaf ⟨((-6635, 6128, -4304), (5680,
    371,
    -8228), (-4880, -7900, -3725)), 3, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0309 : BasePool := (.leaf ⟨((-5365, -7480, -3920),
    (-6728,
    979,
    7340), (-5104, 6572, -5555)), 2, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0310 : BasePool := (.node gPool8p89_pool89Part0308
    gPool8p89_pool89Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0311 : BasePool := (.leaf ⟨((-9715, -1180, 2080), (1508,
    3731, 9160), (-1856, 9208, -3445)), 2, 4, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0312 : BasePool := (.leaf ⟨((-4045, -9040, 1420), (6128,
    -3829, -6920), (6796, -1928, 7085)), 2, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0313 : BasePool := (.node gPool8p89_pool89Part0311
    gPool8p89_pool89Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0314 : BasePool := (.node gPool8p89_pool89Part0310
    gPool8p89_pool89Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0315 : BasePool := (.node gPool8p89_pool89Part0307
    gPool8p89_pool89Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0316 : BasePool := (.node gPool8p89_pool89Part0300
    gPool8p89_pool89Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0317 : BasePool := (.node gPool8p89_pool89Part0285
    gPool8p89_pool89Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0318 : BasePool := (.leaf ⟨((-3255, 9198, -2214), (7830,
    1305, -6090), (-5310, -3714, -7623)), 0, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0319 : BasePool := (.leaf ⟨((9395, 332, 3424), (2740,
    5299,
    -8032), (-2080, 8480, 4885)), 2, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0320 : BasePool := (.node gPool8p89_pool89Part0318
    gPool8p89_pool89Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0321 : BasePool := (.leaf ⟨((-1211, -9748, 1900), (-5380,
    -965, -8380), (8348, -2036, -5125)), 3, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0322 : BasePool := (.leaf ⟨((3835, -8980, -2180), (7748,
    4411, -4540), (5036, 52, 8645)), 3, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0323 : BasePool := (.node gPool8p89_pool89Part0321
    gPool8p89_pool89Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0324 : BasePool := (.node gPool8p89_pool89Part0320
    gPool8p89_pool89Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0325 : BasePool := (.leaf ⟨((8693, -3224, -3760), (-4376,
    -8557, -2780), (-2320, 4060, -8845)), 3, 4, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0326 : BasePool := (.leaf ⟨((6157, -7876, 400), (4924,
    3443,
    -8000), (6160, 5120, 5995)), 3, 4, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0327 : BasePool := (.node gPool8p89_pool89Part0325
    gPool8p89_pool89Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0328 : BasePool := (.leaf ⟨((-1555, 9640, 2180), (9512,
    2059, -2320), (-2684, 1712, -9485)), 3, 4, 23,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0329 : BasePool := (.leaf ⟨((-6955, 4840, 5320), (-6712,
    -1709, -7220), (-2584, -8588, 4435)), 4, 4, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0330 : BasePool := (.node gPool8p89_pool89Part0328
    gPool8p89_pool89Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0331 : BasePool := (.node gPool8p89_pool89Part0327
    gPool8p89_pool89Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0332 : BasePool := (.node gPool8p89_pool89Part0324
    gPool8p89_pool89Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0333 : BasePool := (.leaf ⟨((2995, 9460, -1280), (7412,
    -1459, 6560), (6016, -2912,
    -7445)), 1, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0334 : BasePool := (.leaf ⟨((-6061, 7948, 440), (7540,
    5555,
    3520), (2552, 2464, -9355)),
    3, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0335 : BasePool := (.node gPool8p89_pool89Part0333
    gPool8p89_pool89Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0336 : BasePool := (.leaf ⟨((-2059, 9712, -1240), (-2320,
    -1715, -9580), (-9512, -1684,
    2605)), 3, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0337 : BasePool := (.leaf ⟨((725, -9880, -1400), (-9976,
    -685, -332), (232, 1420, -9901)),
    2, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0338 : BasePool := (.node gPool8p89_pool89Part0336
    gPool8p89_pool89Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0339 : BasePool := (.node gPool8p89_pool89Part0335
    gPool8p89_pool89Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0340 : BasePool := (.leaf ⟨((3321, -8490, 4122), (-9330,
    -2295, 2790), (-1422,
    -4770, -8679)), 0, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0341 : BasePool := (.leaf ⟨((8845, -4480, 1340), (2320,
    1715, -9580), (4060, 8780,
    2555)), 4, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0342 : BasePool := (.node gPool8p89_pool89Part0340
    gPool8p89_pool89Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0343 : BasePool := (.leaf ⟨((-8725, -4880, -400), (400,
    -1525, 9880), (-4880,
    8600, 1525)), 3, 0, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0344 : BasePool := (.leaf ⟨((-7911, -3930, 4698), (5790,
    -2295, 7830), (-1998, 8910,
    4089)), 0, 3, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0345 : BasePool := (.node gPool8p89_pool89Part0343
    gPool8p89_pool89Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0346 : BasePool := (.node gPool8p89_pool89Part0342
    gPool8p89_pool89Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0347 : BasePool := (.node gPool8p89_pool89Part0339
    gPool8p89_pool89Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0348 : BasePool := (.node gPool8p89_pool89Part0332
    gPool8p89_pool89Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0349 : BasePool := (.leaf ⟨((1575, 9870, 450), (9222,
    -1305,
    -3654), (-3546, 990, -9303)), 0, 2, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0350 : BasePool := (.leaf ⟨((8505, -4470, -2790), (-1038,
    -6615,
    7434), (-5166, -6030, -6087)), 0, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0351 : BasePool := (.node gPool8p89_pool89Part0349
    gPool8p89_pool89Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0352 : BasePool := (.leaf ⟨((-6293, -7424, 2320), (-6976,
    6707, 2540), (-3440, -20, -9395)), 1, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0353 : BasePool := (.leaf ⟨((-6773, 7336, 640), (7064,
    6227,
    3380), (2080, 2740, -9395)), 1, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0354 : BasePool := (.node gPool8p89_pool89Part0352
    gPool8p89_pool89Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0355 : BasePool := (.node gPool8p89_pool89Part0351
    gPool8p89_pool89Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0356 : BasePool := (.leaf ⟨((10003, -200, 4), (-200,
    -9995, 400), (-4, -400, -9997)), 1, 2, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0357 : BasePool := (.leaf ⟨((-5515, 680, -8320), (8296,
    1555,
    -5372), (928, -9860, -1421)), 1, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0358 : BasePool := (.node gPool8p89_pool89Part0356
    gPool8p89_pool89Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0359 : BasePool := (.leaf ⟨((9107, 824, -4060), (-3176,
    -4907, -8120), (-2660, 8680, -4205)), 1, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0360 : BasePool := (.leaf ⟨((7163, 1316, 6860), (5684,
    4613,
    -6820), (-4060, 8780, 2555)), 1, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0361 : BasePool := (.node gPool8p89_pool89Part0359
    gPool8p89_pool89Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0362 : BasePool := (.node gPool8p89_pool89Part0358
    gPool8p89_pool89Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0363 : BasePool := (.node gPool8p89_pool89Part0355
    gPool8p89_pool89Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0364 : BasePool := (.leaf ⟨((1925, 2900,
    9380), (1412, -9541, 2660), (9716, 812, -2245)), 1, 4, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0365 : BasePool := (.leaf ⟨((-7955, 4360, -4220),
    (3160, 8917, 3256), (5180, 1256, -8467)), 1, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0366 : BasePool := (.node gPool8p89_pool89Part0364
    gPool8p89_pool89Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0367 : BasePool := (.leaf ⟨((3605, 7280, 5840),
    (-5840, 6643, -4676), (-7280, -1724, 6643)), 1, 5, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0368 : BasePool := (.leaf ⟨((-1595, -6740, -7220),
    (-580, -7237, 6884), (-9860, 1516, 763)), 1, 5, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0369 : BasePool := (.node gPool8p89_pool89Part0367
    gPool8p89_pool89Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0370 : BasePool := (.node gPool8p89_pool89Part0366
    gPool8p89_pool89Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0371 : BasePool := (.leaf ⟨((-7181,
    -608, -6940), (-4960, 7445, 4480), (4892, 6656, -5645)), 2, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0372 : BasePool := (.leaf ⟨((9979, -428,
    -580), (700, 7675, 6380), (172, -6404, 7685)), 2, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0373 : BasePool := (.node gPool8p89_pool89Part0371
    gPool8p89_pool89Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0374 : BasePool := (.leaf ⟨((5075, 3500,
    -7880), (-8468, 301, -5320), (-1624, 9368, 3115)), 2, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0375 : BasePool := (.leaf ⟨((7819, 4792, -4000),
    (-5240, 1555, -8380), (-3392, 8644, 3725)), 2, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0376 : BasePool := (.node gPool8p89_pool89Part0374
    gPool8p89_pool89Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0377 : BasePool := (.node gPool8p89_pool89Part0373
    gPool8p89_pool89Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0378 : BasePool := (.node gPool8p89_pool89Part0370
    gPool8p89_pool89Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0379 : BasePool := (.node gPool8p89_pool89Part0363
    gPool8p89_pool89Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0380 : BasePool := (.node gPool8p89_pool89Part0348
    gPool8p89_pool89Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0381 : BasePool := (.node gPool8p89_pool89Part0317
    gPool8p89_pool89Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0382 : BasePool := (.leaf ⟨((-9715, -1180, 2080), (2204,
    -7795, 5872), (928, 6160, 7829)), 2, 2,
    15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0383 : BasePool := (.leaf ⟨((-9595, -2380, 1540), (2716,
    -9275, 2588), (812, 2900, 9541)), 2, 2, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0384 : BasePool := (.node gPool8p89_pool89Part0382
    gPool8p89_pool89Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0385 : BasePool := (.leaf ⟨((-8851, 4040, 2332), (3832,
    3445, 8576), (2660, 8480, -4595)), 2, 2, 22,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0386 : BasePool := (.leaf ⟨((3643, 6700, 6476), (-8060,
    5755, -1420), (-4676, -4700, 7493)), 2, 3, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0387 : BasePool := (.node gPool8p89_pool89Part0385
    gPool8p89_pool89Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0388 : BasePool := (.node gPool8p89_pool89Part0384
    gPool8p89_pool89Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0389 : BasePool := (.leaf ⟨((5909, 6080, -5312), (5312,
    -7885, -3116), (-6080, -980,
    -7885)), 2, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0390 : BasePool := (.leaf ⟨((6139, 7900, -52), (6548,
    -5125,
    -5564), (-4420, 3380,
    -8315)), 2, 3, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0391 : BasePool := (.node gPool8p89_pool89Part0389
    gPool8p89_pool89Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0392 : BasePool := (.leaf ⟨((-9659, 1420, -2188), (2012,
    -1285, -9716), (-1660,
    -9820, 955)), 2, 3, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0393 : BasePool := (.leaf ⟨((5933, 20, 8056), (3500,
    9005,
    -2600), (-7256, 4360,
    5333)), 2, 3, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0394 : BasePool := (.node gPool8p89_pool89Part0392
    gPool8p89_pool89Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0395 : BasePool := (.node gPool8p89_pool89Part0391
    gPool8p89_pool89Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0396 : BasePool := (.node gPool8p89_pool89Part0388
    gPool8p89_pool89Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0397 : BasePool := (.leaf ⟨((-4091, -6500, -6412), (8588,
    -5125,
    -284), (-3100, -5620, 7675)), 2, 3, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0398 : BasePool := (.leaf ⟨((7157, 6824, -1520), (1624,
    493,
    9860),
    (6800, -7300, -755)), 2, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0399 : BasePool := (.node gPool8p89_pool89Part0397
    gPool8p89_pool89Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0400 : BasePool := (.leaf ⟨((5995, 6640, -4480), (-7792,
    6131,
    -1340), (1856, 4292, 8845)), 2, 4, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0401 : BasePool := (.leaf ⟨((-9715, -580, 2320), (2372,
    -3571, 9040),
    (304, 9328, 3605)), 2, 4, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0402 : BasePool := (.node gPool8p89_pool89Part0400
    gPool8p89_pool89Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0403 : BasePool := (.node gPool8p89_pool89Part0399
    gPool8p89_pool89Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0404 : BasePool := (.leaf ⟨((5165, -1672, 8404), (5720,
    7979,
    -1928), (-6380, 5800, 5075)), 2, 5, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0405 : BasePool := (.leaf ⟨((9005, -2632, -3476), (-1240,
    6101,
    -7832), (4180, 7480, 5165)), 2, 5, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0406 : BasePool := (.node gPool8p89_pool89Part0404
    gPool8p89_pool89Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0407 : BasePool := (.leaf ⟨((3451, 8468, 4060), (4060,
    2555,
    -8780), (-8468, 4676, -2555)), 3, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0408 : BasePool := (.leaf ⟨((7885, -5680, 2380), (2864,
    6805,
    6752), (-5452, -4640, 6989)), 3, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0409 : BasePool := (.node gPool8p89_pool89Part0407
    gPool8p89_pool89Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0410 : BasePool := (.node gPool8p89_pool89Part0406
    gPool8p89_pool89Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0411 : BasePool := (.node gPool8p89_pool89Part0403
    gPool8p89_pool89Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0412 : BasePool := (.node gPool8p89_pool89Part0396
    gPool8p89_pool89Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0413 : BasePool := (.leaf ⟨((-8525,
    3380, 4000), (2764, 9395, -2048), (-4448, -640, -8939)), 3, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0414 : BasePool := (.leaf ⟨((9925, 620,
    -1100), (164, -9275, -3748), (-1252, 3700, -9211)), 3, 2, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0415 : BasePool := (.node gPool8p89_pool89Part0413
    gPool8p89_pool89Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0416 : BasePool := (.leaf ⟨((2699,
    -200, 9632), (-5368, 8275, 1676), (-8000, -5620, 2125)), 3, 2, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0417 : BasePool := (.leaf ⟨((-6349,
    -7340, 2432), (5932, -2605, 7624), (-4960, 6280, 6005)), 3, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0418 : BasePool := (.node gPool8p89_pool89Part0416
    gPool8p89_pool89Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0419 : BasePool := (.node gPool8p89_pool89Part0415
    gPool8p89_pool89Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0420 : BasePool := (.leaf ⟨((-8203, -2960, 4904), (3280,
    4595, 8260), (-4696, 8380, -2797)), 3, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0421 : BasePool := (.leaf ⟨((-3731, -2980, -8792), (3292,
    8435, -4256), (8680, -4480, -2165)), 3, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0422 : BasePool := (.node gPool8p89_pool89Part0420
    gPool8p89_pool89Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0423 : BasePool := (.leaf ⟨((-3475, -9380, 200), (3676,
    -1165, 9232), (-8632, 3280, 3851)), 3, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0424 : BasePool := (.leaf ⟨((5261, -5180, 6752), (-8252,
    -1165, 5536), (-2080, -8480, -4885)), 3, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0425 : BasePool := (.node gPool8p89_pool89Part0423
    gPool8p89_pool89Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0426 : BasePool := (.node gPool8p89_pool89Part0422
    gPool8p89_pool89Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0427 : BasePool := (.node gPool8p89_pool89Part0419
    gPool8p89_pool89Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0428 : BasePool := (.leaf ⟨((7661, -6248, -1540), (-5720,
    -5515, -6080), (2948, 5536, -7795)), 3,
    4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0429 : BasePool := (.leaf ⟨((-6835, -7220, -1120), (5452,
    -6061, 5800), (-4864, 3352, 8075)), 3, 4,
    15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0430 : BasePool := (.node gPool8p89_pool89Part0428
    gPool8p89_pool89Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0431 : BasePool := (.leaf ⟨((-1165, -6416, -7588), (1520,
    7435, -6520), (9820, -1912, 109)), 3,
    5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0432 : BasePool := (.leaf ⟨((-9395, 2540, 2320), (20,
    -6707,
    7424), (3440, 6976, 6293)), 3, 5, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0433 : BasePool := (.node gPool8p89_pool89Part0431
    gPool8p89_pool89Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0434 : BasePool := (.node gPool8p89_pool89Part0430
    gPool8p89_pool89Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0435 : BasePool := (.leaf ⟨((-8005, -1100, 5900), (2660,
    -9467, 1844), (5380, 3044, 7867)),
    3, 5, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0436 : BasePool := (.leaf ⟨((-9019, 3508, -2540), (4060,
    4805, -7780), (-1508, -8044, -5755)), 4,
    1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0437 : BasePool := (.node gPool8p89_pool89Part0435
    gPool8p89_pool89Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0438 : BasePool := (.leaf ⟨((2245, 9380, 2660), (-9716,
    1925, 1412), (812, -2900, 9541)), 4,
    2, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0439 : BasePool := (.leaf ⟨((6149, -3380, 7132), (-7868,
    -1915, 5876), (-620, -9220, -3835)), 4, 2, 2,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0440 : BasePool := (.node gPool8p89_pool89Part0438
    gPool8p89_pool89Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0441 : BasePool := (.node gPool8p89_pool89Part0437
    gPool8p89_pool89Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0442 : BasePool := (.node gPool8p89_pool89Part0434
    gPool8p89_pool89Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0443 : BasePool := (.node gPool8p89_pool89Part0427
    gPool8p89_pool89Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0444 : BasePool := (.node gPool8p89_pool89Part0412
    gPool8p89_pool89Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0445 : BasePool := (.leaf ⟨((-4843, -8480, 2176), (4640,
    -4595,
    -7580), (7424, -2660, 6157)), 4, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0446 : BasePool := (.leaf ⟨((2411, 4000, 8848), (-9248,
    3725, 836),
    (-2960, -8380, 4595)), 4, 2, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0447 : BasePool := (.node gPool8p89_pool89Part0445
    gPool8p89_pool89Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0448 : BasePool := (.leaf ⟨((-6149, -7540, -2332), (1732,
    1595,
    -9724), (7700, -6380, 325)), 4, 2, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0449 : BasePool := (.leaf ⟨((6149, -7700, 1732), (2332,
    -325, -9724),
    (7540, 6380, 1595)), 4, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0450 : BasePool := (.node gPool8p89_pool89Part0448
    gPool8p89_pool89Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0451 : BasePool := (.node gPool8p89_pool89Part0447
    gPool8p89_pool89Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0452 : BasePool := (.leaf ⟨((235, 9920, 1280), (6976,
    755,
    -7132), (-7168, 1060, -6899)), 4, 2, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0453 : BasePool := (.leaf ⟨((-5333, 2600, -8056), (-4360,
    -9005,
    -20), (-7256, 3500, 5933)), 4, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0454 : BasePool := (.node gPool8p89_pool89Part0452
    gPool8p89_pool89Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0455 : BasePool := (.leaf ⟨((-2797, -7160, -6404),
    (-1960,
    6955, -6920), (9404, -680, -3347)), 4, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0456 : BasePool := (.leaf ⟨((7301, 6820, 532), (-4468,
    4165,
    7924), (5180, -6020, 6085)), 4, 3, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0457 : BasePool := (.node gPool8p89_pool89Part0455
    gPool8p89_pool89Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0458 : BasePool := (.node gPool8p89_pool89Part0454
    gPool8p89_pool89Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0459 : BasePool := (.node gPool8p89_pool89Part0451
    gPool8p89_pool89Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0460 : BasePool := (.leaf ⟨((2885, 8620,
    4180), (5732, -5051, 6460), (7676, 532, -6395)), 4, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0461 : BasePool := (.leaf ⟨((-9515, -2296, 2072),
    (280, -7315, -6820), (3080, -6428, 7021)), 4, 5, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0462 : BasePool := (.node gPool8p89_pool89Part0460
    gPool8p89_pool89Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0463 : BasePool := (.leaf ⟨((-3335, 6670,
    -6670), (7682, -2185, -6026), (-5474, -7130, -4393)), 2, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0464 : BasePool := (.leaf ⟨((7335, -5130,
    4470), (6318, 7575, -1674), (-2526, 4050, 8793)), 0, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0465 : BasePool := (.node gPool8p89_pool89Part0463
    gPool8p89_pool89Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0466 : BasePool := (.node gPool8p89_pool89Part0462
    gPool8p89_pool89Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0467 : BasePool := (.leaf ⟨((-5485, 8120, -2020), (8072,
    5771, 1280), (2204, -928, -9715)), 1, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0468 : BasePool := (.leaf ⟨((2299,
    -3668, -9020), (2780, -8635, 4220), (-9332, -3476, -965)), 1, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0469 : BasePool := (.node gPool8p89_pool89Part0467
    gPool8p89_pool89Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0470 : BasePool := (.leaf ⟨((-3917, 4960, 7756), (8000,
    6005, 200), (-4556, 6280, -6317)), 1, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0471 : BasePool := (.leaf ⟨((-2285,
    4420, 8680), (9724, 1555, 1768), (-568, 8840, -4651)), 1, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0472 : BasePool := (.node gPool8p89_pool89Part0470
    gPool8p89_pool89Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0473 : BasePool := (.node gPool8p89_pool89Part0469
    gPool8p89_pool89Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0474 : BasePool := (.node gPool8p89_pool89Part0466
    gPool8p89_pool89Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0475 : BasePool := (.node gPool8p89_pool89Part0459
    gPool8p89_pool89Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0476 : BasePool := (.leaf ⟨((-4435, -5320, 7220), (-8968,
    2699, -3520), (-76, -8032, -5965)), 1, 4, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0477 : BasePool := (.leaf ⟨((-469, 9992, 200), (9320,
    365,
    3620), (3608, 356, -9325)), 1, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0478 : BasePool := (.node gPool8p89_pool89Part0476
    gPool8p89_pool89Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0479 : BasePool := (.leaf ⟨((7315, 280, 6820), (5528,
    5621,
    -6160), (-4004, 8272, 3955)), 1, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0480 : BasePool := (.leaf ⟨((1675, -9800, 1120), (9352,
    1939, 2980), (-3136, 548, 9485)), 1, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0481 : BasePool := (.node gPool8p89_pool89Part0479
    gPool8p89_pool89Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0482 : BasePool := (.node gPool8p89_pool89Part0478
    gPool8p89_pool89Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0483 : BasePool := (.leaf ⟨((-7795, 4640, -4220), (-6272,
    -5771, 5240), (-4, 6728, 7405)), 2, 1, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0484 : BasePool := (.leaf ⟨((-5645, -80, -8260), (2864,
    9365, -2048), (7748, -3520, -5261)), 2, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0485 : BasePool := (.node gPool8p89_pool89Part0483
    gPool8p89_pool89Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0486 : BasePool := (.leaf ⟨((-9101, 3100, 2768), (-2332,
    -9325, 2776), (3440, 1880, 9205)), 2, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0487 : BasePool := (.leaf ⟨((3149, 832, -9460), (-1760,
    9845, 280), (9332, 1576, 3245)), 3, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0488 : BasePool := (.node gPool8p89_pool89Part0486
    gPool8p89_pool89Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0489 : BasePool := (.node gPool8p89_pool89Part0485
    gPool8p89_pool89Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0490 : BasePool := (.node gPool8p89_pool89Part0482
    gPool8p89_pool89Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0491 : BasePool := (.leaf ⟨((5435, 580, -8380), (3892,
    -9019, 1900), (-7444, -4292, -5125)), 3, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0492 : BasePool := (.leaf ⟨((-5741, -5800, 5788), (6712,
    725, 7384), (-4700, 8120, 3475)), 3, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0493 : BasePool := (.node gPool8p89_pool89Part0491
    gPool8p89_pool89Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0494 : BasePool := (.leaf ⟨((-6345, 5790, -5130), (-4770,
    2295, 8490), (6090, 7830, 1305)), 0, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0495 : BasePool := (.leaf ⟨((6951, -450, 7182), (-3510,
    8505, 3930), (-6282, -5250, 5751)), 0, 3, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0496 : BasePool := (.node gPool8p89_pool89Part0494
    gPool8p89_pool89Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0497 : BasePool := (.node gPool8p89_pool89Part0493
    gPool8p89_pool89Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0498 : BasePool := (.leaf ⟨((-9205, -40, 3920), (3752,
    -2989, 8780), (1136, 9548, 2765)), 1, 1, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0499 : BasePool := (.leaf ⟨((7483, -3500, 5644), (5180,
    -2245, -8260), (4156, 9100, 133)), 1, 2, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0500 : BasePool := (.node gPool8p89_pool89Part0498
    gPool8p89_pool89Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0501 : BasePool := (.leaf ⟨((-8435, 4480, 2980), (-4256,
    -2165, -8792), (-3292, -8680, 3731)), 1, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0502 : BasePool := (.leaf ⟨((-7493, -2540, 6124), (-1180,
    9605, 2540), (-6524, 1180, -7493)), 1, 3, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0503 : BasePool := (.node gPool8p89_pool89Part0501
    gPool8p89_pool89Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0504 : BasePool := (.node gPool8p89_pool89Part0500
    gPool8p89_pool89Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0505 : BasePool := (.node gPool8p89_pool89Part0497
    gPool8p89_pool89Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0506 : BasePool := (.node gPool8p89_pool89Part0490
    gPool8p89_pool89Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0507 : BasePool := (.node gPool8p89_pool89Part0475
    gPool8p89_pool89Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0508 : BasePool := (.node gPool8p89_pool89Part0444
    gPool8p89_pool89Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0509 : BasePool := (.node gPool8p89_pool89Part0381
    gPool8p89_pool89Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p89_pool89Part0510 : BasePool := (.node gPool8p89_pool89Part0254
    gPool8p89_pool89Part0509)

/-- Generated certificate root. -/
noncomputable def pool89 : BasePool := gPool8p89_pool89Part0510

theorem pool89_ok : poolValid 23 29 dirs23 dirs29 pool89 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
