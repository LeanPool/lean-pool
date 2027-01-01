/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p24 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool24` for the quad geo pool8p24 case. -/
noncomputable abbrev gPool8p24_pool24_part_0000 : BasePool := (.leaf ⟨((-5895, -7626, 2682), (3090,
    -5193, -7974), (7470, -3870, 5415)), 0, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0001 : BasePool := (.leaf ⟨((7065, -2982, -6426), (1470,
    9495, -2790), (6930, 1026, 7143)), 0, 5, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0002 : BasePool := (.node gPool8p24_pool24_part_0000
    gPool8p24_pool24_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0003 : BasePool := (.leaf ⟨((-6345, -7470, 2010),
    (-5130, 6009, 6138), (-5790, 2862, -7641)), 0, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0004 : BasePool := (.leaf ⟨((-5145, 6534, -5562),
    (-1890, 5463, 8166), (8370, 5250, -1575)), 0, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0005 : BasePool := (.node gPool8p24_pool24_part_0003
    gPool8p24_pool24_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0006 : BasePool := (.node gPool8p24_pool24_part_0002
    gPool8p24_pool24_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0007 : BasePool := (.leaf ⟨((5625, 4446,
    -6978), (-4950, -4953, -7146), (-6630, 7470, -585)), 0, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0008 : BasePool := (.leaf ⟨((-7305, 4122,
    5454), (-2430, 5895, -7710), (-6390, -6954, -3303)), 0, 6, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0009 : BasePool := (.node gPool8p24_pool24_part_0007
    gPool8p24_pool24_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0010 : BasePool := (.leaf ⟨((-7305,
    5454, -4122), (6390, 3303, -6954), (-2430, -7710, -5895)), 0, 6, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0011 : BasePool := (.leaf ⟨((5145,
    -8370, -1890), (7830, 5481, -2958), (3510, 42, 9369)), 0, 6, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0012 : BasePool := (.node gPool8p24_pool24_part_0010
    gPool8p24_pool24_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0013 : BasePool := (.node gPool8p24_pool24_part_0009
    gPool8p24_pool24_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0014 : BasePool := (.node gPool8p24_pool24_part_0006
    gPool8p24_pool24_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0015 : BasePool := (.leaf ⟨((-9043, -4024, 1460), (1576,
    43,
    9880), (-3980, 9160, 595)), 1, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0016 : BasePool := (.leaf ⟨((-6293, -7424, 2320), (-3776,
    307, -9260), (6800, -6700, -2995)), 1, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0017 : BasePool := (.node gPool8p24_pool24_part_0015
    gPool8p24_pool24_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0018 : BasePool := (.leaf ⟨((-4915, 1280, -8620), (-2848,
    -9589, 200), (-8236, 2552, 5075)), 1, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0019 : BasePool := (.leaf ⟨((133, -9956, -980), (9644,
    -133,
    2660), (-2660, -980, 9595)), 1, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0020 : BasePool := (.node gPool8p24_pool24_part_0018
    gPool8p24_pool24_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0021 : BasePool := (.node gPool8p24_pool24_part_0017
    gPool8p24_pool24_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0022 : BasePool := (.leaf ⟨((-4205, -8540, -3080), (8932,
    -4499, 280), (-1624, -2632, 9515)), 1, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0023 : BasePool := (.leaf ⟨((-6931, -5608, -4540), (5800,
    -8075, 1120), (-4292, -1856, 8845)), 1, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0024 : BasePool := (.node gPool8p24_pool24_part_0022
    gPool8p24_pool24_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0025 : BasePool := (.leaf ⟨((7163, 5684, -4060), (-1316,
    -4613, -8780), (-6860, 6820, -2555)), 1, 1, 22,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0026 : BasePool := (.leaf ⟨((3307, -224, -9440), (3424,
    -9293, 1420), (-8800, -3700, -2995)), 1, 1, 23,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0027 : BasePool := (.node gPool8p24_pool24_part_0025
    gPool8p24_pool24_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0028 : BasePool := (.node gPool8p24_pool24_part_0024
    gPool8p24_pool24_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0029 : BasePool := (.node gPool8p24_pool24_part_0021
    gPool8p24_pool24_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0030 : BasePool := (.node gPool8p24_pool24_part_0014
    gPool8p24_pool24_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0031 : BasePool := (.leaf ⟨((-6779, 6028, -4220), (-2180,
    3835, 8980), (7028,
    7004, -1285)), 1, 1, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0032 : BasePool := (.leaf ⟨((2245, -5180, 8260), (-7756,
    -6085, -1708), (5908,
    -6020, -5381)), 1, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0033 : BasePool := (.node gPool8p24_pool24_part_0031
    gPool8p24_pool24_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0034 : BasePool := (.leaf ⟨((-8053, -4480, 3896), (4640,
    -8845, -580),
    (3704, 1340, 9197)), 1, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0035 : BasePool := (.leaf ⟨((8429, -4840, 2372), (-5128,
    -5845, 6296), (-1660,
    -6520, -7405)), 1, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0036 : BasePool := (.node gPool8p24_pool24_part_0034
    gPool8p24_pool24_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0037 : BasePool := (.node gPool8p24_pool24_part_0033
    gPool8p24_pool24_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0038 : BasePool := (.leaf ⟨((1285, -4220, 8980), (4756,
    -7685,
    -4292), (8708, 4820, 1019)), 1, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0039 : BasePool := (.leaf ⟨((9019, 4060, -1508), (-3508,
    4805, -8044),
    (-2540, 7780, 5755)), 1, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0040 : BasePool := (.node gPool8p24_pool24_part_0038
    gPool8p24_pool24_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0041 : BasePool := (.leaf ⟨((-5165, 7480, 4180), (1144,
    -4235,
    8992), (8492, 5120, 1331)), 1, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0042 : BasePool := (.leaf ⟨((-5771, -4640, -6728), (6272,
    -7795, -4),
    (-5240, -4220, 7405)), 1, 2, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0043 : BasePool := (.node gPool8p24_pool24_part_0041
    gPool8p24_pool24_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0044 : BasePool := (.node gPool8p24_pool24_part_0040
    gPool8p24_pool24_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0045 : BasePool := (.node gPool8p24_pool24_part_0037
    gPool8p24_pool24_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0046 : BasePool := (.leaf ⟨((-8275, -5620, 200),
    (-4684, 7085, 5288), (-3112, 4280, -8491)), 1, 2, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0047 : BasePool := (.leaf ⟨((-5075, 1516, 8488),
    (-6380, 5965, -4880), (-5800, -7888, -2059)), 1, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0048 : BasePool := (.node gPool8p24_pool24_part_0046
    gPool8p24_pool24_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0049 : BasePool := (.leaf ⟨((-7955, 2248,
    -5636), (760, 9589, 2752), (6020, 1760, -7795)), 1, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0050 : BasePool := (.leaf ⟨((-8845, 4304, -1828),
    (2320, 7435, 6280), (4060, 5128, -7571)), 1, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0051 : BasePool := (.node gPool8p24_pool24_part_0049
    gPool8p24_pool24_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0052 : BasePool := (.node gPool8p24_pool24_part_0048
    gPool8p24_pool24_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0053 : BasePool := (.leaf ⟨((-7685,
    -1628, 6196), (6380, -2821, 7172), (580, 9460, 3205)), 1, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0054 : BasePool := (.leaf ⟨((-7085, -1928,
    6796), (6920, -3829, 6128), (1420, 9040, 4045)), 1, 5, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0055 : BasePool := (.node gPool8p24_pool24_part_0053
    gPool8p24_pool24_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0056 : BasePool := (.leaf ⟨((5645, -2236,
    7952), (580, 9715, 2320), (-8240, -848, 5611)), 1, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0057 : BasePool := (.leaf ⟨((9715, -188, -2384),
    (580, -9491, 3112), (-2320, -3160, -9205)), 1, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0058 : BasePool := (.node gPool8p24_pool24_part_0056
    gPool8p24_pool24_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0059 : BasePool := (.node gPool8p24_pool24_part_0055
    gPool8p24_pool24_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0060 : BasePool := (.node gPool8p24_pool24_part_0052
    gPool8p24_pool24_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0061 : BasePool := (.node gPool8p24_pool24_part_0045
    gPool8p24_pool24_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0062 : BasePool := (.node gPool8p24_pool24_part_0030
    gPool8p24_pool24_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0063 : BasePool := (.leaf ⟨((5515, 928, 8296), (-8320,
    1421,
    5372), (-680, -9860, 1555)), 1, 6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0064 : BasePool := (.leaf ⟨((-7955, 3160, -5180), (4360,
    8917, -1256), (4220, -3256, -8467)), 1, 6, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0065 : BasePool := (.node gPool8p24_pool24_part_0063
    gPool8p24_pool24_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0066 : BasePool := (.leaf ⟨((5845, 40, -8120), (-7880,
    -2387, -5684), (-1960, 9716, -1363)), 1, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0067 : BasePool := (.leaf ⟨((-8525, -4532, -2624),
    (-1100,
    6451, -7568), (5120, -6160, -5995)), 1, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0068 : BasePool := (.node gPool8p24_pool24_part_0066
    gPool8p24_pool24_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0069 : BasePool := (.node gPool8p24_pool24_part_0065
    gPool8p24_pool24_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0070 : BasePool := (.leaf ⟨((5755, 6388, 5116), (-8060,
    5509, 2188), (-1420, -5380, 8315)), 1, 6,
    23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0071 : BasePool := (.leaf ⟨((3307, -224, 9440), (3424,
    -9293, -1420), (8800, 3700, -2995)), 2, 1, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0072 : BasePool := (.node gPool8p24_pool24_part_0070
    gPool8p24_pool24_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0073 : BasePool := (.leaf ⟨((8525, -5200, -620), (-3952,
    -5611, -7280), (3436, 6448, -6835)), 2, 1,
    6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0074 : BasePool := (.leaf ⟨((-9787, -1516, 1420), (484,
    4987, 8660), (-2020, 8540, -4805)), 2, 1, 10,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0075 : BasePool := (.node gPool8p24_pool24_part_0073
    gPool8p24_pool24_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0076 : BasePool := (.node gPool8p24_pool24_part_0072
    gPool8p24_pool24_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0077 : BasePool := (.node gPool8p24_pool24_part_0069
    gPool8p24_pool24_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0078 : BasePool := (.leaf ⟨((2803, 8704, -4060), (-8896,
    3947, 2320), (3620, 2960,
    8845)), 2, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0079 : BasePool := (.leaf ⟨((9779, 1172, -1760), (1900,
    -8525, 4880), (-928, -5104,
    -8555)), 2, 1, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0080 : BasePool := (.node gPool8p24_pool24_part_0078
    gPool8p24_pool24_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0081 : BasePool := (.leaf ⟨((-301, 3500, -9368), (-8468,
    -5075, -1624), (-5320,
    7880, 3115)), 2, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0082 : BasePool := (.leaf ⟨((-955, -9820, 1660), (-9716,
    1285, 2012), (-2188, -1420,
    -9659)), 2, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0083 : BasePool := (.node gPool8p24_pool24_part_0081
    gPool8p24_pool24_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0084 : BasePool := (.node gPool8p24_pool24_part_0080
    gPool8p24_pool24_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0085 : BasePool := (.leaf ⟨((-8725, 4880, 400), (-4144,
    -7795, 4708),
    (2608, 3940, 8819)), 2, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0086 : BasePool := (.leaf ⟨((-5387, -6920, -4816), (4360,
    2605, -8620), (7216,
    -6740, 1613)), 2, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0087 : BasePool := (.node gPool8p24_pool24_part_0085
    gPool8p24_pool24_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0088 : BasePool := (.leaf ⟨((-6349, 5840, 5068), (3568,
    -3605, 8624), (6860,
    7280, 205)), 2, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0089 : BasePool := (.leaf ⟨((9395, 2048, 2764), (640,
    -8939,
    4448), (3380, -4000,
    -8525)), 2, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0090 : BasePool := (.node gPool8p24_pool24_part_0088
    gPool8p24_pool24_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0091 : BasePool := (.node gPool8p24_pool24_part_0087
    gPool8p24_pool24_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0092 : BasePool := (.node gPool8p24_pool24_part_0084
    gPool8p24_pool24_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0093 : BasePool := (.node gPool8p24_pool24_part_0077
    gPool8p24_pool24_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0094 : BasePool := (.leaf ⟨((-2995, 8336, -4652), (2320,
    5365, 8120), (9260, 1352, -3539)), 2, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0095 : BasePool := (.leaf ⟨((8075, 3968, -4376), (-5600,
    7501,
    -3532), (1880, 5300, 8275)), 2, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0096 : BasePool := (.node gPool8p24_pool24_part_0094
    gPool8p24_pool24_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0097 : BasePool := (.leaf ⟨((-5125, 5564, -6548), (-3380,
    -8315, -4420), (-7900, -52, 6139)), 2, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0098 : BasePool := (.leaf ⟨((8845, 4480, 1340), (4640,
    -8053,
    -3704), (-580, 3896, -9197)), 2, 5, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0099 : BasePool := (.node gPool8p24_pool24_part_0097
    gPool8p24_pool24_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0100 : BasePool := (.node gPool8p24_pool24_part_0096
    gPool8p24_pool24_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0101 : BasePool := (.leaf ⟨((6955, 7192, 56), (7160,
    -6931, 892), (680, -580, -9965)), 2, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0102 : BasePool := (.leaf ⟨((-4435, -8968, 76), (-5320,
    2699,
    8032), (-7220, 3520, -5965)), 2, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0103 : BasePool := (.node gPool8p24_pool24_part_0101
    gPool8p24_pool24_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0104 : BasePool := (.leaf ⟨((7435, 1912, 6416), (6520,
    109,
    -7588), (-1520, 9820, -1165)), 2, 5, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0105 : BasePool := (.leaf ⟨((-5675, 5656, -5992), (-8120,
    -5075,
    2900), (-1400, 6508, 7469)), 2, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0106 : BasePool := (.node gPool8p24_pool24_part_0104
    gPool8p24_pool24_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0107 : BasePool := (.node gPool8p24_pool24_part_0103
    gPool8p24_pool24_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0108 : BasePool := (.node gPool8p24_pool24_part_0100
    gPool8p24_pool24_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0109 : BasePool := (.leaf ⟨((-3205, -8620,
    3940), (580, 3973, 9164), (-9460, 3164, -773)), 2, 5, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0110 : BasePool := (.leaf ⟨((5125, -2036, 8348),
    (8380, -965, -5380), (1900, 9748, 1211)), 2, 6, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0111 : BasePool := (.node gPool8p24_pool24_part_0109
    gPool8p24_pool24_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0112 : BasePool := (.leaf ⟨((-9365, -2048, 2864),
    (3520, -5261, 7748), (-80, 8260, 5645)), 2, 6, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0113 : BasePool := (.leaf ⟨((-2995, -3700, 8800), (9460,
    -2387, 2216), (1280, 8984, 4213)), 2, 6, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0114 : BasePool := (.node gPool8p24_pool24_part_0112
    gPool8p24_pool24_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0115 : BasePool := (.node gPool8p24_pool24_part_0111
    gPool8p24_pool24_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0116 : BasePool := (.leaf ⟨((-2555, -7292,
    6356), (-6860, -3269, -6508), (6820, -6020, -4165)), 2, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0117 : BasePool := (.leaf ⟨((8315, 4420,
    3380), (-52, 6139, -7900), (-5564, 6548, 5125)), 3, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0118 : BasePool := (.node gPool8p24_pool24_part_0116
    gPool8p24_pool24_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0119 : BasePool := (.leaf ⟨((-9395, 2540,
    2320), (3308, 4819, 8120), (944, 8392, -5365)), 3, 1, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0120 : BasePool := (.leaf ⟨((-6443, -7624, -680),
    (-1624, 493, 9860), (-7480, 6460, -1555)), 3, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0121 : BasePool := (.node gPool8p24_pool24_part_0119
    gPool8p24_pool24_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0122 : BasePool := (.node gPool8p24_pool24_part_0118
    gPool8p24_pool24_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0123 : BasePool := (.node gPool8p24_pool24_part_0115
    gPool8p24_pool24_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0124 : BasePool := (.node gPool8p24_pool24_part_0108
    gPool8p24_pool24_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0125 : BasePool := (.node gPool8p24_pool24_part_0093
    gPool8p24_pool24_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0126 : BasePool := (.node gPool8p24_pool24_part_0062
    gPool8p24_pool24_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0127 : BasePool := (.leaf ⟨((6227, 7336, -2740), (7064,
    -6773, -2080), (-3380, -640, -9395)), 3, 1,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0128 : BasePool := (.leaf ⟨((-4787, 8084, -3440), (-8084,
    -5587, -1880), (-3440, 1880, 9205)), 3, 1, 13,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0129 : BasePool := (.node gPool8p24_pool24_part_0127
    gPool8p24_pool24_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0130 : BasePool := (.leaf ⟨((4147, -5104, 7540), (9104,
    2197, -3520), (140, 8320, 5555)), 3, 1, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0131 : BasePool := (.leaf ⟨((9227, -2864, 2600), (3664,
    8627, -3500), (-1240, 4180, 9005)), 3, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0132 : BasePool := (.node gPool8p24_pool24_part_0130
    gPool8p24_pool24_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0133 : BasePool := (.node gPool8p24_pool24_part_0129
    gPool8p24_pool24_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0134 : BasePool := (.leaf ⟨((-7435, 6520, 1520), (-1912,
    109, -9820), (-6416, -7588, 1165)), 3, 1,
    19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0135 : BasePool := (.leaf ⟨((6989, -7148, -400), (-6380,
    -5965, -4880), (3248, 3664, -8725)), 3, 1, 20,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0136 : BasePool := (.node gPool8p24_pool24_part_0134
    gPool8p24_pool24_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0137 : BasePool := (.leaf ⟨((3781, 2108, -9020), (-2540,
    9605, 1180), (8908, 1844, 4165)), 3, 1, 21,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0138 : BasePool := (.leaf ⟨((2827, -9400, 1936), (9160,
    3245, 2380), (-2864, 1100, 9523)), 3, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0139 : BasePool := (.node gPool8p24_pool24_part_0137
    gPool8p24_pool24_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0140 : BasePool := (.node gPool8p24_pool24_part_0136
    gPool8p24_pool24_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0141 : BasePool := (.node gPool8p24_pool24_part_0133
    gPool8p24_pool24_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0142 : BasePool := (.leaf ⟨((4589, -8060, 3752), (-7748,
    -1555, 6136), (-4360, -5720,
    -6955)), 3, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0143 : BasePool := (.leaf ⟨((-8467, -4220, -3256), (5180,
    -7955, -3160), (-1256, -4360,
    8917)), 3, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0144 : BasePool := (.node gPool8p24_pool24_part_0142
    gPool8p24_pool24_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0145 : BasePool := (.leaf ⟨((1595, -6380, -7540), (2204,
    7675, -6028), (9628,
    -700, 2629)), 3, 2, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0146 : BasePool := (.leaf ⟨((-8525, 4880, 1900), (304,
    4085,
    -9128), (-5228, -7720,
    -3629)), 3, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0147 : BasePool := (.node gPool8p24_pool24_part_0145
    gPool8p24_pool24_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0148 : BasePool := (.node gPool8p24_pool24_part_0144
    gPool8p24_pool24_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0149 : BasePool := (.leaf ⟨((6643, 5840, -4676), (-7280,
    3605, -5840),
    (-1724, 7280, 6643)), 3, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0150 : BasePool := (.leaf ⟨((6523, -7540, -836), (580,
    1595,
    -9860), (7564,
    6380, 1477)), 3, 2, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0151 : BasePool := (.node gPool8p24_pool24_part_0149
    gPool8p24_pool24_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0152 : BasePool := (.leaf ⟨((4973, -2660, 8264), (3940,
    -7795, -4880), (7736,
    5680, -2827)), 3, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0153 : BasePool := (.leaf ⟨((-3341, -4060, 8512), (7588,
    4205, 4984), (-5600, 8120,
    1675)), 3, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0154 : BasePool := (.node gPool8p24_pool24_part_0152
    gPool8p24_pool24_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0155 : BasePool := (.node gPool8p24_pool24_part_0151
    gPool8p24_pool24_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0156 : BasePool := (.node gPool8p24_pool24_part_0148
    gPool8p24_pool24_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0157 : BasePool := (.node gPool8p24_pool24_part_0141
    gPool8p24_pool24_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0158 : BasePool := (.leaf ⟨((-3653, 6140, -7004), (-9260,
    -3205, 2020), (-1004, 7220, 6853)), 3, 2, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0159 : BasePool := (.leaf ⟨((8045, 5320, 2660), (-1064,
    -3115,
    9448), (5852, -7880, -1939)), 3, 2, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0160 : BasePool := (.node gPool8p24_pool24_part_0158
    gPool8p24_pool24_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0161 : BasePool := (.leaf ⟨((6637, 200, -7484), (-7480,
    -245, -6640), (-316, 10000, -13)), 3, 2, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0162 : BasePool := (.leaf ⟨((6203, -6404, -4540), (6196,
    7547,
    -2180), (4820, -1460, 8645)), 3, 4, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0163 : BasePool := (.node gPool8p24_pool24_part_0161
    gPool8p24_pool24_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0164 : BasePool := (.node gPool8p24_pool24_part_0160
    gPool8p24_pool24_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0165 : BasePool := (.leaf ⟨((5435, -7580, 3620),
    (-5492, -6469, -5300), (6356, 892, -7675)), 3, 4, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0166 : BasePool := (.leaf ⟨((6523, 836, 7540), (7564,
    -1477, -6380), (580, 9860, -1595)), 3, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0167 : BasePool := (.node gPool8p24_pool24_part_0165
    gPool8p24_pool24_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0168 : BasePool := (.leaf ⟨((-5075, 2900, -8120),
    (-5012, -8659, 40), (-7016, 4088, 5845)), 3, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0169 : BasePool := (.leaf ⟨((-9979, 172, -700), (-580,
    -7685, 6380), (-428, 6404, 7675)), 3, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0170 : BasePool := (.node gPool8p24_pool24_part_0168
    gPool8p24_pool24_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0171 : BasePool := (.node gPool8p24_pool24_part_0167
    gPool8p24_pool24_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0172 : BasePool := (.node gPool8p24_pool24_part_0164
    gPool8p24_pool24_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0173 : BasePool := (.leaf ⟨((-3725,
    -7900, -4880), (-1828, 5779, -7960), (9104, -2072, -3595)), 3, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0174 : BasePool := (.leaf ⟨((4651,
    -1768, 8680), (8840, 1555, -4420), (-568, 9724, 2285)), 3, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0175 : BasePool := (.node gPool8p24_pool24_part_0173
    gPool8p24_pool24_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0176 : BasePool := (.leaf ⟨((-9005,
    -4360, -20), (4088, -8459, 3440), (-1516, 3088, 9395)), 3, 4, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0177 : BasePool := (.leaf ⟨((965, 724,
    9932), (9020, 4165, -1180), (-4220, 9068, -251)), 3, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0178 : BasePool := (.node gPool8p24_pool24_part_0176
    gPool8p24_pool24_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0179 : BasePool := (.node gPool8p24_pool24_part_0175
    gPool8p24_pool24_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0180 : BasePool := (.leaf ⟨((7795, 2660, 5680), (3940,
    4973,
    -7736), (-4880, 8264, 2827)), 3, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0181 : BasePool := (.leaf ⟨((-4795, -4820, 7340), (-5380,
    -4997, -6796), (6940, -7204, -197)), 3, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0182 : BasePool := (.node gPool8p24_pool24_part_0180
    gPool8p24_pool24_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0183 : BasePool := (.leaf ⟨((-8645, 2180, 4540), (1460,
    -7547, 6404), (4820, 6196, 6203)), 3, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0184 : BasePool := (.leaf ⟨((8045, 5320, 2660), (5320,
    -8437, 784), (2660, 784, -9613)), 3, 5, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0185 : BasePool := (.node gPool8p24_pool24_part_0183
    gPool8p24_pool24_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0186 : BasePool := (.node gPool8p24_pool24_part_0182
    gPool8p24_pool24_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0187 : BasePool := (.node gPool8p24_pool24_part_0179
    gPool8p24_pool24_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0188 : BasePool := (.node gPool8p24_pool24_part_0172
    gPool8p24_pool24_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0189 : BasePool := (.node gPool8p24_pool24_part_0157
    gPool8p24_pool24_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0190 : BasePool := (.leaf ⟨((5075, 8584, 812), (-7880,
    4235,
    4480), (3500, -2912,
    8909)), 3, 5, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0191 : BasePool := (.leaf ⟨((365, -668, -9976), (9820,
    1901,
    232), (1880, -9800, 725)), 3,
    6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0192 : BasePool := (.node gPool8p24_pool24_part_0190
    gPool8p24_pool24_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0193 : BasePool := (.leaf ⟨((-4595, 2660, -8480), (-7580,
    -6157, 2176), (-4640, 7424, 4843)),
    3, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0194 : BasePool := (.leaf ⟨((9005, -3476, -2632), (4180,
    5165, 7480), (-1240, -7832, 6101)), 3, 6,
    3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0195 : BasePool := (.node gPool8p24_pool24_part_0193
    gPool8p24_pool24_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0196 : BasePool := (.node gPool8p24_pool24_part_0192
    gPool8p24_pool24_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0197 : BasePool := (.leaf ⟨((-7955, -580, 6040), (-6020,
    -493, -7976), (760, -9976, 43)),
    3, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0198 : BasePool := (.leaf ⟨((-9325, 2332, -2776), (-3100,
    -9101, 2768), (-1880, 3440, 9205)), 3, 6,
    6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0199 : BasePool := (.node gPool8p24_pool24_part_0197
    gPool8p24_pool24_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0200 : BasePool := (.leaf ⟨((-7685, -4756, -4292), (4220,
    1285, -8980), (4820, -8708, 1019)), 3,
    6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0201 : BasePool := (.leaf ⟨((-7405, 4, 6728), (-4220,
    -7795,
    -4640), (5240, -6272, 5771)), 3, 6, 13,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0202 : BasePool := (.node gPool8p24_pool24_part_0200
    gPool8p24_pool24_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0203 : BasePool := (.node gPool8p24_pool24_part_0199
    gPool8p24_pool24_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0204 : BasePool := (.node gPool8p24_pool24_part_0196
    gPool8p24_pool24_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0205 : BasePool := (.leaf ⟨((-7955, -4360, -4220),
    (-3160,
    8917, -3256), (5180,
    -1256, -8467)), 3, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0206 : BasePool := (.leaf ⟨((-8845, -4640, -580), (4480,
    -8053, -3896), (1340,
    -3704, 9197)), 3, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0207 : BasePool := (.node gPool8p24_pool24_part_0205
    gPool8p24_pool24_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0208 : BasePool := (.leaf ⟨((1235, -1352, 9836), (-9880,
    811, 1352), (-980,
    -9880, -1235)), 3, 6, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0209 : BasePool := (.leaf ⟨((-595, -3980, -9160), (-1460,
    -9043, 4024), (-9880,
    1576, -43)), 3, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0210 : BasePool := (.node gPool8p24_pool24_part_0208
    gPool8p24_pool24_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0211 : BasePool := (.node gPool8p24_pool24_part_0207
    gPool8p24_pool24_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0212 : BasePool := (.leaf ⟨((9005, -2600, 3500), (1240,
    9227, 3664),
    (-4180, -2864, 8627)), 3, 6, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0213 : BasePool := (.leaf ⟨((6355, -232, -7724), (4360,
    -8149, 3832),
    (-6380, -5800, -5075)), 3, 6, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0214 : BasePool := (.node gPool8p24_pool24_part_0212
    gPool8p24_pool24_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0215 : BasePool := (.leaf ⟨((-7021, -6428, -3080), (6820,
    -7315,
    -280), (-2072, -2296, 9515)), 4, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0216 : BasePool := (.leaf ⟨((5995, -6640, -4480), (7792,
    6131, 1340),
    (1856, -4292, 8845)), 4, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0217 : BasePool := (.node gPool8p24_pool24_part_0215
    gPool8p24_pool24_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0218 : BasePool := (.node gPool8p24_pool24_part_0214
    gPool8p24_pool24_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0219 : BasePool := (.node gPool8p24_pool24_part_0211
    gPool8p24_pool24_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0220 : BasePool := (.node gPool8p24_pool24_part_0204
    gPool8p24_pool24_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0221 : BasePool := (.leaf ⟨((-4045, -6560,
    -6380), (8128, 629, -5800), (4204, -7528, 5075)), 4, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0222 : BasePool := (.leaf ⟨((5509, -6388, -5380),
    (8060, 5755, 1420), (2188, -5116, 8315)), 4, 1, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0223 : BasePool := (.node gPool8p24_pool24_part_0221
    gPool8p24_pool24_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0224 : BasePool := (.leaf ⟨((7445, 4960, 4480),
    (608, -7181, 6940), (6656, -4892, -5645)), 4, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0225 : BasePool := (.leaf ⟨((9331, -2992, -2020),
    (-3280, -9365, -1280), (-1508, 1856, -9715)), 4, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0226 : BasePool := (.node gPool8p24_pool24_part_0224
    gPool8p24_pool24_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0227 : BasePool := (.node gPool8p24_pool24_part_0223
    gPool8p24_pool24_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0228 : BasePool := (.leaf ⟨((-7181,
    4892, -4960), (6940, 5645, -4480), (608, -6656, -7445)), 4, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0229 : BasePool := (.leaf ⟨((6779, -7028,
    -2180), (4220, 1285, 8980), (-6028, -7004, 3835)), 4, 1, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0230 : BasePool := (.node gPool8p24_pool24_part_0228
    gPool8p24_pool24_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0231 : BasePool := (.leaf ⟨((-7661,
    2948, 5720), (-1540, 7795, -6080), (-6248, -5536, -5515)), 4, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0232 : BasePool := (.leaf ⟨((-6413,
    2384, -7300), (-6416, 3563, 6800), (4220, 9040, -755)), 4, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0233 : BasePool := (.node gPool8p24_pool24_part_0231
    gPool8p24_pool24_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0234 : BasePool := (.node gPool8p24_pool24_part_0230
    gPool8p24_pool24_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0235 : BasePool := (.node gPool8p24_pool24_part_0227
    gPool8p24_pool24_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0236 : BasePool := (.leaf ⟨((5515, 680, -8320), (1432,
    -9901, 140), (-8224, -1268, -5555)), 4, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0237 : BasePool := (.leaf ⟨((-7571, 728, 6500), (-5720,
    4085, -7120), (-3172, -9104, -2675)), 4, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0238 : BasePool := (.node gPool8p24_pool24_part_0236
    gPool8p24_pool24_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0239 : BasePool := (.leaf ⟨((7315, -2020, -6520), (-3868,
    -9101, -1520), (-5624, 3632, -7435)), 4, 4, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0240 : BasePool := (.leaf ⟨((5075, -3500, -7880), (8468,
    301, 5320), (-1624, -9368, 3115)), 4, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0241 : BasePool := (.node gPool8p24_pool24_part_0239
    gPool8p24_pool24_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0242 : BasePool := (.node gPool8p24_pool24_part_0238
    gPool8p24_pool24_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0243 : BasePool := (.leaf ⟨((6931, -7108, -1240), (580,
    -1165, 9920), (-7192, -6944, -395)), 4, 4,
    17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0244 : BasePool := (.leaf ⟨((-3853, -6896, -6140),
    (-9104,
    3947, 1280), (1540, 6080, -7795)), 4, 4, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0245 : BasePool := (.node gPool8p24_pool24_part_0243
    gPool8p24_pool24_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0246 : BasePool := (.leaf ⟨((-251, 9068, 4220), (1180,
    -4165, 9020), (9932, 724, -965)), 4, 4, 24,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0247 : BasePool := (.leaf ⟨((7885, -5452, 2864), (2380,
    6989, 6752), (-5680, -4640, 6805)), 4, 5, 6,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0248 : BasePool := (.node gPool8p24_pool24_part_0246
    gPool8p24_pool24_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0249 : BasePool := (.node gPool8p24_pool24_part_0245
    gPool8p24_pool24_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0250 : BasePool := (.node gPool8p24_pool24_part_0242
    gPool8p24_pool24_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0251 : BasePool := (.node gPool8p24_pool24_part_0235
    gPool8p24_pool24_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0252 : BasePool := (.node gPool8p24_pool24_part_0220
    gPool8p24_pool24_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0253 : BasePool := (.node gPool8p24_pool24_part_0189
    gPool8p24_pool24_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0254 : BasePool := (.node gPool8p24_pool24_part_0126
    gPool8p24_pool24_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0255 : BasePool := (.leaf ⟨((-5675, -7336, 3752),
    (8120, -4205, 4060), (-1400, 5348, 8339)), 4, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0256 : BasePool := (.leaf ⟨((3245, 9100, -2600),
    (-3380, -1453, -9304), (-8840, 3896, 2603)), 4, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0257 : BasePool := (.node gPool8p24_pool24_part_0255
    gPool8p24_pool24_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0258 : BasePool := (.leaf ⟨((5845, 7880,
    -1960), (40, 2387, 9716), (8120, -5684, 1363)), 4, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0259 : BasePool := (.leaf ⟨((-1595, -9820, -1060),
    (7540, -517, -6556), (6380, -1844, 7483)), 4, 5, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0260 : BasePool := (.node gPool8p24_pool24_part_0258
    gPool8p24_pool24_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0261 : BasePool := (.node gPool8p24_pool24_part_0257
    gPool8p24_pool24_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0262 : BasePool := (.leaf ⟨((9965, -56,
    892), (680, 6955, -7160), (-580, 7192, 6931)), 4, 5, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0263 : BasePool := (.leaf ⟨((-9595, -2828, 196),
    (2660, -9221, -2828), (980, -2660, 9595)), 4, 5, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0264 : BasePool := (.node gPool8p24_pool24_part_0262
    gPool8p24_pool24_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0265 : BasePool := (.leaf ⟨((-5075, -8236,
    2552), (620, 2605, 9640), (-8600, 5048, -811)), 4, 5, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0266 : BasePool := (.leaf ⟨((-5845, 7480, 3160),
    (4840, 83, 8756), (6520, 6644, -3667)), 4, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0267 : BasePool := (.node gPool8p24_pool24_part_0265
    gPool8p24_pool24_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0268 : BasePool := (.node gPool8p24_pool24_part_0264
    gPool8p24_pool24_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0269 : BasePool := (.node gPool8p24_pool24_part_0261
    gPool8p24_pool24_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0270 : BasePool := (.leaf ⟨((-9205,
    2776, -2768), (-1880, -9325, -3100), (-3440, -2332, 9101)), 4, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0271 : BasePool := (.leaf ⟨((7675,
    -6028, 2204), (-700, 2629, 9628), (-6380, -7540, 1595)), 4, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0272 : BasePool := (.node gPool8p24_pool24_part_0270
    gPool8p24_pool24_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0273 : BasePool := (.leaf ⟨((-8555,
    -2848, -4336), (-4640, 461, 8852), (-2320, 9580, -1715)), 4, 6, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0274 : BasePool := (.leaf ⟨((-6005,
    -6280, -4960), (200, -6317, 7756), (-8000, 4556, 3917)), 4, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0275 : BasePool := (.node gPool8p24_pool24_part_0273
    gPool8p24_pool24_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0276 : BasePool := (.node gPool8p24_pool24_part_0272
    gPool8p24_pool24_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0277 : BasePool := (.leaf ⟨((-8845, 580, -4640), (4540,
    3443, -8224), (1120, -9376, -3307)), 4, 6, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0278 : BasePool := (.leaf ⟨((5515, -1432, -8224), (680,
    9901, -1268), (8320, 140, 5555)), 4, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0279 : BasePool := (.node gPool8p24_pool24_part_0277
    gPool8p24_pool24_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0280 : BasePool := (.leaf ⟨((-2555, -9460, -2020),
    (-1340,
    -1723, 9764), (-9580, 2764, -827)), 4, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0281 : BasePool := (.leaf ⟨((755, 9040, -4220), (6800,
    -3563, -6416), (-7300, -2384, -6413)), 4, 6, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0282 : BasePool := (.node gPool8p24_pool24_part_0280
    gPool8p24_pool24_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0283 : BasePool := (.node gPool8p24_pool24_part_0279
    gPool8p24_pool24_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0284 : BasePool := (.node gPool8p24_pool24_part_0276
    gPool8p24_pool24_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0285 : BasePool := (.node gPool8p24_pool24_part_0269
    gPool8p24_pool24_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0286 : BasePool := (.leaf ⟨((3335, -9338, -1334), (6670,
    3335, -6670), (6670, 1334, 7337)),
    4, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0287 : BasePool := (.leaf ⟨((-1305, 7830, -6090), (2610,
    -5655, -7830), (-9570, -2610, -1305)), 0,
    0, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0288 : BasePool := (.node gPool8p24_pool24_part_0286
    gPool8p24_pool24_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0289 : BasePool := (.leaf ⟨((-5655, 2610, -7830), (7830,
    -1305, -6090), (-2610, -9570,
    -1305)), 0, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0290 : BasePool := (.leaf ⟨((1305, 9918, -174), (-9570,
    1305, 2610), (2610, -174, 9657)),
    0, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0291 : BasePool := (.node gPool8p24_pool24_part_0289
    gPool8p24_pool24_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0292 : BasePool := (.node gPool8p24_pool24_part_0288
    gPool8p24_pool24_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0293 : BasePool := (.leaf ⟨((-5655, 2610, 7830), (-6786,
    -6873, -2610), (4698,
    -6786, 5655)), 0, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0294 : BasePool := (.leaf ⟨((-7047, 3654, -6090), (-6090,
    1305, 7830), (3654, 9222,
    1305)), 0, 1, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0295 : BasePool := (.node gPool8p24_pool24_part_0293
    gPool8p24_pool24_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0296 : BasePool := (.leaf ⟨((1595, 7540, 6380), (9860,
    -1595, -580), (580, 6380,
    -7685)), 3, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0297 : BasePool := (.leaf ⟨((1305, 7830, -6090), (-6090,
    5481, 5742), (7830, 2958, 5481)),
    0, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0298 : BasePool := (.node gPool8p24_pool24_part_0296
    gPool8p24_pool24_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0299 : BasePool := (.node gPool8p24_pool24_part_0295
    gPool8p24_pool24_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0300 : BasePool := (.node gPool8p24_pool24_part_0292
    gPool8p24_pool24_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0301 : BasePool := (.leaf ⟨((-1035, -8280, -5520), (-552,
    5589, -8280),
    (9936, -552, -1035)), 0, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0302 : BasePool := (.leaf ⟨((4347, 5796, 6900), (-8004,
    6003, 0), (-4140,
    -5520, 7245)), 0, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0303 : BasePool := (.node gPool8p24_pool24_part_0301
    gPool8p24_pool24_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0304 : BasePool := (.leaf ⟨((-5075, -2900, 8120), (6380,
    5075, 5800),
    (-5800, 8120, -725)), 2, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0305 : BasePool := (.leaf ⟨((-1305, -7830, -6090), (9222,
    1305, -3654), (3654,
    -6090, 7047)), 0, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0306 : BasePool := (.node gPool8p24_pool24_part_0304
    gPool8p24_pool24_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0307 : BasePool := (.node gPool8p24_pool24_part_0303
    gPool8p24_pool24_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0308 : BasePool := (.leaf ⟨((4089, 7830, -4698), (-7830,
    5655, 2610),
    (4698, 2610, 8439)), 0, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0309 : BasePool := (.leaf ⟨((1595, -7540, 6380), (-9860,
    -1595, 580), (580,
    -6380, -7685)), 1, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0310 : BasePool := (.node gPool8p24_pool24_part_0308
    gPool8p24_pool24_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0311 : BasePool := (.leaf ⟨((-8901, -1932, -4140), (4140,
    -7245, -5520),
    (-1932, -6624, 7245)), 0, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0312 : BasePool := (.leaf ⟨((3973, 9164, 580), (-8236,
    3277,
    4640), (4060,
    -2320, 8845)), 3, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0313 : BasePool := (.node gPool8p24_pool24_part_0311
    gPool8p24_pool24_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0314 : BasePool := (.node gPool8p24_pool24_part_0310
    gPool8p24_pool24_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0315 : BasePool := (.node gPool8p24_pool24_part_0307
    gPool8p24_pool24_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0316 : BasePool := (.node gPool8p24_pool24_part_0300
    gPool8p24_pool24_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0317 : BasePool := (.node gPool8p24_pool24_part_0285
    gPool8p24_pool24_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0318 : BasePool := (.leaf ⟨((-1595, -9628,
    -2204), (-9860, 1421, 928), (-580, 2320, -9715)), 3, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0319 : BasePool := (.leaf ⟨((-8555, -928, 5104),
    (-4640, 5771, -6728), (-2320, -8120, -5365)), 3, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0320 : BasePool := (.node gPool8p24_pool24_part_0318
    gPool8p24_pool24_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0321 : BasePool := (.leaf ⟨((-7785, -3630,
    -5130), (6030, -6615, -4470), (-1770, -6570, 7335)), 0, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0322 : BasePool := (.leaf ⟨((7685, 580, 6380),
    (-4292, -6931, 5800), (4756, -7192, -5075)), 3, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0323 : BasePool := (.node gPool8p24_pool24_part_0321
    gPool8p24_pool24_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0324 : BasePool := (.node gPool8p24_pool24_part_0320
    gPool8p24_pool24_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0325 : BasePool := (.leaf ⟨((7015,
    4094, 5842), (-2530, -6233, 7406), (6670, -6670, -3335)), 3, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0326 : BasePool := (.leaf ⟨((-5543, -8326,
    230), (-5750, 4025, 7130), (-6026, 3818, -7015)), 4, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0327 : BasePool := (.node gPool8p24_pool24_part_0325
    gPool8p24_pool24_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0328 : BasePool := (.leaf ⟨((4205, 8120,
    -4060), (8120, -1363, 5684), (4060, -5684, -7163)), 1, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0329 : BasePool := (.leaf ⟨((-855, 3510, -9330),
    (-4470, -8505, -2790), (-8910, 3930, 2295)), 0, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0330 : BasePool := (.node gPool8p24_pool24_part_0328
    gPool8p24_pool24_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0331 : BasePool := (.node gPool8p24_pool24_part_0327
    gPool8p24_pool24_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0332 : BasePool := (.node gPool8p24_pool24_part_0324
    gPool8p24_pool24_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0333 : BasePool := (.leaf ⟨((-5895, 2010, -7830), (-6570,
    4455, 6090), (4710, 8730, -1305)), 0, 0, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0334 : BasePool := (.leaf ⟨((5895, -2430, 7710), (-3090,
    -9495, -630), (7470, -2010, -6345)), 0, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0335 : BasePool := (.node gPool8p24_pool24_part_0333
    gPool8p24_pool24_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0336 : BasePool := (.leaf ⟨((4025, 2254, -8878), (8050,
    -5497, 2254), (-4370, -8050, -4025)), 3, 5, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0337 : BasePool := (.leaf ⟨((3335, -6670, 6670), (230,
    -7015, -7130), (9430, 2530, -2185)), 2, 0, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0338 : BasePool := (.node gPool8p24_pool24_part_0336
    gPool8p24_pool24_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0339 : BasePool := (.node gPool8p24_pool24_part_0335
    gPool8p24_pool24_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0340 : BasePool := (.leaf ⟨((1065, -7470, -6570), (4770,
    -5415, 6930), (-8730, -3870, 2985)), 0, 0,
    11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0341 : BasePool := (.leaf ⟨((-5625, 4950, -6630), (8250,
    2745, -4950), (-630, -8250, -5625)), 0, 0, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0342 : BasePool := (.node gPool8p24_pool24_part_0340
    gPool8p24_pool24_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0343 : BasePool := (.leaf ⟨((7335, -5130, 4470), (1770,
    7785, 6030), (-6570, -3630, 6615)), 0, 0,
    14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0344 : BasePool := (.leaf ⟨((7015, -4462, 5566), (-2530,
    -8855, -3910), (6670, 1334, -7337)), 3, 6, 0,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0345 : BasePool := (.node gPool8p24_pool24_part_0343
    gPool8p24_pool24_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0346 : BasePool := (.node gPool8p24_pool24_part_0342
    gPool8p24_pool24_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0347 : BasePool := (.node gPool8p24_pool24_part_0339
    gPool8p24_pool24_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0348 : BasePool := (.node gPool8p24_pool24_part_0332
    gPool8p24_pool24_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0349 : BasePool := (.leaf ⟨((-5515, 680, -8320), (5720,
    -6955, -4360),
    (-6080, -7160, 3445)), 1, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0350 : BasePool := (.leaf ⟨((-5555, -3920, -7340),
    (-8320,
    2765, 4820),
    (140, 8780, -4795)), 1, 0, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0351 : BasePool := (.node gPool8p24_pool24_part_0349
    gPool8p24_pool24_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0352 : BasePool := (.leaf ⟨((755, 9920, 1060), (-1520,
    1165,
    -9820),
    (-9860, 580, 1595)), 2, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0353 : BasePool := (.leaf ⟨((205, -1120, 9940), (-7280,
    -6835, -620), (6860,
    -7220, -955)), 3, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0354 : BasePool := (.node gPool8p24_pool24_part_0352
    gPool8p24_pool24_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0355 : BasePool := (.node gPool8p24_pool24_part_0351
    gPool8p24_pool24_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0356 : BasePool := (.leaf ⟨((9205, 560, 3880), (3440,
    3595,
    -8680),
    (-1880, 9320, 3115)), 3, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0357 : BasePool := (.leaf ⟨((-3255, 450, -9450), (450,
    -9975, -630), (-9450,
    -630, 3225)), 0, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0358 : BasePool := (.node gPool8p24_pool24_part_0356
    gPool8p24_pool24_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0359 : BasePool := (.leaf ⟨((1495, -3266, 9338), (9890,
    713,
    -1334), (-230,
    9430, 3335)), 2, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0360 : BasePool := (.leaf ⟨((-3335, 1334, 9338), (230,
    9913,
    -1334), (-9430, -230,
    -3335)), 4, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0361 : BasePool := (.node gPool8p24_pool24_part_0359
    gPool8p24_pool24_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0362 : BasePool := (.node gPool8p24_pool24_part_0358
    gPool8p24_pool24_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0363 : BasePool := (.node gPool8p24_pool24_part_0355
    gPool8p24_pool24_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0364 : BasePool := (.leaf ⟨((-595, 8780, 4760), (3980,
    -4165,
    8180), (9160, 2380, -3245)), 1, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0365 : BasePool := (.leaf ⟨((5365, 7480, -3920), (8120,
    -5845, -40),
    (-2320, -3160, -9205)), 1, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0366 : BasePool := (.node gPool8p24_pool24_part_0364
    gPool8p24_pool24_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0367 : BasePool := (.leaf ⟨((755, -7300, 6800), (4700,
    -5755,
    -6700), (8800, 3700, 2995)), 1, 0, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0368 : BasePool := (.leaf ⟨((245, -6640, 7480), (6160,
    5995,
    5120),
    (-7880, 4480, 4235)), 2, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0369 : BasePool := (.node gPool8p24_pool24_part_0367
    gPool8p24_pool24_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0370 : BasePool := (.node gPool8p24_pool24_part_0366
    gPool8p24_pool24_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0371 : BasePool := (.leaf ⟨((-8315, 1420, -5380), (4820,
    -2995, -8240), (-2780, -9440, 1805)), 2, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0372 : BasePool := (.leaf ⟨((3595, -3440, -8680), (-560,
    9205, -3880), (9320, 1880, 3115)), 2, 0, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0373 : BasePool := (.node gPool8p24_pool24_part_0371
    gPool8p24_pool24_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0374 : BasePool := (.leaf ⟨((-1555, -5720, 8060),
    (-9880, 685, -1420), (260, -8180, -5755)), 3, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0375 : BasePool := (.leaf ⟨((245, 6160, 7880), (6640,
    -5995, 4480), (7480, 5120, -4235)), 3, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0376 : BasePool := (.node gPool8p24_pool24_part_0374
    gPool8p24_pool24_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0377 : BasePool := (.node gPool8p24_pool24_part_0373
    gPool8p24_pool24_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0378 : BasePool := (.node gPool8p24_pool24_part_0370
    gPool8p24_pool24_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0379 : BasePool := (.node gPool8p24_pool24_part_0363
    gPool8p24_pool24_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0380 : BasePool := (.node gPool8p24_pool24_part_0348
    gPool8p24_pool24_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0381 : BasePool := (.node gPool8p24_pool24_part_0317
    gPool8p24_pool24_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0382 : BasePool := (.leaf ⟨((-8645, 1460, -4820), (4940,
    595, -8680), (-980, -9880, -1235)), 3, 0, 16,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0383 : BasePool := (.leaf ⟨((7685, -6380, -580), (3980,
    4045, 8240), (-5020, -6560, 5645)), 3, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0384 : BasePool := (.node gPool8p24_pool24_part_0382
    gPool8p24_pool24_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0385 : BasePool := (.leaf ⟨((8845, -4060, 2320), (-1340,
    2555, 9580), (-4480, -8780, 1715)), 3, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0386 : BasePool := (.leaf ⟨((-1555, -8060, -5720), (-260,
    -5755, 8180), (-9880, 1420, 685)), 4, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0387 : BasePool := (.node gPool8p24_pool24_part_0385
    gPool8p24_pool24_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0388 : BasePool := (.node gPool8p24_pool24_part_0384
    gPool8p24_pool24_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0389 : BasePool := (.leaf ⟨((-4743, -7074, 5250), (4410,
    3255, 8370), (-7626, 6282, 1575)), 0, 1,
    22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0390 : BasePool := (.leaf ⟨((8361, -1770, -5202), (-2850,
    -9495, -1350), (-4698, 2610, -8439)), 0, 2,
    19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0391 : BasePool := (.node gPool8p24_pool24_part_0389
    gPool8p24_pool24_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0392 : BasePool := (.leaf ⟨((2727, 9414, 2010), (3870,
    -2985, 8730), (8814, -1602, -4455)), 0,
    4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0393 : BasePool := (.leaf ⟨((-3465, 6534, -6738), (6930,
    -3063, -6534), (-6330, -6930, -3465)), 0, 5,
    20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0394 : BasePool := (.node gPool8p24_pool24_part_0392
    gPool8p24_pool24_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0395 : BasePool := (.node gPool8p24_pool24_part_0391
    gPool8p24_pool24_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0396 : BasePool := (.node gPool8p24_pool24_part_0388
    gPool8p24_pool24_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0397 : BasePool := (.leaf ⟨((855, 4446, 8922), (-3510,
    -8247, 4446), (9330,
    -3510, 855)), 0, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0398 : BasePool := (.leaf ⟨((725, 9976, 232), (-8120,
    725,
    -5800), (-5800, 232,
    8149)), 4, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0399 : BasePool := (.node gPool8p24_pool24_part_0397
    gPool8p24_pool24_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0400 : BasePool := (.leaf ⟨((-855, -4470, -8910), (3510,
    -8505, 3930), (-9330,
    -2790, 2295)), 0, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0401 : BasePool := (.leaf ⟨((-3255, -8550, 4050), (-8550,
    825, -5130), (4050, -5130,
    -7575)), 0, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0402 : BasePool := (.node gPool8p24_pool24_part_0400
    gPool8p24_pool24_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0403 : BasePool := (.node gPool8p24_pool24_part_0399
    gPool8p24_pool24_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0404 : BasePool := (.leaf ⟨((1575, 8370, 5250), (9870,
    -1575, -450), (450,
    5250, -8505)), 0, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0405 : BasePool := (.leaf ⟨((3225, -630, 9450), (-630,
    -9975, -450), (9450, -450,
    -3255)), 0, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0406 : BasePool := (.node gPool8p24_pool24_part_0404
    gPool8p24_pool24_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0407 : BasePool := (.leaf ⟨((-2745, -3630, -8910),
    (-8910,
    4455, 930), (3630,
    8190, -4455)), 0, 0, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0408 : BasePool := (.leaf ⟨((6345, 7710, -630), (-7470,
    5895, -3090), (-2010, 2430,
    9495)), 0, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0409 : BasePool := (.node gPool8p24_pool24_part_0407
    gPool8p24_pool24_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0410 : BasePool := (.node gPool8p24_pool24_part_0406
    gPool8p24_pool24_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0411 : BasePool := (.node gPool8p24_pool24_part_0403
    gPool8p24_pool24_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0412 : BasePool := (.node gPool8p24_pool24_part_0396
    gPool8p24_pool24_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0413 : BasePool := (.leaf ⟨((585, 9870, -1530), (-7470,
    -585, -6630), (-6630, 1530, 7335)), 0, 0, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0414 : BasePool := (.leaf ⟨((3955, 6820, 6160), (9020,
    -4165,
    -1180), (1760, 6020, -7795)), 1, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0415 : BasePool := (.node gPool8p24_pool24_part_0413
    gPool8p24_pool24_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0416 : BasePool := (.leaf ⟨((6955, 4840, 5320), (1960,
    5845,
    -7880), (-6920, 6520, 3115)), 1, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0417 : BasePool := (.leaf ⟨((245, 8120, 5840), (4280,
    -5365,
    7280),
    (9040, 2320, -3605)), 1, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0418 : BasePool := (.node gPool8p24_pool24_part_0416
    gPool8p24_pool24_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0419 : BasePool := (.node gPool8p24_pool24_part_0415
    gPool8p24_pool24_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0420 : BasePool := (.leaf ⟨((-7085, -6920, 1420), (-4280,
    2605, -8660), (5620, -6740, -4805)), 1, 0, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0421 : BasePool := (.leaf ⟨((9395, 3380, -640), (20,
    -1915,
    -9820), (-3440, 9220, -1805)), 1, 0, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0422 : BasePool := (.node gPool8p24_pool24_part_0420
    gPool8p24_pool24_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0423 : BasePool := (.leaf ⟨((-9205, 3920, 40), (-2320,
    -5365, -8120), (-3160, -7480, 5845)), 2, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0424 : BasePool := (.leaf ⟨((-4205, -3080, 8540), (8120,
    -5485, 2020), (4060, 7780, 4805)), 2, 0, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0425 : BasePool := (.node gPool8p24_pool24_part_0423
    gPool8p24_pool24_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0426 : BasePool := (.node gPool8p24_pool24_part_0422
    gPool8p24_pool24_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0427 : BasePool := (.node gPool8p24_pool24_part_0419
    gPool8p24_pool24_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0428 : BasePool := (.leaf ⟨((-6395,
    -4180, 6460), (-4180, -5165, -7480), (6460, -7480, 1555)), 3, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0429 : BasePool := (.leaf ⟨((3245, 280,
    -9460), (6520, -7315, 2020), (-6860, -6820, -2555)), 3, 0, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0430 : BasePool := (.node gPool8p24_pool24_part_0428
    gPool8p24_pool24_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0431 : BasePool := (.leaf ⟨((8645,
    -980, 4940), (4820, -1235, -8680), (1460, 9880, -595)), 3, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0432 : BasePool := (.leaf ⟨((755, -4220,
    -9040), (9820, -1285, 1420), (-1760, -8980, 4045)), 3, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0433 : BasePool := (.node gPool8p24_pool24_part_0431
    gPool8p24_pool24_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0434 : BasePool := (.node gPool8p24_pool24_part_0430
    gPool8p24_pool24_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0435 : BasePool := (.leaf ⟨((-9355, -3080, 1760), (-3080,
    9515, 280), (-1760, -280, -9845)), 3, 0, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0436 : BasePool := (.leaf ⟨((-7675, -6380, 700), (-3500,
    5075, 7880), (-5380, 5800, -6125)), 4, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0437 : BasePool := (.node gPool8p24_pool24_part_0435
    gPool8p24_pool24_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0438 : BasePool := (.leaf ⟨((2245, 3500, -9100), (-3500,
    9005, 2600), (9100, 2600, 3245)), 4, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0439 : BasePool := (.leaf ⟨((4525,
    8120, -3700), (-8600, 5075, 620), (2380, 2900, 9275)), 4, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0440 : BasePool := (.node gPool8p24_pool24_part_0438
    gPool8p24_pool24_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0441 : BasePool := (.node gPool8p24_pool24_part_0437
    gPool8p24_pool24_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0442 : BasePool := (.node gPool8p24_pool24_part_0434
    gPool8p24_pool24_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0443 : BasePool := (.node gPool8p24_pool24_part_0427
    gPool8p24_pool24_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0444 : BasePool := (.node gPool8p24_pool24_part_0412
    gPool8p24_pool24_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0445 : BasePool := (.leaf ⟨((9595, 980, 2660), (-2380,
    7885,
    5680), (-1540, -6080, 7795)), 4, 0,
    18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0446 : BasePool := (.leaf ⟨((2555, 4060, -8780), (1340,
    8845, 4480), (9580, -2320, 1715)), 4, 0, 20,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0447 : BasePool := (.node gPool8p24_pool24_part_0445
    gPool8p24_pool24_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0448 : BasePool := (.leaf ⟨((-955, 6460, -7580), (-1660,
    7405, 6520), (9820, 1880, 365)), 4, 0, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0449 : BasePool := (.leaf ⟨((-9005, 20, -4360), (-4180,
    -2885, 8620), (-1240, 9580, 2605)), 4, 0, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0450 : BasePool := (.node gPool8p24_pool24_part_0448
    gPool8p24_pool24_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0451 : BasePool := (.node gPool8p24_pool24_part_0447
    gPool8p24_pool24_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0452 : BasePool := (.leaf ⟨((2871, -522, 9570), (-8478,
    4521, 2790), (-4470, -8910, 855)), 0, 1,
    11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0453 : BasePool := (.leaf ⟨((-7065, -1470, 6930), (5334,
    5337, 6570), (-4662, 8334, -2985)), 0, 1, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0454 : BasePool := (.node gPool8p24_pool24_part_0452
    gPool8p24_pool24_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0455 : BasePool := (.leaf ⟨((1575, 5250, 8370), (-7626,
    -4743, 4410), (6282, -7074, 3255)), 0, 1,
    15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0456 : BasePool := (.leaf ⟨((1929, -8478, 4950), (-4122,
    3879, 8250), (-8910, -3630, -2745)), 0, 1, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0457 : BasePool := (.node gPool8p24_pool24_part_0455
    gPool8p24_pool24_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0458 : BasePool := (.node gPool8p24_pool24_part_0454
    gPool8p24_pool24_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0459 : BasePool := (.node gPool8p24_pool24_part_0451
    gPool8p24_pool24_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0460 : BasePool := (.leaf ⟨((-4089, 4698, -7830), (8802,
    4311, -2010), (2430, -7710,
    -5895)), 0, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0461 : BasePool := (.leaf ⟨((-5337, 8334, -1470), (-6570,
    -2985, 6930), (5334, 4662,
    7065)), 0, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0462 : BasePool := (.node gPool8p24_pool24_part_0460
    gPool8p24_pool24_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0463 : BasePool := (.leaf ⟨((8247, -5454, 1530), (-4950,
    -5625, 6630), (-2754,
    -6222, -7335)), 0, 1, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0464 : BasePool := (.leaf ⟨((-9225, -3870, -150), (3258,
    -7545, -5706), (2094,
    -5310, 8217)), 0, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0465 : BasePool := (.node gPool8p24_pool24_part_0463
    gPool8p24_pool24_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0466 : BasePool := (.node gPool8p24_pool24_part_0462
    gPool8p24_pool24_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0467 : BasePool := (.leaf ⟨((2295, -9330, -2790), (2202,
    -2295,
    9486), (-9486, -2790, 1527)), 0, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0468 : BasePool := (.leaf ⟨((4599, -8550, -2418), (8370,
    3255, 4410),
    (-2982, -4050, 8649)), 0, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0469 : BasePool := (.node gPool8p24_pool24_part_0467
    gPool8p24_pool24_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0470 : BasePool := (.leaf ⟨((9639, 1890, 1902), (1530,
    -9705, 1890),
    (2202, -1530, -9639)), 0, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0471 : BasePool := (.leaf ⟨((-6327, 6630, 4014), (-4386,
    -7335, 5202),
    (6390, 1530, 7545)), 0, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0472 : BasePool := (.node gPool8p24_pool24_part_0470
    gPool8p24_pool24_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0473 : BasePool := (.node gPool8p24_pool24_part_0469
    gPool8p24_pool24_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0474 : BasePool := (.node gPool8p24_pool24_part_0466
    gPool8p24_pool24_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0475 : BasePool := (.node gPool8p24_pool24_part_0459
    gPool8p24_pool24_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0476 : BasePool := (.leaf ⟨((9657, 2010,
    -1674), (-174, -5895, -8082), (-2610, 7830, -5655)), 0, 2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0477 : BasePool := (.leaf ⟨((-1305, -9570,
    2610), (-7062, 2745, 6534), (-6966, -990, -7113)), 0, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0478 : BasePool := (.node gPool8p24_pool24_part_0476
    gPool8p24_pool24_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0479 : BasePool := (.leaf ⟨((-2439,
    -9570, -1602), (-8490, 1305, 5130), (-4698, 2610, -8439)), 0, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0480 : BasePool := (.leaf ⟨((2295, 2790,
    -9330), (9486, 1527, 2790), (2202, -9486, -2295)), 0, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0481 : BasePool := (.node gPool8p24_pool24_part_0479
    gPool8p24_pool24_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0482 : BasePool := (.node gPool8p24_pool24_part_0478
    gPool8p24_pool24_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0483 : BasePool := (.leaf ⟨((-9351, -582, -3510), (2418,
    6201, -7470), (2610, -7830, -5655)), 0, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0484 : BasePool := (.leaf ⟨((-297, 6846, 7290), (-4470,
    -6615, 6030), (8946, -3078, 3255)), 0, 4, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0485 : BasePool := (.node gPool8p24_pool24_part_0483
    gPool8p24_pool24_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0486 : BasePool := (.leaf ⟨((9495, 2358, 2094), (-2430,
    9705, 90), (-2010, -594, 9783)), 0, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0487 : BasePool := (.leaf ⟨((855,
    8406, 5358), (-8910, -1767, 4194), (4470, -5130, 7335)), 0, 5, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0488 : BasePool := (.node gPool8p24_pool24_part_0486
    gPool8p24_pool24_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0489 : BasePool := (.node gPool8p24_pool24_part_0485
    gPool8p24_pool24_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0490 : BasePool := (.node gPool8p24_pool24_part_0482
    gPool8p24_pool24_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0491 : BasePool := (.leaf ⟨((5655, 1278, 8154), (7830,
    2295,
    -5790), (-2610, 9654, 297)), 0, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0492 : BasePool := (.leaf ⟨((3465, -9342, -906), (9270,
    3255, 1890), (-1470, -1494, 9783)), 0, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0493 : BasePool := (.node gPool8p24_pool24_part_0491
    gPool8p24_pool24_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0494 : BasePool := (.leaf ⟨((-7305, 6390, -2430), (2430,
    5751, 7818), (6390, 5118, -5751)), 0, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0495 : BasePool := (.leaf ⟨((-9225, -3186, -2202),
    (-1350,
    7977, -5886), (3630, -5130, -7785)), 0, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0496 : BasePool := (.node gPool8p24_pool24_part_0494
    gPool8p24_pool24_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0497 : BasePool := (.node gPool8p24_pool24_part_0493
    gPool8p24_pool24_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0498 : BasePool := (.leaf ⟨((-2295, -66, 9738), (-8490,
    -4887, -2034), (4770, -8730, 1065)), 0, 6, 16,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0499 : BasePool := (.leaf ⟨((1575, 8166, 5562), (5250,
    -5463, 6534), (8370, 1890, -5145)), 0, 6, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0500 : BasePool := (.node gPool8p24_pool24_part_0498
    gPool8p24_pool24_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0501 : BasePool := (.leaf ⟨((-8051, -5468, 2320), (4700,
    -3475, 8120), (-3632, 7624, 5365)), 1, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0502 : BasePool := (.leaf ⟨((4819, 8392, -2540), (8120,
    -5365, -2320), (-3308, -944, -9395)), 1, 1, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0503 : BasePool := (.node gPool8p24_pool24_part_0501
    gPool8p24_pool24_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0504 : BasePool := (.node gPool8p24_pool24_part_0500
    gPool8p24_pool24_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0505 : BasePool := (.node gPool8p24_pool24_part_0497
    gPool8p24_pool24_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0506 : BasePool := (.node gPool8p24_pool24_part_0490
    gPool8p24_pool24_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0507 : BasePool := (.node gPool8p24_pool24_part_0475
    gPool8p24_pool24_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0508 : BasePool := (.node gPool8p24_pool24_part_0444
    gPool8p24_pool24_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0509 : BasePool := (.node gPool8p24_pool24_part_0381
    gPool8p24_pool24_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p24_pool24_part_0510 : BasePool := (.node gPool8p24_pool24_part_0254
    gPool8p24_pool24_part_0509)

/-- Generated certificate root. -/
noncomputable def pool24 : BasePool := gPool8p24_pool24_part_0510

theorem pool24_ok : poolValid 23 29 dirs23 dirs29 pool24 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
