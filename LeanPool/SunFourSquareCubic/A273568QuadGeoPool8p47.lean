/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p47 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool47` for the quad geo pool8p47 case. -/
noncomputable abbrev gPool8p47_pool47Part0000 : BasePool := (.leaf ⟨((2603, 9304, 2600), (-3896,
    -1453, 9100), (8840, -3380, 3245)), 3, 1, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0001 : BasePool := (.leaf ⟨((1723, 9764, -1340), (-2764,
    -827,
    -9580), (-9460, 2020, 2555)), 3, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0002 : BasePool := (.node gPool8p47_pool47Part0000
    gPool8p47_pool47Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0003 : BasePool := (.leaf ⟨((-6643, -1724, 7280), (4676,
    6643, 5840), (-5840, 7280, -3605)), 3, 1, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0004 : BasePool := (.leaf ⟨((-6349, -2432, 7340), (4960,
    6005,
    6280), (-5932, 7624, -2605)), 3, 1, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0005 : BasePool := (.node gPool8p47_pool47Part0003
    gPool8p47_pool47Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0006 : BasePool := (.node gPool8p47_pool47Part0002
    gPool8p47_pool47Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0007 : BasePool := (.leaf ⟨((3851, -200, -9232),
    (-8632, 3475, -3676), (3280, 9380, 1165)), 3, 2, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0008 : BasePool := (.leaf ⟨((1019, 9940, -508), (-9892,
    955, -1156), (-1100, 620, 9925)), 3, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0009 : BasePool := (.node gPool8p47_pool47Part0007
    gPool8p47_pool47Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0010 : BasePool := (.leaf ⟨((2005, -7720, 6040), (2936,
    6355, 7148), (-9352, 340, 3539)), 3, 2, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0011 : BasePool := (.leaf ⟨((757, 80, 9976), (8240,
    -5645,
    -580), (5624, 8260, -493)), 3, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0012 : BasePool := (.node gPool8p47_pool47Part0010
    gPool8p47_pool47Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0013 : BasePool := (.node gPool8p47_pool47Part0009
    gPool8p47_pool47Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0014 : BasePool := (.node gPool8p47_pool47Part0006
    gPool8p47_pool47Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0015 : BasePool := (.leaf ⟨((365, -9320, 3620),
    (-2456, -3595, -9008), (9692, -560, -2419)), 3, 2, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0016 : BasePool := (.leaf ⟨((-7379, -6520, -1772),
    (-472, 3115, -9496), (6740, -6920, -2605)), 3, 2, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0017 : BasePool := (.node gPool8p47_pool47Part0015
    gPool8p47_pool47Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0018 : BasePool := (.leaf ⟨((-6125, -5380,
    5800), (5884, 1805, 7888), (-5288, 8240, 2059)), 3, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0019 : BasePool := (.leaf ⟨((-8747, -1240, 4696),
    (4280, 2605, 8660), (-2296, 9580, -1747)), 3, 3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0020 : BasePool := (.node gPool8p47_pool47Part0018
    gPool8p47_pool47Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0021 : BasePool := (.node gPool8p47_pool47Part0017
    gPool8p47_pool47Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0022 : BasePool := (.leaf ⟨((235, 9920,
    -1280), (6976, 755, 7132), (7168, -1060, -6899)), 3, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0023 : BasePool := (.leaf ⟨((-8659, 40, 5012),
    (4088, 5845, 7016), (-2900, 8120, -5075)), 3, 3, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0024 : BasePool := (.node gPool8p47_pool47Part0022
    gPool8p47_pool47Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0025 : BasePool := (.leaf ⟨((-1229, -8620,
    -4928), (-428, -4915, 8704), (-9920, 1280, 235)), 3, 3, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0026 : BasePool := (.leaf ⟨((-4525, -8120,
    -3700), (3256, -5365, 7792), (-8308, 2320, 5069)), 3, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0027 : BasePool := (.node gPool8p47_pool47Part0025
    gPool8p47_pool47Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0028 : BasePool := (.node gPool8p47_pool47Part0024
    gPool8p47_pool47Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0029 : BasePool := (.node gPool8p47_pool47Part0021
    gPool8p47_pool47Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0030 : BasePool := (.node gPool8p47_pool47Part0014
    gPool8p47_pool47Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0031 : BasePool := (.leaf ⟨((4795, -5380, 6940), (-8396,
    -5125, 1828), (2572, -6700, -6971)), 3, 3, 10,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0032 : BasePool := (.leaf ⟨((-1421, -2320, 9628), (6128,
    7435, 2696), (-7780, 6280, 365)), 3, 3, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0033 : BasePool := (.node gPool8p47_pool47Part0031
    gPool8p47_pool47Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0034 : BasePool := (.leaf ⟨((-7483, -6380, 1844), (1060,
    1595, 9820), (-6556, 7540, -517)), 3, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0035 : BasePool := (.leaf ⟨((-2933, 3080, -9056), (-8120,
    4205, 4060), (5056, 8540, 1267)), 3, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0036 : BasePool := (.node gPool8p47_pool47Part0034
    gPool8p47_pool47Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0037 : BasePool := (.node gPool8p47_pool47Part0033
    gPool8p47_pool47Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0038 : BasePool := (.leaf ⟨((1141, -9880, -1088), (-3112,
    685, -9484), (9440, 1420, -2995)), 3, 3,
    11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0039 : BasePool := (.leaf ⟨((-3605, -2320, 9040), (304,
    -9715, -2372), (9328, -580, 3571)), 3, 3, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0040 : BasePool := (.node gPool8p47_pool47Part0038
    gPool8p47_pool47Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0041 : BasePool := (.leaf ⟨((-5947, -6860, -4204),
    (-6460,
    955, 7580), (-4796, 7220, -4997)), 3, 3,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0042 : BasePool := (.leaf ⟨((-59, 9260, -3788), (5212,
    -3205, -7916), (-8540, -2020, -4805)), 3, 3, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0043 : BasePool := (.node gPool8p47_pool47Part0041
    gPool8p47_pool47Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0044 : BasePool := (.node gPool8p47_pool47Part0040
    gPool8p47_pool47Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0045 : BasePool := (.node gPool8p47_pool47Part0037
    gPool8p47_pool47Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0046 : BasePool := (.leaf ⟨((-685, -5720, 8180), (-7064,
    -5515, -4448), (7052,
    -6080, -3661)), 3, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0047 : BasePool := (.leaf ⟨((-9043, -3980, -1576),
    (-1460,
    -595, 9880), (-4024,
    9160, -43)), 3, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0048 : BasePool := (.node gPool8p47_pool47Part0046
    gPool8p47_pool47Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0049 : BasePool := (.leaf ⟨((1939, -9352, 2980), (9800,
    1675, -1120), (548,
    3136, 9485)), 3, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0050 : BasePool := (.leaf ⟨((325, 7700, -6380), (-2332,
    -6149, -7540), (-9724, 1732,
    1595)), 3, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0051 : BasePool := (.node gPool8p47_pool47Part0049
    gPool8p47_pool47Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0052 : BasePool := (.node gPool8p47_pool47Part0048
    gPool8p47_pool47Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0053 : BasePool := (.leaf ⟨((-3947, 6896, -6080), (9104,
    3853, -1540),
    (1280, -6140, -7795)), 3, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0054 : BasePool := (.leaf ⟨((2771, -9428, 1880), (2540,
    2605, 9320), (-9272,
    -2104, 3115)), 3, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0055 : BasePool := (.node gPool8p47_pool47Part0053
    gPool8p47_pool47Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0056 : BasePool := (.leaf ⟨((-7403, -6496, -1760),
    (-1504,
    4147, -8980),
    (6560, -6380, -4045)), 3, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0057 : BasePool := (.leaf ⟨((9811, 1352, 1420), (-1960,
    6955, 6920), (-52,
    -7064, 7085)), 3, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0058 : BasePool := (.node gPool8p47_pool47Part0056
    gPool8p47_pool47Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0059 : BasePool := (.node gPool8p47_pool47Part0055
    gPool8p47_pool47Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0060 : BasePool := (.node gPool8p47_pool47Part0052
    gPool8p47_pool47Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0061 : BasePool := (.node gPool8p47_pool47Part0045
    gPool8p47_pool47Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0062 : BasePool := (.node gPool8p47_pool47Part0030
    gPool8p47_pool47Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0063 : BasePool := (.leaf ⟨((-43, 4024,
    -9160), (1576, -9043, -3980), (-9880, -1460, -595)), 3, 4, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0064 : BasePool := (.leaf ⟨((-3661, -7052,
    6080), (-8180, -685, -5720), (4448, -7064, -5515)), 3, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0065 : BasePool := (.node gPool8p47_pool47Part0063
    gPool8p47_pool47Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0066 : BasePool := (.leaf ⟨((-245,
    824, -9968), (7880, -6125, -700), (-6160, -7868, -499)), 3, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0067 : BasePool := (.leaf ⟨((1805, -9248,
    -3364), (9440, 661, 3248), (-2780, -3760, 8845)), 3, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0068 : BasePool := (.node gPool8p47_pool47Part0066
    gPool8p47_pool47Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0069 : BasePool := (.node gPool8p47_pool47Part0065
    gPool8p47_pool47Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0070 : BasePool := (.leaf ⟨((2005, 5720, 7960), (-200,
    8147,
    -5804), (-9800, 1004, 1747)), 3, 5, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0071 : BasePool := (.leaf ⟨((-1675, 8512, -4984), (5600,
    -3341, -7588), (-8120, -4060, -4205)), 3, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0072 : BasePool := (.node gPool8p47_pool47Part0070
    gPool8p47_pool47Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0073 : BasePool := (.leaf ⟨((1805, -9440, 2780), (-640,
    -2933, -9544), (9820, 1544, -1133)), 3, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0074 : BasePool := (.leaf ⟨((4085, -9128, -304), (-7720,
    -3629, 5228), (-4880, -1900, -8525)), 3, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0075 : BasePool := (.node gPool8p47_pool47Part0073
    gPool8p47_pool47Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0076 : BasePool := (.node gPool8p47_pool47Part0072
    gPool8p47_pool47Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0077 : BasePool := (.node gPool8p47_pool47Part0069
    gPool8p47_pool47Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0078 : BasePool := (.leaf ⟨((-5075, -4204, 7528), (6380,
    4045, 6560), (-5800, 8128, 629)),
    3, 5, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0079 : BasePool := (.leaf ⟨((9325, 3608, -356), (200,
    469,
    9992), (3620, -9320, 365)), 3, 5, 19,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0080 : BasePool := (.node gPool8p47_pool47Part0078
    gPool8p47_pool47Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0081 : BasePool := (.leaf ⟨((9395, 3424, 332), (-2080,
    4885,
    8480), (2740, -8032, 5299)), 3, 5, 20,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0082 : BasePool := (.leaf ⟨((5645, 8260, 80), (-580, 493,
    -9976), (-8240, 5624, 757)), 3, 5, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0083 : BasePool := (.node gPool8p47_pool47Part0081
    gPool8p47_pool47Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0084 : BasePool := (.node gPool8p47_pool47Part0080
    gPool8p47_pool47Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0085 : BasePool := (.leaf ⟨((-5995, 7792, 1856), (-6640,
    -6131, 4292), (4480, 1340, 8845)), 3, 5,
    23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0086 : BasePool := (.leaf ⟨((-9275, -2716, -2588), (2380,
    -9595, 1540), (-2900, 812, 9541)), 3, 5, 23,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0087 : BasePool := (.node gPool8p47_pool47Part0085
    gPool8p47_pool47Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0088 : BasePool := (.leaf ⟨((-2605, 9580, -1240), (8660,
    1747, -4696), (-4280, -2296, -8747)), 3, 6,
    4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0089 : BasePool := (.leaf ⟨((-4805, 8660, 1420), (-8540,
    -4987, 1516), (2020, -484, 9787)), 3, 6, 6,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0090 : BasePool := (.node gPool8p47_pool47Part0088
    gPool8p47_pool47Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0091 : BasePool := (.node gPool8p47_pool47Part0087
    gPool8p47_pool47Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0092 : BasePool := (.node gPool8p47_pool47Part0084
    gPool8p47_pool47Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0093 : BasePool := (.node gPool8p47_pool47Part0077
    gPool8p47_pool47Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0094 : BasePool := (.leaf ⟨((-1925, -9244, -3308), (8620,
    -3205, 3940),
    (-4700, -2092, 8581)), 3, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0095 : BasePool := (.leaf ⟨((-7405, -4040, -5380), (6520,
    -6283, -4256),
    (-1660, -6656, 7283)), 3, 6, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0096 : BasePool := (.node gPool8p47_pool47Part0094
    gPool8p47_pool47Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0097 : BasePool := (.leaf ⟨((3335, -6670, 6670), (9430,
    2185,
    -2530), (230, 7130, 7015)), 2, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0098 : BasePool := (.leaf ⟨((1495, 8050, -5750), (-5750,
    -4025, -7130),
    (-8050, 4370, 4025)), 1, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0099 : BasePool := (.node gPool8p47_pool47Part0097
    gPool8p47_pool47Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0100 : BasePool := (.node gPool8p47_pool47Part0096
    gPool8p47_pool47Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0101 : BasePool := (.leaf ⟨((-1173, 0, 9936), (0, 10005,
    0),
    (-9936, 0, -1173)), 0, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0102 : BasePool := (.leaf ⟨((7685, 4292, -4756), (-580,
    -6931, -7192), (-6380,
    5800, -5075)), 1, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0103 : BasePool := (.node gPool8p47_pool47Part0101
    gPool8p47_pool47Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0104 : BasePool := (.leaf ⟨((-1595, 9628, -2204), (9860,
    1421, -928), (-580,
    -2320, -9715)), 1, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0105 : BasePool := (.leaf ⟨((725, 3016, 9512), (-8120,
    -5365, 2320), (5800, -7888,
    2059)), 3, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0106 : BasePool := (.node gPool8p47_pool47Part0104
    gPool8p47_pool47Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0107 : BasePool := (.node gPool8p47_pool47Part0103
    gPool8p47_pool47Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0108 : BasePool := (.node gPool8p47_pool47Part0100
    gPool8p47_pool47Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0109 : BasePool := (.leaf ⟨((7685, -580, 6380), (-3364,
    -8845,
    3248), (5452, -4640, -6989)), 1, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0110 : BasePool := (.leaf ⟨((8149, 5800, 232), (-232,
    725,
    -9976),
    (-5800, 8120, 725)), 1, 2, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0111 : BasePool := (.node gPool8p47_pool47Part0109
    gPool8p47_pool47Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0112 : BasePool := (.leaf ⟨((4843, -4640, 7424), (4640,
    8555, 2320),
    (-7424, 2320, 6293)), 2, 2, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0113 : BasePool := (.leaf ⟨((-6615, -6030, 4470), (3630,
    -7785, -5130),
    (6570, -1770, 7335)), 0, 0, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0114 : BasePool := (.node gPool8p47_pool47Part0112
    gPool8p47_pool47Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0115 : BasePool := (.node gPool8p47_pool47Part0111
    gPool8p47_pool47Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0116 : BasePool := (.leaf ⟨((-8441, 2990, 4462), (2530,
    9545, -1610), (-4738, -230, -8809)), 3, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0117 : BasePool := (.leaf ⟨((855, 2790, 9570), (1770,
    -9495,
    2610), (9810, 1470, -1305)), 0, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0118 : BasePool := (.node gPool8p47_pool47Part0116
    gPool8p47_pool47Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0119 : BasePool := (.leaf ⟨((9205, 3880, -560), (-1880,
    3115,
    -9320), (-3440, 8680, 3595)), 1, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0120 : BasePool := (.leaf ⟨((-7675, -700, 6380), (5380,
    -6125, 5800),
    (3500, 7880, 5075)), 1, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0121 : BasePool := (.node gPool8p47_pool47Part0119
    gPool8p47_pool47Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0122 : BasePool := (.node gPool8p47_pool47Part0118
    gPool8p47_pool47Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0123 : BasePool := (.node gPool8p47_pool47Part0115
    gPool8p47_pool47Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0124 : BasePool := (.node gPool8p47_pool47Part0108
    gPool8p47_pool47Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0125 : BasePool := (.node gPool8p47_pool47Part0093
    gPool8p47_pool47Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0126 : BasePool := (.node gPool8p47_pool47Part0062
    gPool8p47_pool47Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0127 : BasePool := (.leaf ⟨((-245, -200, 10000), (9800,
    -2005, 200), (2000, 9800, 245)), 1, 0, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0128 : BasePool := (.leaf ⟨((-4795,
    -5380, 6940), (-2980, 8435, 4480), (-8260, 80, -5645)), 2, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0129 : BasePool := (.node gPool8p47_pool47Part0127
    gPool8p47_pool47Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0130 : BasePool := (.leaf ⟨((2765,
    4820, 8320), (8780, -4795, -140), (3920, 7340, -5555)), 2, 0, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0131 : BasePool := (.leaf ⟨((7675, 3620,
    -5300), (3100, -9325, -1880), (-5620, -200, -8275)), 3, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0132 : BasePool := (.node gPool8p47_pool47Part0130
    gPool8p47_pool47Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0133 : BasePool := (.node gPool8p47_pool47Part0129
    gPool8p47_pool47Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0134 : BasePool := (.leaf ⟨((-6835, 1120, 7220), (-7280,
    -205, -6860), (-620, -9940, 955)), 3, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0135 : BasePool := (.leaf ⟨((3177, -6630, 6786), (8814,
    -585, -4698), (3510, 7470, 5655)), 0, 2, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0136 : BasePool := (.node gPool8p47_pool47Part0134
    gPool8p47_pool47Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0137 : BasePool := (.leaf ⟨((-5895, 2010, -7830), (7710,
    4311, -4698), (2430, -8802, -4089)), 0, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0138 : BasePool := (.leaf ⟨((-1675, 5600, -8120), (1120,
    -8075, -5800), (-9800, -1880, 725)), 2, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0139 : BasePool := (.node gPool8p47_pool47Part0137
    gPool8p47_pool47Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0140 : BasePool := (.node gPool8p47_pool47Part0136
    gPool8p47_pool47Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0141 : BasePool := (.node gPool8p47_pool47Part0133
    gPool8p47_pool47Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0142 : BasePool := (.leaf ⟨((-4595, -2660, 8480), (-8260,
    -2245, -5180), (3280, -9380, -1165)), 2,
    0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0143 : BasePool := (.leaf ⟨((245, -7480, 6640), (7880,
    4235,
    4480), (-6160, 5120, 5995)), 2, 0, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0144 : BasePool := (.node gPool8p47_pool47Part0142
    gPool8p47_pool47Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0145 : BasePool := (.leaf ⟨((1305, -9810, 1470), (3654,
    -903, -9270), (9222, 1746, 3465)), 0, 1, 5,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0146 : BasePool := (.leaf ⟨((7335, -4470, -5130), (2526,
    8793, -4050), (6318, 1674, 7575)), 0, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0147 : BasePool := (.node gPool8p47_pool47Part0145
    gPool8p47_pool47Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0148 : BasePool := (.node gPool8p47_pool47Part0144
    gPool8p47_pool47Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0149 : BasePool := (.leaf ⟨((9657, 1926, -1770), (-2610,
    7545, -6030), (174, 6282, 7785)), 0, 1,
    19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0150 : BasePool := (.leaf ⟨((855, 4470, -8910), (-5358,
    -7335, -4194), (-8406, 5130, 1767)), 0, 2, 19,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0151 : BasePool := (.node gPool8p47_pool47Part0149
    gPool8p47_pool47Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0152 : BasePool := (.leaf ⟨((-8649, -4410, 2418), (-4050,
    3255, -8550), (2982, -8370, -4599)), 0, 2,
    21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0153 : BasePool := (.leaf ⟨((-873, -1386, 9870), (-1890,
    -9705, -1530), (9786, -1998, 585)), 0, 4, 3,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0154 : BasePool := (.node gPool8p47_pool47Part0152
    gPool8p47_pool47Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0155 : BasePool := (.node gPool8p47_pool47Part0151
    gPool8p47_pool47Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0156 : BasePool := (.node gPool8p47_pool47Part0148
    gPool8p47_pool47Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0157 : BasePool := (.node gPool8p47_pool47Part0141
    gPool8p47_pool47Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0158 : BasePool := (.leaf ⟨((5481, -3258, -7710), (5742,
    8169, 630), (6090,
    -4770, 6345)), 0, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0159 : BasePool := (.leaf ⟨((-4089, -1998, -8910), (4698,
    7911, -3930), (7830,
    -5790, -2295)), 0, 4, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0160 : BasePool := (.node gPool8p47_pool47Part0158
    gPool8p47_pool47Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0161 : BasePool := (.leaf ⟨((-9495, -2790, 1470), (-3150,
    8169, -4842),
    (150, -5058, -8631)), 0, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0162 : BasePool := (.leaf ⟨((-7305, -5778, 3654), (-6570,
    4455, -6090),
    (1890, -6846, -7047)), 0, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0163 : BasePool := (.node gPool8p47_pool47Part0161
    gPool8p47_pool47Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0164 : BasePool := (.node gPool8p47_pool47Part0160
    gPool8p47_pool47Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0165 : BasePool := (.leaf ⟨((3465, 1746, 9222), (9270,
    903,
    -3654), (-1470, 9810, -1305)), 0, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0166 : BasePool := (.leaf ⟨((5655, -2610, -7830), (7470,
    5655,
    3510), (3510, -7830, 5145)), 0, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0167 : BasePool := (.node gPool8p47_pool47Part0165
    gPool8p47_pool47Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0168 : BasePool := (.leaf ⟨((-2245, 5180, -8260), (9380,
    -1165, -3280), (-2660, -8480, -4595)), 1, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0169 : BasePool := (.leaf ⟨((755, 6800, -7300), (8800,
    2995,
    3700), (4700, -6700, -5755)), 1, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0170 : BasePool := (.node gPool8p47_pool47Part0168
    gPool8p47_pool47Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0171 : BasePool := (.node gPool8p47_pool47Part0167
    gPool8p47_pool47Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0172 : BasePool := (.node gPool8p47_pool47Part0164
    gPool8p47_pool47Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0173 : BasePool := (.leaf ⟨((-2885, -20,
    9580), (4180, -9005, 1240), (8620, 4360, 2605)), 1, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0174 : BasePool := (.leaf ⟨((4205, 2660, -8680),
    (4060, 8005, 4420), (8120, -5380, 2285)), 1, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0175 : BasePool := (.node gPool8p47_pool47Part0173
    gPool8p47_pool47Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0176 : BasePool := (.leaf ⟨((-4915, -8620, 1280),
    (-7220, 3205, -6140), (4880, -3940, -7795)), 1, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0177 : BasePool := (.leaf ⟨((3725, 4880, -7900),
    (-4000, 8525, 3380), (8380, 1900, 5125)), 1, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0178 : BasePool := (.node gPool8p47_pool47Part0176
    gPool8p47_pool47Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0179 : BasePool := (.node gPool8p47_pool47Part0175
    gPool8p47_pool47Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0180 : BasePool := (.leaf ⟨((3245, -9400,
    1100), (-7400, -3245, -5900), (5900, 1100, -8005)), 1, 0, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0181 : BasePool := (.leaf ⟨((-2245, -8260,
    5180), (-2660, -4595, -8480), (9380, -3280, -1165)), 1, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0182 : BasePool := (.node gPool8p47_pool47Part0180
    gPool8p47_pool47Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0183 : BasePool := (.leaf ⟨((-235,
    9920, 1280), (-9920, -395, 1240), (1280, -1240, 9845)), 1, 0, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0184 : BasePool := (.leaf ⟨((-4795, 140,
    -8780), (-7340, -5555, 3920), (-4820, 8320, 2765)), 2, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0185 : BasePool := (.node gPool8p47_pool47Part0183
    gPool8p47_pool47Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0186 : BasePool := (.node gPool8p47_pool47Part0182
    gPool8p47_pool47Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0187 : BasePool := (.node gPool8p47_pool47Part0179
    gPool8p47_pool47Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0188 : BasePool := (.node gPool8p47_pool47Part0172
    gPool8p47_pool47Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0189 : BasePool := (.node gPool8p47_pool47Part0157
    gPool8p47_pool47Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0190 : BasePool := (.leaf ⟨((685, 1420, -9880), (8180,
    -5755, -260), (-5720, -8060, -1555)), 2, 0,
    18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0191 : BasePool := (.leaf ⟨((955, -1660, 9820), (-6460,
    7405, 1880), (-7580, -6520, -365)), 3, 0, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0192 : BasePool := (.node gPool8p47_pool47Part0190
    gPool8p47_pool47Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0193 : BasePool := (.leaf ⟨((1595, 1060, -9820), (-9860,
    755, -1520), (580, 9920, 1165)), 3, 0, 20,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0194 : BasePool := (.leaf ⟨((-7795, -4880, -3940),
    (-1280,
    -4915, 8620), (-6140, 7220, 3205)), 3, 0, 22,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0195 : BasePool := (.node gPool8p47_pool47Part0193
    gPool8p47_pool47Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0196 : BasePool := (.node gPool8p47_pool47Part0192
    gPool8p47_pool47Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0197 : BasePool := (.leaf ⟨((-873, 9786, -1890), (9870,
    585,
    -1530), (-1386, -1998, -9705)),
    0, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0198 : BasePool := (.leaf ⟨((6951, -6282, 3510), (7182,
    5751, -3930), (450, 5250, 8505)), 0, 1, 13,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0199 : BasePool := (.node gPool8p47_pool47Part0197
    gPool8p47_pool47Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0200 : BasePool := (.leaf ⟨((5655, 7290, -3870), (6786,
    -6777, -2850), (-4698, -1014, -8775)), 0, 1,
    23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0201 : BasePool := (.leaf ⟨((7047, -1890, 6846), (3654,
    -7305, -5778), (6090, 6570, -4455)), 0, 2, 7,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0202 : BasePool := (.node gPool8p47_pool47Part0200
    gPool8p47_pool47Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0203 : BasePool := (.node gPool8p47_pool47Part0199
    gPool8p47_pool47Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0204 : BasePool := (.node gPool8p47_pool47Part0196
    gPool8p47_pool47Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0205 : BasePool := (.leaf ⟨((5625, 6630, 4950), (6978,
    -585,
    -7146), (-4446, 7470,
    -4953)), 0, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0206 : BasePool := (.leaf ⟨((-297, 2610, -9654), (8154,
    5655, 1278), (5790, -7830,
    -2295)), 0, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0207 : BasePool := (.node gPool8p47_pool47Part0205
    gPool8p47_pool47Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0208 : BasePool := (.leaf ⟨((3879, -90, -9222), (6030,
    -7545, 2610), (-6978, -6570,
    -2871)), 0, 3, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0209 : BasePool := (.leaf ⟨((-903, 450, 9954), (-9846,
    -1575, -822), (1530, -9870, 585)),
    0, 3, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0210 : BasePool := (.node gPool8p47_pool47Part0208
    gPool8p47_pool47Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0211 : BasePool := (.node gPool8p47_pool47Part0207
    gPool8p47_pool47Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0212 : BasePool := (.leaf ⟨((-1305, -8730, -4710), (9918,
    -1065, -774), (174,
    -4770, 8793)), 0, 3, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0213 : BasePool := (.leaf ⟨((2871, -6570, -6978), (-2610,
    -7545, 6030), (-9222, 90,
    -3879)), 0, 3, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0214 : BasePool := (.node gPool8p47_pool47Part0212
    gPool8p47_pool47Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0215 : BasePool := (.leaf ⟨((6009, -2862, -7470), (-6138,
    -7641, -2010), (-5130,
    5790, -6345)), 0, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0216 : BasePool := (.leaf ⟨((3417, -3006, 8910), (-1350,
    9225, 3630), (-9306, -2442,
    2745)), 0, 4, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0217 : BasePool := (.node gPool8p47_pool47Part0215
    gPool8p47_pool47Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0218 : BasePool := (.node gPool8p47_pool47Part0214
    gPool8p47_pool47Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0219 : BasePool := (.node gPool8p47_pool47Part0211
    gPool8p47_pool47Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0220 : BasePool := (.node gPool8p47_pool47Part0204
    gPool8p47_pool47Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0221 : BasePool := (.leaf ⟨((1305, -9006, 4158), (6090,
    -2583, -7506), (7830, 3510, 5145)), 0, 6, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0222 : BasePool := (.leaf ⟨((-1305, 9918, -174), (8730,
    1065,
    -4770), (-4710, -774, -8793)), 0, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0223 : BasePool := (.node gPool8p47_pool47Part0221
    gPool8p47_pool47Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0224 : BasePool := (.leaf ⟨((1305, -1470, 9810), (6090,
    7929, 378), (-7830, 5922, 1929)), 0, 6, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0225 : BasePool := (.leaf ⟨((-1305, 2610, 9570), (-5130,
    -8439,
    1602), (8490, -4698, 2439)), 0, 6, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0226 : BasePool := (.node gPool8p47_pool47Part0224
    gPool8p47_pool47Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0227 : BasePool := (.node gPool8p47_pool47Part0223
    gPool8p47_pool47Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0228 : BasePool := (.leaf ⟨((-1235, -980, 9880),
    (4052, -9139, -400), (9064, 3952, 1525)), 1, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0229 : BasePool := (.leaf ⟨((5485, 7780, -3080), (7708,
    -6131, -1760), (-3256, -1408, -9355)), 1, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0230 : BasePool := (.node gPool8p47_pool47Part0228
    gPool8p47_pool47Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0231 : BasePool := (.leaf ⟨((3221, -4672, 8240),
    (-8320, 2765, 4820), (-4528, -8404, -2995)), 1, 1, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0232 : BasePool := (.leaf ⟨((9101, -2332, 3440),
    (3100, 9325, -1880), (-2768, 2776, 9205)), 1, 1, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0233 : BasePool := (.node gPool8p47_pool47Part0231
    gPool8p47_pool47Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0234 : BasePool := (.node gPool8p47_pool47Part0230
    gPool8p47_pool47Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0235 : BasePool := (.node gPool8p47_pool47Part0227
    gPool8p47_pool47Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0236 : BasePool := (.leaf ⟨((595, 9160, -3980), (-4168,
    3851, 8240), (9076, 1168, 4045)), 1, 1, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0237 : BasePool := (.leaf ⟨((1547,
    -9880, -304), (9880, 1555, -260), (304, -260, 9997)), 1, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0238 : BasePool := (.node gPool8p47_pool47Part0236
    gPool8p47_pool47Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0239 : BasePool := (.leaf ⟨((-3595,
    4880, -7960), (-9104, -3725, 1828), (-2072, 7900, 5779)), 1, 2, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0240 : BasePool := (.leaf ⟨((2555, 8780,
    -4060), (4676, 2555, 8468), (8468, -4060, -3451)), 1, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0241 : BasePool := (.node gPool8p47_pool47Part0239
    gPool8p47_pool47Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0242 : BasePool := (.node gPool8p47_pool47Part0238
    gPool8p47_pool47Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0243 : BasePool := (.leaf ⟨((5381, -2380, -8092), (8092,
    4165, 4156), (2380, -8780, 4165)), 1, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0244 : BasePool := (.leaf ⟨((7213, -4820, 4984), (6700,
    2995, -6800), (1784, 8240, 5387)), 1, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0245 : BasePool := (.node gPool8p47_pool47Part0243
    gPool8p47_pool47Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0246 : BasePool := (.leaf ⟨((-3973, 9164, -580), (3164,
    773,
    -9460), (-8620, -3940, -3205)), 1, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0247 : BasePool := (.leaf ⟨((43,
    1576, 9880), (-4024, -9043, 1460), (9160, -3980, 595)), 1, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0248 : BasePool := (.node gPool8p47_pool47Part0246
    gPool8p47_pool47Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0249 : BasePool := (.node gPool8p47_pool47Part0245
    gPool8p47_pool47Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0250 : BasePool := (.node gPool8p47_pool47Part0242
    gPool8p47_pool47Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0251 : BasePool := (.node gPool8p47_pool47Part0235
    gPool8p47_pool47Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0252 : BasePool := (.node gPool8p47_pool47Part0220
    gPool8p47_pool47Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0253 : BasePool := (.node gPool8p47_pool47Part0189
    gPool8p47_pool47Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0254 : BasePool := (.node gPool8p47_pool47Part0126
    gPool8p47_pool47Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0255 : BasePool := (.leaf ⟨((571, -2828, 9580), (-9820,
    -1915, 20), (1828,
    -9404, -2885)), 1, 4, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0256 : BasePool := (.leaf ⟨((6805, -6560, 3280), (6560,
    3443, -6724), (3280, 6724,
    6643)), 1, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0257 : BasePool := (.node gPool8p47_pool47Part0255
    gPool8p47_pool47Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0258 : BasePool := (.leaf ⟨((-7795, 4880, -3940), (-5680,
    -2827, 7736), (2660,
    8264, 4973)), 1, 6, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0259 : BasePool := (.leaf ⟨((-1555, 8840, -4420), (8840,
    -757, -4624), (-4420, -4624,
    -7693)), 1, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0260 : BasePool := (.node gPool8p47_pool47Part0258
    gPool8p47_pool47Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0261 : BasePool := (.node gPool8p47_pool47Part0257
    gPool8p47_pool47Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0262 : BasePool := (.leaf ⟨((-6005, 7624, -2432), (6280,
    2605, -7340),
    (-4960, -5932, -6349)), 1, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0263 : BasePool := (.leaf ⟨((-5365, 8336, 1352), (2320,
    2995, -9260),
    (-8120, -4652, -3539)), 1, 6, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0264 : BasePool := (.node gPool8p47_pool47Part0262
    gPool8p47_pool47Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0265 : BasePool := (.leaf ⟨((-8845, 1856, 4292), (1120,
    -8075,
    5800), (4540, 5608, 6931)), 1, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0266 : BasePool := (.leaf ⟨((-5125, -3508, 7844), (7900,
    1669, 5908),
    (-3380, 9220, 1915)), 1, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0267 : BasePool := (.node gPool8p47_pool47Part0265
    gPool8p47_pool47Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0268 : BasePool := (.node gPool8p47_pool47Part0264
    gPool8p47_pool47Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0269 : BasePool := (.node gPool8p47_pool47Part0261
    gPool8p47_pool47Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0270 : BasePool := (.leaf ⟨((-8845, 1856, 4292),
    (-4480, -5995, -6640), (1340, -7792, 6131)), 1, 6, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0271 : BasePool := (.leaf ⟨((5755, 7780, -2540),
    (-3700, 5243, 7676), (7300, -3476, 5893)), 1, 6, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0272 : BasePool := (.node gPool8p47_pool47Part0270
    gPool8p47_pool47Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0273 : BasePool := (.leaf ⟨((-325, -484,
    -9988), (6380, 7685, -580), (7700, -6388, 59)), 1, 6, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0274 : BasePool := (.leaf ⟨((3725, -4000, 8380),
    (3392, -7819, -5240), (8644, 4792, -1555)), 2, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0275 : BasePool := (.node gPool8p47_pool47Part0273
    gPool8p47_pool47Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0276 : BasePool := (.node gPool8p47_pool47Part0272
    gPool8p47_pool47Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0277 : BasePool := (.leaf ⟨((725, 8120,
    5800), (7064, -4525, 5452), (7048, 3700, -6061)), 2, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0278 : BasePool := (.leaf ⟨((-43, -760, 9976),
    (-6040, 7955, 580), (-7976, -6020, -493)), 2, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0279 : BasePool := (.node gPool8p47_pool47Part0277
    gPool8p47_pool47Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0280 : BasePool := (.leaf ⟨((-4819, 6740, 5608),
    (1708, -5555, 8144), (8600, 4880, 1525)), 2, 2, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0281 : BasePool := (.leaf ⟨((-251, -4220, 9068), (9932,
    965, 724), (-1180, 9020, 4165)), 2, 3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0282 : BasePool := (.node gPool8p47_pool47Part0280
    gPool8p47_pool47Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0283 : BasePool := (.node gPool8p47_pool47Part0279
    gPool8p47_pool47Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0284 : BasePool := (.node gPool8p47_pool47Part0276
    gPool8p47_pool47Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0285 : BasePool := (.node gPool8p47_pool47Part0269
    gPool8p47_pool47Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0286 : BasePool := (.leaf ⟨((-8659, 5012, 40), (-2900,
    -5075, 8120), (4088, 7016, 5845)), 2, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0287 : BasePool := (.leaf ⟨((8005,
    5380, 2660), (5900, -7867, -1844), (1100, 3044, -9467)), 2, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0288 : BasePool := (.node gPool8p47_pool47Part0286
    gPool8p47_pool47Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0289 : BasePool := (.leaf ⟨((5075,
    5012, -7016), (-2900, 8659, 4088), (8120, -40, 5845)), 2, 6, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0290 : BasePool := (.leaf ⟨((-2797, -9596,
    440), (-9604, 2803, 80), (-200, -400, -9995)), 3, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0291 : BasePool := (.node gPool8p47_pool47Part0289
    gPool8p47_pool47Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0292 : BasePool := (.node gPool8p47_pool47Part0288
    gPool8p47_pool47Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0293 : BasePool := (.leaf ⟨((8315,
    -3380, -4420), (1508, 9019, -4060), (5356, 2708, 8005)), 3, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0294 : BasePool := (.leaf ⟨((2933, 9544,
    -640), (1544, -1133, -9820), (-9440, 2780, -1805)), 3, 1, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0295 : BasePool := (.node gPool8p47_pool47Part0293
    gPool8p47_pool47Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0296 : BasePool := (.leaf ⟨((4795,
    -2980, 8260), (2324, -8645, -4468), (8468, 4060, -3451)), 3, 2, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0297 : BasePool := (.leaf ⟨((-2797,
    -200, -9604), (-440, 9995, -80), (9596, 400, -2803)), 3, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0298 : BasePool := (.node gPool8p47_pool47Part0296
    gPool8p47_pool47Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0299 : BasePool := (.node gPool8p47_pool47Part0295
    gPool8p47_pool47Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0300 : BasePool := (.node gPool8p47_pool47Part0292
    gPool8p47_pool47Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0301 : BasePool := (.leaf ⟨((-4885, 2080, 8480), (-3424,
    -9395, 332), (8032, -2740, 5299)), 3, 3, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0302 : BasePool := (.leaf ⟨((1675, -1120, -9800), (3136,
    9485, -548), (9352, -2980, 1939)), 3, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0303 : BasePool := (.node gPool8p47_pool47Part0301
    gPool8p47_pool47Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0304 : BasePool := (.leaf ⟨((-3835, -620, -9220), (-3644,
    9275, 892), (8492, 3700, -3781)), 3, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0305 : BasePool := (.leaf ⟨((-5381, -8260, 1708), (5908,
    -2245, 7756), (-6020, 5180, 6085)), 3, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0306 : BasePool := (.node gPool8p47_pool47Part0304
    gPool8p47_pool47Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0307 : BasePool := (.node gPool8p47_pool47Part0303
    gPool8p47_pool47Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0308 : BasePool := (.leaf ⟨((2605, -8620, 4360), (4756,
    5075, 7192), (-8408, 200, 5419)), 3, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0309 : BasePool := (.leaf ⟨((4805, 1420, 8660), (-8764,
    1285, 4652), (-452, -9820, 1861)), 3, 3, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0310 : BasePool := (.node gPool8p47_pool47Part0308
    gPool8p47_pool47Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0311 : BasePool := (.leaf ⟨((6101, 2632, -7480), (-1240,
    -9005, -4180), (-7832, 3476, -5165)), 3, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0312 : BasePool := (.leaf ⟨((-8627, -4864, 1420), (3136,
    -2923, 9040), (-3980, 8240, 4045)), 3, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0313 : BasePool := (.node gPool8p47_pool47Part0311
    gPool8p47_pool47Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0314 : BasePool := (.node gPool8p47_pool47Part0310
    gPool8p47_pool47Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0315 : BasePool := (.node gPool8p47_pool47Part0307
    gPool8p47_pool47Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0316 : BasePool := (.node gPool8p47_pool47Part0300
    gPool8p47_pool47Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0317 : BasePool := (.node gPool8p47_pool47Part0285
    gPool8p47_pool47Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0318 : BasePool := (.leaf ⟨((-7301, 2468, -6380), (2740,
    9605, 580), (6268,
    -1324, -7685)), 3, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0319 : BasePool := (.leaf ⟨((2555, -1340, -9580), (-4588,
    -8891, 20), (-8516, 4388,
    -2885)), 3, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0320 : BasePool := (.node gPool8p47_pool47Part0318
    gPool8p47_pool47Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0321 : BasePool := (.leaf ⟨((-557, 6776, -7340), (4376,
    -6443, -6280), (-8980,
    -3560, -2605)), 3, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0322 : BasePool := (.leaf ⟨((2827, -1936, 9400), (-2864,
    -9523, -1100), (9160,
    -2380, -3245)), 3, 4, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0323 : BasePool := (.node gPool8p47_pool47Part0321
    gPool8p47_pool47Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0324 : BasePool := (.node gPool8p47_pool47Part0320
    gPool8p47_pool47Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0325 : BasePool := (.leaf ⟨((4915, 4880, -7220), (6128,
    -7829,
    -1120), (-6196, -3872, -6835)), 3, 4, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0326 : BasePool := (.leaf ⟨((4595, -7580, 4640), (2660,
    6157,
    7424), (-8480, -2176, 4843)), 3, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0327 : BasePool := (.node gPool8p47_pool47Part0325
    gPool8p47_pool47Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0328 : BasePool := (.leaf ⟨((-1595, -9820, 1060), (7540,
    -517,
    6556), (-6380, 1844, 7483)), 3, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0329 : BasePool := (.leaf ⟨((-1675, 4984, -8512), (8120,
    -4205,
    -4060), (-5600, -7588, -3341)), 3, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0330 : BasePool := (.node gPool8p47_pool47Part0328
    gPool8p47_pool47Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0331 : BasePool := (.node gPool8p47_pool47Part0327
    gPool8p47_pool47Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0332 : BasePool := (.node gPool8p47_pool47Part0324
    gPool8p47_pool47Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0333 : BasePool := (.leaf ⟨((-1305, -2610,
    -9570), (-7830, -5655, 2610), (-6090, 7830, -1305)), 0, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0334 : BasePool := (.leaf ⟨((-8555, 5104,
    928), (-2320, -5365, 8120), (4640, 6728, 5771)), 1, 6, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0335 : BasePool := (.node gPool8p47_pool47Part0333
    gPool8p47_pool47Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0336 : BasePool := (.leaf ⟨((-2185, 6670,
    7130), (9430, 3335, -230), (-2530, 6670, -7015)), 3, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0337 : BasePool := (.leaf ⟨((-9545, -1610, 2530),
    (-2806, 1817, -9430), (1058, -9706, -2185)), 1, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0338 : BasePool := (.node gPool8p47_pool47Part0336
    gPool8p47_pool47Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0339 : BasePool := (.node gPool8p47_pool47Part0335
    gPool8p47_pool47Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0340 : BasePool := (.leaf ⟨((-1555,
    4040, 9020), (5240, -7405, 4220), (8380, 5380, -965)), 1, 0, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0341 : BasePool := (.leaf ⟨((-8315, 4420,
    -3380), (4420, 1555, -8840), (-3380, -8840, -3245)), 1, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0342 : BasePool := (.node gPool8p47_pool47Part0340
    gPool8p47_pool47Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0343 : BasePool := (.leaf ⟨((1555,
    5240, 8380), (4040, 7405, -5380), (-9020, 4220, -965)), 3, 0, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0344 : BasePool := (.leaf ⟨((2439, -4698,
    -8490), (1602, -8439, 5130), (-9570, -2610, -1305)), 0, 1, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0345 : BasePool := (.node gPool8p47_pool47Part0343
    gPool8p47_pool47Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0346 : BasePool := (.node gPool8p47_pool47Part0342
    gPool8p47_pool47Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0347 : BasePool := (.node gPool8p47_pool47Part0339
    gPool8p47_pool47Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0348 : BasePool := (.node gPool8p47_pool47Part0332
    gPool8p47_pool47Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0349 : BasePool := (.leaf ⟨((-7575, -4050, 5130), (-6534,
    4887, -5790), (-162, -7734, -6345)), 0, 4, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0350 : BasePool := (.leaf ⟨((2295, -3930, -8910), (2790,
    -8505, 4470), (-9330, -3510, -855)), 0, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0351 : BasePool := (.node gPool8p47_pool47Part0349
    gPool8p47_pool47Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0352 : BasePool := (.leaf ⟨((5995, -8000, 400), (8000,
    6005,
    200), (-400, 200, 9995)), 1, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0353 : BasePool := (.leaf ⟨((7795, -6080, 1540), (5680,
    7885, 2380), (-2660, -980, 9595)), 1, 0, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0354 : BasePool := (.node gPool8p47_pool47Part0352
    gPool8p47_pool47Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0355 : BasePool := (.node gPool8p47_pool47Part0351
    gPool8p47_pool47Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0356 : BasePool := (.leaf ⟨((-7911, -4698, -3930), (1998,
    4089, -8910), (5790, -7830, -2295)), 0, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0357 : BasePool := (.leaf ⟨((-855, 1770, 9810), (-5982,
    7785, -1926), (-7974, -6030, 393)), 0, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0358 : BasePool := (.node gPool8p47_pool47Part0356
    gPool8p47_pool47Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0359 : BasePool := (.leaf ⟨((6009, 990, -7938), (-7830,
    -1305, -6090), (-1638, 9870, -9)), 0, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0360 : BasePool := (.leaf ⟨((7065, -4662, -5334), (6930,
    2985, 6570), (-1470, -8334, 5337)), 0, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0361 : BasePool := (.node gPool8p47_pool47Part0359
    gPool8p47_pool47Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0362 : BasePool := (.node gPool8p47_pool47Part0358
    gPool8p47_pool47Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0363 : BasePool := (.node gPool8p47_pool47Part0355
    gPool8p47_pool47Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0364 : BasePool := (.leaf ⟨((-1525, -400, -9880), (9808,
    -1331, -1460), (-1256, -9908, 595)), 1, 1,
    4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0365 : BasePool := (.leaf ⟨((6085, -6020, -5180), (1708,
    -5381, 8260), (-7756, -5908, -2245)), 1, 1, 13,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0366 : BasePool := (.node gPool8p47_pool47Part0364
    gPool8p47_pool47Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0367 : BasePool := (.leaf ⟨((-4091, 6412, -6500), (-3100,
    -7675, -5620), (-8588, -284, 5125)), 1, 1,
    20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0368 : BasePool := (.leaf ⟨((8045, -5320, 2660), (1064,
    -3115, -9448), (5852, 7880, -1939)), 1, 2, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0369 : BasePool := (.node gPool8p47_pool47Part0367
    gPool8p47_pool47Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0370 : BasePool := (.node gPool8p47_pool47Part0366
    gPool8p47_pool47Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0371 : BasePool := (.leaf ⟨((8315, 2780, 4820), (-2092,
    -6469, 7340), (5156, -7108, -4795)),
    1, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0372 : BasePool := (.leaf ⟨((1235, -9880, 980), (-1352,
    811,
    9880), (-9836, -1352, -1235)), 1, 4,
    18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0373 : BasePool := (.node gPool8p47_pool47Part0371
    gPool8p47_pool47Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0374 : BasePool := (.leaf ⟨((-8173, -2236, -5320), (-764,
    -8723, 4840), (-5720, 4360, 6955)), 1,
    4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0375 : BasePool := (.leaf ⟨((8939, -352, -4480), (-1120,
    9485, -2980), (4352, 3164, 8435)), 1, 4, 22,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0376 : BasePool := (.node gPool8p47_pool47Part0374
    gPool8p47_pool47Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0377 : BasePool := (.node gPool8p47_pool47Part0373
    gPool8p47_pool47Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0378 : BasePool := (.node gPool8p47_pool47Part0370
    gPool8p47_pool47Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0379 : BasePool := (.node gPool8p47_pool47Part0363
    gPool8p47_pool47Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0380 : BasePool := (.node gPool8p47_pool47Part0348
    gPool8p47_pool47Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0381 : BasePool := (.node gPool8p47_pool47Part0317
    gPool8p47_pool47Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0382 : BasePool := (.leaf ⟨((7675, -2636, -5852), (3620,
    -5755, 7340), (-5300, -7748, -3461)), 1, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0383 : BasePool := (.leaf ⟨((-7885, -1504, 5972), (6080,
    -3445, 7160), (980, 9272, 3629)), 1, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0384 : BasePool := (.node gPool8p47_pool47Part0382
    gPool8p47_pool47Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0385 : BasePool := (.leaf ⟨((-755, 8800, -4700), (1760,
    4757, 8624), (9820, -176, -1907)), 1, 6, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0386 : BasePool := (.leaf ⟨((-5653, 496, 8240), (7504,
    -3853,
    5380), (3440, 9220, 1805)), 3, 1, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0387 : BasePool := (.node gPool8p47_pool47Part0385
    gPool8p47_pool47Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0388 : BasePool := (.node gPool8p47_pool47Part0384
    gPool8p47_pool47Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0389 : BasePool := (.leaf ⟨((7405, 5380, 4040), (-4220,
    -965, 9020), (5240, -8380, 1555)), 2, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0390 : BasePool := (.leaf ⟨((-5165, -6380, -5720),
    (-6380,
    -1595, 7540), (-5720, 7540, -3245)), 1, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0391 : BasePool := (.node gPool8p47_pool47Part0389
    gPool8p47_pool47Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0392 : BasePool := (.leaf ⟨((3417, 9306, 1350), (8910,
    -2745, -3630), (-3006, 2442, -9225)), 0, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0393 : BasePool := (.leaf ⟨((7641, 2862, 5790), (6138,
    -6009,
    -5130), (2010, 7470, -6345)), 0, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0394 : BasePool := (.node gPool8p47_pool47Part0392
    gPool8p47_pool47Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0395 : BasePool := (.node gPool8p47_pool47Part0391
    gPool8p47_pool47Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0396 : BasePool := (.node gPool8p47_pool47Part0388
    gPool8p47_pool47Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0397 : BasePool := (.leaf ⟨((6951, 6282,
    3510), (-7182, 5751, 3930), (450, -5250, 8505)), 0, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0398 : BasePool := (.leaf ⟨((2605, -8660, -4280),
    (1492, -4019, 9040), (-9544, -2992, 245)), 1, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0399 : BasePool := (.node gPool8p47_pool47Part0397
    gPool8p47_pool47Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0400 : BasePool := (.leaf ⟨((-325, -9724, 2332),
    (6380, 1595, 7540), (-7700, 1732, 6149)), 2, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0401 : BasePool := (.leaf ⟨((-4717, -5156, 7160), (7844,
    1267, 6080), (-4040, 8480, 3445)), 3, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0402 : BasePool := (.node gPool8p47_pool47Part0400
    gPool8p47_pool47Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0403 : BasePool := (.node gPool8p47_pool47Part0399
    gPool8p47_pool47Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0404 : BasePool := (.leaf ⟨((1427, 6940, 7064),
    (-5020, -5645, 6560), (8536, -4480, 2677)), 3, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0405 : BasePool := (.leaf ⟨((-9019, -4060, -1508),
    (-4292, 8845, 1856), (580, 2320, -9715)), 2, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0406 : BasePool := (.node gPool8p47_pool47Part0404
    gPool8p47_pool47Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0407 : BasePool := (.leaf ⟨((-8441, -4462,
    -2990), (-4738, 8809, 230), (2530, 1610, -9545)), 3, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0408 : BasePool := (.leaf ⟨((9495, -3150, -150),
    (2850, 8775, -3870), (1350, 3630, 9225)), 0, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0409 : BasePool := (.node gPool8p47_pool47Part0407
    gPool8p47_pool47Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0410 : BasePool := (.node gPool8p47_pool47Part0406
    gPool8p47_pool47Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0411 : BasePool := (.node gPool8p47_pool47Part0403
    gPool8p47_pool47Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0412 : BasePool := (.node gPool8p47_pool47Part0396
    gPool8p47_pool47Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0413 : BasePool := (.leaf ⟨((4281, 2358, -8730), (8658,
    1719, 4710), (2610, -9570, -1305)), 0, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0414 : BasePool := (.leaf ⟨((-755, 4700, 8800), (7300,
    -5755, 3700), (6800, 6700, -2995)), 3, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0415 : BasePool := (.node gPool8p47_pool47Part0413
    gPool8p47_pool47Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0416 : BasePool := (.leaf ⟨((-4455, -930, 8910), (7818,
    4455, 4374), (-4374, 8910, -1257)), 0, 2, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0417 : BasePool := (.leaf ⟨((9513, 3090, -234), (3066,
    -9495, -738), (-450, 630, -9975)), 0, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0418 : BasePool := (.node gPool8p47_pool47Part0416
    gPool8p47_pool47Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0419 : BasePool := (.node gPool8p47_pool47Part0415
    gPool8p47_pool47Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0420 : BasePool := (.leaf ⟨((-2995, -6700, 6800), (-9260,
    307, -3776), (2320, -7424, -6293)), 1, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0421 : BasePool := (.leaf ⟨((-725, -9800, 1880), (9512,
    -109, 3100), (-3016, 2012, 9325)), 2, 1, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0422 : BasePool := (.node gPool8p47_pool47Part0420
    gPool8p47_pool47Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0423 : BasePool := (.leaf ⟨((7571, 5720, 3172), (-728,
    -4085, 9104), (6500, -7120, -2675)), 2, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0424 : BasePool := (.leaf ⟨((-197, 6940, -7204), (7340,
    -4795, -4820), (-6796, -5380, -4997)), 2, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0425 : BasePool := (.node gPool8p47_pool47Part0423
    gPool8p47_pool47Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0426 : BasePool := (.node gPool8p47_pool47Part0422
    gPool8p47_pool47Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0427 : BasePool := (.node gPool8p47_pool47Part0419
    gPool8p47_pool47Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0428 : BasePool := (.leaf ⟨((-9485, 548, 3136), (-2980,
    1939, -9352), (-1120, -9800, -1675)), 3, 6,
    24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0429 : BasePool := (.leaf ⟨((8845, -4060, 2320), (4292,
    9019, -580), (-1856, 1508, 9715)), 3, 4, 18,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0430 : BasePool := (.node gPool8p47_pool47Part0428
    gPool8p47_pool47Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0431 : BasePool := (.leaf ⟨((-5145, -3510, -7830),
    (-7830,
    5655, 2610), (3510, 7470, -5655)), 0, 0,
    4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0432 : BasePool := (.leaf ⟨((8809, 4738, 230), (4462,
    -8441,
    2990), (1610, -2530, -9545)), 2, 4, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0433 : BasePool := (.node gPool8p47_pool47Part0431
    gPool8p47_pool47Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0434 : BasePool := (.node gPool8p47_pool47Part0430
    gPool8p47_pool47Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0435 : BasePool := (.leaf ⟨((7015, -5842, -4094), (-6670,
    -3335, -6670), (2530, 7406, -6233)), 3,
    6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0436 : BasePool := (.leaf ⟨((3115, -6920, -6520), (5320,
    6955, -4840), (7880, -1960, 5845)), 2, 0, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0437 : BasePool := (.node gPool8p47_pool47Part0435
    gPool8p47_pool47Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0438 : BasePool := (.leaf ⟨((4045, 6560, -6380), (-8240,
    5645, 580), (3980, 5020, 7685)), 3, 0, 20,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0439 : BasePool := (.leaf ⟨((-3255, 4410, 8370), (-9270,
    -3255, -1890), (1890, -8370, 5145)), 0, 0, 12,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0440 : BasePool := (.node gPool8p47_pool47Part0438
    gPool8p47_pool47Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0441 : BasePool := (.node gPool8p47_pool47Part0437
    gPool8p47_pool47Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0442 : BasePool := (.node gPool8p47_pool47Part0434
    gPool8p47_pool47Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0443 : BasePool := (.node gPool8p47_pool47Part0427
    gPool8p47_pool47Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0444 : BasePool := (.node gPool8p47_pool47Part0412
    gPool8p47_pool47Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0445 : BasePool := (.leaf ⟨((-585, 7470, 6630), (-9870,
    585,
    -1530),
    (-1530, -6630, 7335)), 0, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0446 : BasePool := (.leaf ⟨((-2295, -4770, -8490), (5790,
    6345, -5130),
    (7830, -6090, 1305)), 0, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0447 : BasePool := (.node gPool8p47_pool47Part0445
    gPool8p47_pool47Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0448 : BasePool := (.leaf ⟨((1305, -990, -9870), (9570,
    2745, 990),
    (2610, -9570, 1305)), 0, 0, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0449 : BasePool := (.leaf ⟨((685, -5720, -8180), (9880,
    1555, -260), (1420,
    -8060, 5755)), 1, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0450 : BasePool := (.node gPool8p47_pool47Part0448
    gPool8p47_pool47Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0451 : BasePool := (.node gPool8p47_pool47Part0447
    gPool8p47_pool47Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0452 : BasePool := (.leaf ⟨((5365, -3920, -7480), (-2320,
    -9205,
    3160), (-8120, 40, -5845)), 2, 0, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0453 : BasePool := (.leaf ⟨((4599, -2418, -8550), (-2982,
    8649,
    -4050), (8370, 4410, 3255)), 0, 1, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0454 : BasePool := (.node gPool8p47_pool47Part0452
    gPool8p47_pool47Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0455 : BasePool := (.leaf ⟨((5463, -1890, -8166), (6534,
    -5145, 5562), (-5250, -8370, -1575)), 0, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0456 : BasePool := (.leaf ⟨((2985, 6570, -6930), (2142,
    6615, 7194), (9306, -3630, 567)), 0, 3, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0457 : BasePool := (.node gPool8p47_pool47Part0455
    gPool8p47_pool47Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0458 : BasePool := (.node gPool8p47_pool47Part0454
    gPool8p47_pool47Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0459 : BasePool := (.node gPool8p47_pool47Part0451
    gPool8p47_pool47Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0460 : BasePool := (.leaf ⟨((3255,
    -7290, 6030), (-8946, -297, 4470), (-3078, -6846, -6615)), 0, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0461 : BasePool := (.leaf ⟨((855, -5358,
    -8406), (4470, -7335, 5130), (-8910, -4194, 1767)), 0, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0462 : BasePool := (.node gPool8p47_pool47Part0460
    gPool8p47_pool47Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0463 : BasePool := (.leaf ⟨((8275,
    -5300, -1880), (3212, 1709, 9320), (-4616, -8312, 3115)), 1, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0464 : BasePool := (.leaf ⟨((9197, 3704,
    1340), (-3896, 8053, 4480), (580, -4640, 8845)), 1, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0465 : BasePool := (.node gPool8p47_pool47Part0463
    gPool8p47_pool47Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0466 : BasePool := (.node gPool8p47_pool47Part0462
    gPool8p47_pool47Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0467 : BasePool := (.leaf ⟨((-9995, 400, -200), (-400,
    -9997, -4), (-200, 4, 10003)), 1, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0468 : BasePool := (.leaf ⟨((-2605,
    -4360, -8620), (6920, 5387, -4816), (6740, -7216, 1613)), 1, 6, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0469 : BasePool := (.node gPool8p47_pool47Part0467
    gPool8p47_pool47Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0470 : BasePool := (.leaf ⟨((8627, 2036, -4640), (-1036,
    9677, 2320), (4960, -1520, 8555)), 2, 1, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0471 : BasePool := (.leaf ⟨((-2285, 5380, 8120), (9596,
    2675, 928), (-1672, 8000, -5771)), 2, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0472 : BasePool := (.node gPool8p47_pool47Part0470
    gPool8p47_pool47Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0473 : BasePool := (.node gPool8p47_pool47Part0469
    gPool8p47_pool47Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0474 : BasePool := (.node gPool8p47_pool47Part0466
    gPool8p47_pool47Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0475 : BasePool := (.node gPool8p47_pool47Part0459
    gPool8p47_pool47Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0476 : BasePool := (.leaf ⟨((-7675, -6076, 2068), (5620,
    -4805, 6740), (-3100, 6332, 7099)),
    2, 6, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0477 : BasePool := (.leaf ⟨((-4435, 2584, 8588), (5320,
    -6955, 4840), (7220, 6712, 1709)), 3, 6,
    5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0478 : BasePool := (.node gPool8p47_pool47Part0476
    gPool8p47_pool47Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0479 : BasePool := (.leaf ⟨((-1285, -2012, 9716), (-1420,
    -9659, -2188), (9820, -1660, 955)), 3,
    6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0480 : BasePool := (.leaf ⟨((-7015, -230, 7130), (6670,
    3335, 6670), (-2530, 9430, -2185)), 3, 0, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0481 : BasePool := (.node gPool8p47_pool47Part0479
    gPool8p47_pool47Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0482 : BasePool := (.node gPool8p47_pool47Part0478
    gPool8p47_pool47Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0483 : BasePool := (.leaf ⟨((-713, -3266, 9430), (9890,
    -1495, 230), (1334, 9338, 3335)), 1,
    4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0484 : BasePool := (.leaf ⟨((-5515, -6080, 5720), (-8320,
    3445, -4360), (680, -7160, -6955)), 3, 0,
    24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0485 : BasePool := (.node gPool8p47_pool47Part0483
    gPool8p47_pool47Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0486 : BasePool := (.leaf ⟨((755, 9820, 1760), (4220,
    1285,
    -8980), (-9040, 1420, -4045)), 3, 0,
    6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0487 : BasePool := (.leaf ⟨((-5755, 8180, 260), (1420,
    685,
    9880), (8060, 5720, -1555)), 1, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0488 : BasePool := (.node gPool8p47_pool47Part0486
    gPool8p47_pool47Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0489 : BasePool := (.node gPool8p47_pool47Part0485
    gPool8p47_pool47Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0490 : BasePool := (.node gPool8p47_pool47Part0482
    gPool8p47_pool47Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0491 : BasePool := (.leaf ⟨((-1915, 3380, -9220), (-20,
    -9395, -3440), (-9820, -640, 1805)),
    1, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0492 : BasePool := (.leaf ⟨((2605, 4360, 8620), (1240,
    -9005, 4180), (9580, -20, -2885)), 1, 0,
    20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0493 : BasePool := (.node gPool8p47_pool47Part0491
    gPool8p47_pool47Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0494 : BasePool := (.leaf ⟨((5365, 7480, 3920), (8120,
    -5845, 40), (2320, 3160, -9205)), 2, 0,
    7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0495 : BasePool := (.leaf ⟨((-6395, 7220, -2660), (7220,
    4435, -5320), (-2660, -5320, -8045)), 3, 0, 19,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0496 : BasePool := (.node gPool8p47_pool47Part0494
    gPool8p47_pool47Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0497 : BasePool := (.node gPool8p47_pool47Part0493
    gPool8p47_pool47Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0498 : BasePool := (.leaf ⟨((-729, 90, 9978), (-2430,
    -9705,
    -90), (9678, -2430, 729)), 0,
    2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0499 : BasePool := (.leaf ⟨((-1805, -3440, 9220), (-640,
    9395, 3380), (-9820, 20, -1915)), 1, 0, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0500 : BasePool := (.node gPool8p47_pool47Part0498
    gPool8p47_pool47Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0501 : BasePool := (.leaf ⟨((4805, 8660, -1420), (-6740,
    2605, -6920), (-5620, 4280, 7085)), 1, 0,
    21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0502 : BasePool := (.leaf ⟨((6777, 6786, 2850), (7290,
    -5655, -3870), (-1014, 4698, -8775)), 0, 1, 17,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0503 : BasePool := (.node gPool8p47_pool47Part0501
    gPool8p47_pool47Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0504 : BasePool := (.node gPool8p47_pool47Part0500
    gPool8p47_pool47Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0505 : BasePool := (.node gPool8p47_pool47Part0497
    gPool8p47_pool47Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0506 : BasePool := (.node gPool8p47_pool47Part0490
    gPool8p47_pool47Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0507 : BasePool := (.node gPool8p47_pool47Part0475
    gPool8p47_pool47Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0508 : BasePool := (.node gPool8p47_pool47Part0444
    gPool8p47_pool47Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0509 : BasePool := (.node gPool8p47_pool47Part0381
    gPool8p47_pool47Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p47_pool47Part0510 : BasePool := (.node gPool8p47_pool47Part0254
    gPool8p47_pool47Part0509)

/-- Generated certificate root. -/
noncomputable def pool47 : BasePool := gPool8p47_pool47Part0510

theorem pool47_ok : poolValid 23 29 dirs23 dirs29 pool47 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
