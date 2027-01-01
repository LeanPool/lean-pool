/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p92 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool92` for the quad geo pool8p92 case. -/
noncomputable abbrev gPool8p92_pool92_part_0000 : BasePool := (.leaf ⟨((5515, 6080, -5720), (-4448,
    -3661, -8180), (-7064, 7052, 685)), 3, 4, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0001 : BasePool := (.leaf ⟨((-8635, 1708, -4756), (-580,
    9019,
    4292), (5020, 3980, -7685)), 3, 5, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0002 : BasePool := (.node gPool8p92_pool92_part_0000
    gPool8p92_pool92_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0003 : BasePool := (.leaf ⟨((-8845, 580, 4640), (1340,
    -9197,
    3704), (4480, 3896, 8053)), 3, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0004 : BasePool := (.leaf ⟨((-4595, 8480, -2660), (4640,
    4843, 7424),
    (7580, 2176, -6157)), 3, 5, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0005 : BasePool := (.node gPool8p92_pool92_part_0003
    gPool8p92_pool92_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0006 : BasePool := (.node gPool8p92_pool92_part_0002
    gPool8p92_pool92_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0007 : BasePool := (.leaf ⟨((5555, -1268, -8224), (140,
    9901,
    -1432), (8320, 680, 5515)), 3, 5, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0008 : BasePool := (.leaf ⟨((-1165, 7588, 6416), (-9820,
    109, -1912),
    (-1520, -6520, 7435)), 3, 6, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0009 : BasePool := (.node gPool8p92_pool92_part_0007
    gPool8p92_pool92_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0010 : BasePool := (.leaf ⟨((7405, 5240, 4220), (6728,
    -5771,
    -4640), (4, 6272, -7795)), 4, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0011 : BasePool := (.leaf ⟨((-7379, -472, 6740), (6520,
    -3115, 6920),
    (1772, 9496, 2605)), 4, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0012 : BasePool := (.node gPool8p92_pool92_part_0010
    gPool8p92_pool92_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0013 : BasePool := (.node gPool8p92_pool92_part_0009
    gPool8p92_pool92_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0014 : BasePool := (.node gPool8p92_pool92_part_0006
    gPool8p92_pool92_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0015 : BasePool := (.leaf ⟨((-8851, 2332, -4040),
    (2660, -4595, -8480), (-3832, -8576, 3445)), 4, 1, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0016 : BasePool := (.leaf ⟨((-5771, 8000, -1672),
    (-928, -2675, -9596), (-8120, -5380, 2285)), 4, 3, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0017 : BasePool := (.node gPool8p92_pool92_part_0015
    gPool8p92_pool92_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0018 : BasePool := (.leaf ⟨((2005, -7720,
    -6040), (2936, 6355, -7148), (9352, -340, 3539)), 4, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0019 : BasePool := (.leaf ⟨((8821, 4640, 872),
    (-4672, 8845, 196), (-680, -580, 9965)), 4, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0020 : BasePool := (.node gPool8p92_pool92_part_0018
    gPool8p92_pool92_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0021 : BasePool := (.node gPool8p92_pool92_part_0017
    gPool8p92_pool92_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0022 : BasePool := (.leaf ⟨((4915, 1280,
    -8620), (-8704, 235, -4928), (-428, 9920, 1229)), 4, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0023 : BasePool := (.leaf ⟨((-9485, -2320, 2180),
    (-3056, 8555, -4192), (-892, -4640, -8819)), 4, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0024 : BasePool := (.node gPool8p92_pool92_part_0022
    gPool8p92_pool92_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0025 : BasePool := (.leaf ⟨((-7379, -6040,
    -3028), (872, 3595, -9296), (6700, -7120, -2125)), 4, 3, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0026 : BasePool := (.leaf ⟨((6157, -7876,
    -400), (4924, 3443, 8000), (-6160, -5120, 5995)), 4, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0027 : BasePool := (.node gPool8p92_pool92_part_0025
    gPool8p92_pool92_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0028 : BasePool := (.node gPool8p92_pool92_part_0024
    gPool8p92_pool92_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0029 : BasePool := (.node gPool8p92_pool92_part_0021
    gPool8p92_pool92_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0030 : BasePool := (.node gPool8p92_pool92_part_0014
    gPool8p92_pool92_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0031 : BasePool := (.leaf ⟨((-3539, 4652, 8120), (-9260,
    -2995, -2320), (1352, -8336, 5365)), 4, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0032 : BasePool := (.leaf ⟨((2827, -1936, -9400), (-2864,
    -9523, 1100), (-9160, 2380, -3245)), 4, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0033 : BasePool := (.node gPool8p92_pool92_part_0031
    gPool8p92_pool92_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0034 : BasePool := (.leaf ⟨((-7685, 6380, -580), (1628,
    2821, 9460), (6196, 7172, -3205)), 4, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0035 : BasePool := (.leaf ⟨((8723, 2236, 4360), (-764,
    -8173, 5720), (4840, -5320, -6955)), 4, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0036 : BasePool := (.node gPool8p92_pool92_part_0034
    gPool8p92_pool92_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0037 : BasePool := (.node gPool8p92_pool92_part_0033
    gPool8p92_pool92_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0038 : BasePool := (.leaf ⟨((2555, 4060, -8780), (8468,
    3451, 4060), (4676, -8468, -2555)), 4, 4,
    20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0039 : BasePool := (.leaf ⟨((365, -3620, -9320), (9692,
    2419, -560), (2456, -9008, 3595)), 4, 4, 24,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0040 : BasePool := (.node gPool8p92_pool92_part_0038
    gPool8p92_pool92_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0041 : BasePool := (.leaf ⟨((-7685, -3364, -5452),
    (-3980,
    -4165, 8180), (-5020, 8452, 1861)), 4, 5,
    5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0042 : BasePool := (.leaf ⟨((-6955, 4360, -5720), (-4840,
    -8723, -764), (-5320, 2236, 8173)), 4, 5, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0043 : BasePool := (.node gPool8p92_pool92_part_0041
    gPool8p92_pool92_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0044 : BasePool := (.node gPool8p92_pool92_part_0040
    gPool8p92_pool92_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0045 : BasePool := (.node gPool8p92_pool92_part_0037
    gPool8p92_pool92_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0046 : BasePool := (.leaf ⟨((-5845, 3160, 7480), (6520,
    -3667, 6644), (4840, 8756,
    83)), 4, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0047 : BasePool := (.leaf ⟨((7405, -6724, -232), (5380,
    6125, -5800), (4040, 4168, 8149)),
    4, 5, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0048 : BasePool := (.node gPool8p92_pool92_part_0046
    gPool8p92_pool92_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0049 : BasePool := (.leaf ⟨((3605, -5840, -7280), (7280,
    6643, -1724), (5840, -4676,
    6643)), 4, 6, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0050 : BasePool := (.leaf ⟨((9715, 956, 2192), (-580,
    -7955,
    6040), (2320, -5992, -7669)),
    4, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0051 : BasePool := (.node gPool8p92_pool92_part_0049
    gPool8p92_pool92_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0052 : BasePool := (.node gPool8p92_pool92_part_0048
    gPool8p92_pool92_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0053 : BasePool := (.leaf ⟨((-3445, 2080, 9160), (-8320,
    3853, -4004), (-4360,
    -8996, 403)), 4, 6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0054 : BasePool := (.leaf ⟨((1495, 9890, 230), (-3266,
    713,
    -9430), (-9338, 1334,
    3335)), 4, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0055 : BasePool := (.node gPool8p92_pool92_part_0053
    gPool8p92_pool92_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0056 : BasePool := (.leaf ⟨((-8725, 4880, 400), (-400,
    -1525, 9880), (4880, 8600,
    1525)), 2, 0, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0057 : BasePool := (.leaf ⟨((-4619, -2192, 8600), (5200,
    -8525, 620), (7192, 4756, 5075)),
    2, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0058 : BasePool := (.node gPool8p92_pool92_part_0056
    gPool8p92_pool92_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0059 : BasePool := (.node gPool8p92_pool92_part_0055
    gPool8p92_pool92_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0060 : BasePool := (.node gPool8p92_pool92_part_0052
    gPool8p92_pool92_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0061 : BasePool := (.node gPool8p92_pool92_part_0045
    gPool8p92_pool92_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0062 : BasePool := (.node gPool8p92_pool92_part_0030
    gPool8p92_pool92_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0063 : BasePool := (.leaf ⟨((5075, -5800, -6380), (1928,
    7979, -5720), (8404, 1672, 5165)), 2, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0064 : BasePool := (.leaf ⟨((365, 9764, 2152), (-9820,
    755,
    -1760), (-1880, -2048, 9611)), 2, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0065 : BasePool := (.node gPool8p92_pool92_part_0063
    gPool8p92_pool92_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0066 : BasePool := (.leaf ⟨((-493, 9976, -580), (-5624,
    -757, -8240), (-8260, -80, 5645)), 3, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0067 : BasePool := (.leaf ⟨((5261, -6752, 5180), (2080,
    -4885,
    -8480), (8252, 5536, -1165)), 3, 1, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0068 : BasePool := (.node gPool8p92_pool92_part_0066
    gPool8p92_pool92_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0069 : BasePool := (.node gPool8p92_pool92_part_0065
    gPool8p92_pool92_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0070 : BasePool := (.leaf ⟨((-205, 1120, -9940),
    (-9856, 1675, 392), (1708, 9800, 1069)), 3, 2, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0071 : BasePool := (.leaf ⟨((-8845, -4388, 1616), (-4060,
    5491, -7312), (2320, -7120, -6635)), 3, 5, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0072 : BasePool := (.node gPool8p92_pool92_part_0070
    gPool8p92_pool92_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0073 : BasePool := (.leaf ⟨((-1363, -1484, -9800),
    (5684, 7987, -2000), (8120, -5840, -245)), 4, 1, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0074 : BasePool := (.leaf ⟨((-3115, -9320, -1880),
    (-8312, 1709, 5300), (-4616, 3212, -8275)), 4, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0075 : BasePool := (.node gPool8p92_pool92_part_0073
    gPool8p92_pool92_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0076 : BasePool := (.node gPool8p92_pool92_part_0072
    gPool8p92_pool92_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0077 : BasePool := (.node gPool8p92_pool92_part_0069
    gPool8p92_pool92_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0078 : BasePool := (.leaf ⟨((3733, 6944, -6160), (-6944,
    -2317, -6820), (-6160, 6820, 3955)), 4, 1, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0079 : BasePool := (.leaf ⟨((-7301, 2468, 6380), (2740,
    9605, -580), (-6268, 1324, -7685)), 4, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0080 : BasePool := (.node gPool8p92_pool92_part_0078
    gPool8p92_pool92_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0081 : BasePool := (.leaf ⟨((1165, 4676, 8768), (-580,
    8845,
    -4640), (-9920, 32, 1301)), 4, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0082 : BasePool := (.leaf ⟨((-5365,
    8120, 2320), (8392, 4819, 2540), (944, 3308, -9395)), 2, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0083 : BasePool := (.node gPool8p92_pool92_part_0081
    gPool8p92_pool92_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0084 : BasePool := (.node gPool8p92_pool92_part_0080
    gPool8p92_pool92_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0085 : BasePool := (.leaf ⟨((4045, 4288, 8084), (-1760,
    -8309, 5288), (8980, -3560, -2605)), 2, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0086 : BasePool := (.leaf ⟨((-8005, -5380, -2660), (4420,
    -2285, -8680), (4060, -8120, 4205)), 2, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0087 : BasePool := (.node gPool8p92_pool92_part_0085
    gPool8p92_pool92_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0088 : BasePool := (.leaf ⟨((-2583, 6090, -7506), (-9006,
    1305, 4158), (3510, 7830, 5145)), 0, 3, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0089 : BasePool := (.leaf ⟨((4165, -8780, -2380), (-8932,
    -3451, -2900), (1724, 3332, -9275)), 2, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0090 : BasePool := (.node gPool8p92_pool92_part_0088
    gPool8p92_pool92_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0091 : BasePool := (.node gPool8p92_pool92_part_0087
    gPool8p92_pool92_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0092 : BasePool := (.node gPool8p92_pool92_part_0084
    gPool8p92_pool92_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0093 : BasePool := (.node gPool8p92_pool92_part_0077
    gPool8p92_pool92_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0094 : BasePool := (.leaf ⟨((2699, 200, -9632), (5368,
    8275,
    1676), (8000, -5620, 2125)), 2,
    3, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0095 : BasePool := (.leaf ⟨((205, 1708, -9856), (-9940,
    -1069, -392), (-1120, 9800, 1675)), 2, 5, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0096 : BasePool := (.node gPool8p92_pool92_part_0094
    gPool8p92_pool92_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0097 : BasePool := (.leaf ⟨((-7405, 2372, -6296), (-1660,
    8429, 5128), (6520, 4840, -5845)), 2, 6,
    2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0098 : BasePool := (.leaf ⟨((6355, -2936, 7148), (7720,
    2005, -6040), (340, 9352, 3539)), 2, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0099 : BasePool := (.node gPool8p92_pool92_part_0097
    gPool8p92_pool92_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0100 : BasePool := (.node gPool8p92_pool92_part_0096
    gPool8p92_pool92_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0101 : BasePool := (.leaf ⟨((4915, 8704, 428), (-1280,
    235,
    9920), (8620, -4928, 1229)), 2, 6, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0102 : BasePool := (.leaf ⟨((9395, -640, -3380), (2080,
    -6773, 7064), (-2740, -7336, -6227)), 2, 6, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0103 : BasePool := (.node gPool8p92_pool92_part_0101
    gPool8p92_pool92_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0104 : BasePool := (.leaf ⟨((-7685, -580, -6380), (172,
    -9979, 700), (-6404, 428, 7675)), 3, 1, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0105 : BasePool := (.leaf ⟨((-9925, -1100, 620), (508,
    1019,
    9940), (-1156, 9892, -955)), 3, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0106 : BasePool := (.node gPool8p92_pool92_part_0104
    gPool8p92_pool92_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0107 : BasePool := (.node gPool8p92_pool92_part_0103
    gPool8p92_pool92_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0108 : BasePool := (.node gPool8p92_pool92_part_0100
    gPool8p92_pool92_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0109 : BasePool := (.leaf ⟨((6005, 4960, -6280), (-2432,
    -6349, -7340), (-7624, 5932,
    -2605)), 3, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0110 : BasePool := (.leaf ⟨((3451, 3332, -8780), (2900,
    -9275, -2380), (-8932, -1724,
    -4165)), 3, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0111 : BasePool := (.node gPool8p92_pool92_part_0109
    gPool8p92_pool92_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0112 : BasePool := (.leaf ⟨((5125, -8572, -596), (-6700,
    -4421, 5972), (-5380,
    -2660, -8005)), 3, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0113 : BasePool := (.leaf ⟨((-6085, -5180, -6020), (532,
    7301, -6820), (7924,
    -4468, -4165)), 4, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0114 : BasePool := (.node gPool8p92_pool92_part_0112
    gPool8p92_pool92_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0115 : BasePool := (.node gPool8p92_pool92_part_0111
    gPool8p92_pool92_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0116 : BasePool := (.leaf ⟨((-3115, 8680, 3880), (4088,
    4909,
    -7700), (-8584, -812, -5075)), 4, 1, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0117 : BasePool := (.leaf ⟨((-9205, -3920, 40), (1136,
    -2765,
    -9548), (3752, -8780, 2989)), 4, 3, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0118 : BasePool := (.node gPool8p92_pool92_part_0116
    gPool8p92_pool92_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0119 : BasePool := (.leaf ⟨((7301, 532, 6820), (-5180,
    -6085, 6020), (4468, -7924, -4165)), 4, 4, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0120 : BasePool := (.leaf ⟨((-965, 5380, -8380), (9748,
    -1211,
    -1900), (-2036, -8348, -5125)), 2, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0121 : BasePool := (.node gPool8p92_pool92_part_0119
    gPool8p92_pool92_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0122 : BasePool := (.node gPool8p92_pool92_part_0118
    gPool8p92_pool92_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0123 : BasePool := (.node gPool8p92_pool92_part_0115
    gPool8p92_pool92_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0124 : BasePool := (.node gPool8p92_pool92_part_0108
    gPool8p92_pool92_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0125 : BasePool := (.node gPool8p92_pool92_part_0093
    gPool8p92_pool92_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0126 : BasePool := (.node gPool8p92_pool92_part_0062
    gPool8p92_pool92_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0127 : BasePool := (.leaf ⟨((-6345, -5790, 5130), (4770,
    2295, 8490), (-6090, 7830, 1305)), 0, 0, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0128 : BasePool := (.leaf ⟨((4235, 4480, 7880), (5120,
    5995,
    -6160), (-7480, 6640, 245)), 3, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0129 : BasePool := (.node gPool8p92_pool92_part_0127
    gPool8p92_pool92_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0130 : BasePool := (.leaf ⟨((-6345, -5130, -5790), (-162,
    7575, -6534), (7734, -4050, -4887)), 0, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0131 : BasePool := (.leaf ⟨((-6413, -2384, -7300), (6416,
    3563, -6800), (4220, -9040, -755)), 2, 1, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0132 : BasePool := (.node gPool8p92_pool92_part_0130
    gPool8p92_pool92_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0133 : BasePool := (.node gPool8p92_pool92_part_0129
    gPool8p92_pool92_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0134 : BasePool := (.leaf ⟨((-8051, -3632, 4700), (2320,
    5365, 8120), (-5468, 7624, -3475)), 2, 4, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0135 : BasePool := (.leaf ⟨((5645, 80, 8260), (-8240,
    757,
    5624), (-580, -9976, 493)), 2, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0136 : BasePool := (.node gPool8p92_pool92_part_0134
    gPool8p92_pool92_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0137 : BasePool := (.leaf ⟨((9605, -2020, -1940), (-1940,
    -9797, 596), (-2020, -196, -9797)), 2, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0138 : BasePool := (.leaf ⟨((-7819, -3392, 5240), (4000,
    3725, 8380), (-4792, 8644, -1555)), 3, 1, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0139 : BasePool := (.node gPool8p92_pool92_part_0137
    gPool8p92_pool92_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0140 : BasePool := (.node gPool8p92_pool92_part_0136
    gPool8p92_pool92_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0141 : BasePool := (.node gPool8p92_pool92_part_0133
    gPool8p92_pool92_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0142 : BasePool := (.leaf ⟨((-5491, 4060, -7312), (4388,
    8845, 1616), (7120, -2320, -6635)),
    3, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0143 : BasePool := (.leaf ⟨((-7795, 1180, -6160), (-5020,
    4717, 7256), (3760, 8744, -3083)), 3, 5,
    8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0144 : BasePool := (.node gPool8p92_pool92_part_0142
    gPool8p92_pool92_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0145 : BasePool := (.leaf ⟨((-3307, 8224, -4640), (9376,
    3443, -580), (1120, -4540, -8845)), 4,
    1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0146 : BasePool := (.leaf ⟨((-4717, -5156, -7160), (7844,
    1267, -6080), (4040, -8480, 3445)), 4, 1, 19,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0147 : BasePool := (.node gPool8p92_pool92_part_0145
    gPool8p92_pool92_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0148 : BasePool := (.node gPool8p92_pool92_part_0144
    gPool8p92_pool92_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0149 : BasePool := (.leaf ⟨((-7085, -6920, -1420),
    (-4280,
    2605, 8660), (-5620, 6740,
    -4805)), 2, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0150 : BasePool := (.leaf ⟨((-1595, -7540, 6380), (7540,
    3245, 5720), (-6380, 5720,
    5165)), 4, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0151 : BasePool := (.node gPool8p92_pool92_part_0149
    gPool8p92_pool92_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0152 : BasePool := (.leaf ⟨((-9877, 1136, 1120), (1136,
    77,
    9940), (1120, 9940,
    -205)), 2, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0153 : BasePool := (.leaf ⟨((7795, -4708, -4144), (3940,
    8819, -2608), (4880, 400, 8725)),
    4, 5, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0154 : BasePool := (.node gPool8p92_pool92_part_0152
    gPool8p92_pool92_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0155 : BasePool := (.node gPool8p92_pool92_part_0151
    gPool8p92_pool92_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0156 : BasePool := (.node gPool8p92_pool92_part_0148
    gPool8p92_pool92_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0157 : BasePool := (.node gPool8p92_pool92_part_0141
    gPool8p92_pool92_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0158 : BasePool := (.leaf ⟨((-3245, -6520, 6860), (-7400,
    -2773,
    -6136), (5900, -7064, -3923)), 4, 6, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0159 : BasePool := (.leaf ⟨((8505, -3510, -3930), (-450,
    6951,
    -7182), (5250, 6282, 5751)), 0, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0160 : BasePool := (.node gPool8p92_pool92_part_0158
    gPool8p92_pool92_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0161 : BasePool := (.leaf ⟨((-1767, -4194, -8910), (5130,
    7335, -4470), (8406, -5358, 855)), 0, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0162 : BasePool := (.leaf ⟨((-3851, 1168, -9160), (-8240,
    4045,
    3980), (4168, 9076, -595)), 2, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0163 : BasePool := (.node gPool8p92_pool92_part_0161
    gPool8p92_pool92_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0164 : BasePool := (.node gPool8p92_pool92_part_0160
    gPool8p92_pool92_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0165 : BasePool := (.leaf ⟨((8693, -4376, -2320),
    (3224, 8557, -4060), (3760, 2780, 8845)), 3, 1, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0166 : BasePool := (.leaf ⟨((-3853, 496, -9220), (7504,
    -5653, -3440), (-5380, -8240, 1805)), 3, 1, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0167 : BasePool := (.node gPool8p92_pool92_part_0165
    gPool8p92_pool92_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0168 : BasePool := (.leaf ⟨((2317, 8060, -5456),
    (8060, 1555, 5720), (5456, -5720, -6133)), 3, 3, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0169 : BasePool := (.leaf ⟨((-9395, -640, -3380),
    (-2048, 8939, 4000), (2764, 4448, -8525)), 3, 4, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0170 : BasePool := (.node gPool8p92_pool92_part_0168
    gPool8p92_pool92_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0171 : BasePool := (.node gPool8p92_pool92_part_0167
    gPool8p92_pool92_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0172 : BasePool := (.node gPool8p92_pool92_part_0164
    gPool8p92_pool92_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0173 : BasePool := (.leaf ⟨((-245, -10000, -200), (-6640,
    13, 7484), (-7480, 316, -6637)), 3, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0174 : BasePool := (.leaf ⟨((3731, 9208, 1180), (9160,
    -3445, -2080), (-1508, 1856, -9715)), 4, 1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0175 : BasePool := (.node gPool8p92_pool92_part_0173
    gPool8p92_pool92_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0176 : BasePool := (.leaf ⟨((1709, -9320, -3212), (-8312,
    -3115, 4616), (-5300, 1880, -8275)), 4, 3, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0177 : BasePool := (.leaf ⟨((-2675, 5380, 8000), (6500,
    -5125, 5620), (7120, 6700, -2125)), 2, 0, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0178 : BasePool := (.node gPool8p92_pool92_part_0176
    gPool8p92_pool92_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0179 : BasePool := (.node gPool8p92_pool92_part_0175
    gPool8p92_pool92_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0180 : BasePool := (.leaf ⟨((-5771, -8072, 1280), (-8120,
    5485, -2020), (928, -2204, -9715)), 2, 4,
    14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0181 : BasePool := (.leaf ⟨((-6707, -6560, 3476), (-4960,
    7445, 4480), (-5524, 1280, -8243)), 2, 3, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0182 : BasePool := (.node gPool8p92_pool92_part_0180
    gPool8p92_pool92_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0183 : BasePool := (.leaf ⟨((7301, -2132, -6500), (6500,
    5125, 5620), (2132, -8324, 5125)), 4, 1, 24,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0184 : BasePool := (.leaf ⟨((7795, 1280, -6140), (224,
    -9845, -1768), (-6268, 1240, -7699)), 3, 2, 11,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0185 : BasePool := (.node gPool8p92_pool92_part_0183
    gPool8p92_pool92_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0186 : BasePool := (.node gPool8p92_pool92_part_0182
    gPool8p92_pool92_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0187 : BasePool := (.node gPool8p92_pool92_part_0179
    gPool8p92_pool92_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0188 : BasePool := (.node gPool8p92_pool92_part_0172
    gPool8p92_pool92_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0189 : BasePool := (.node gPool8p92_pool92_part_0157
    gPool8p92_pool92_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0190 : BasePool := (.leaf ⟨((-9595, 196, 2828), (980,
    9595,
    2660),
    (-2660, 2828, -9221)), 3, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0191 : BasePool := (.leaf ⟨((2821, 1628, 9460), (6380,
    -7685, -580), (7172,
    6196, -3205)), 3, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0192 : BasePool := (.node gPool8p92_pool92_part_0190
    gPool8p92_pool92_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0193 : BasePool := (.leaf ⟨((-395, -1240, -9920), (7192,
    -6931, 580), (-6944,
    -7108, 1165)), 3, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0194 : BasePool := (.leaf ⟨((2745, -2442, 9306), (-3630,
    -9225, -1350), (8910,
    -3006, -3417)), 0, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0195 : BasePool := (.node gPool8p92_pool92_part_0193
    gPool8p92_pool92_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0196 : BasePool := (.node gPool8p92_pool92_part_0192
    gPool8p92_pool92_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0197 : BasePool := (.leaf ⟨((-2439, -3090, 9198), (150,
    -9495,
    -3150), (9702, -630, 2361)), 0, 2, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0198 : BasePool := (.leaf ⟨((9925, -1100, 620), (1252,
    9211,
    -3700),
    (-164, 3748, 9275)), 2, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0199 : BasePool := (.node gPool8p92_pool92_part_0197
    gPool8p92_pool92_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0200 : BasePool := (.leaf ⟨((4019, 3440, -8492), (-7792,
    -3595,
    -5144), (-4820, 8680, 1235)), 2, 3, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0201 : BasePool := (.leaf ⟨((-685, 332, 9976), (-1420,
    -9901, 232),
    (9880, -1400, 725)), 2, 5, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0202 : BasePool := (.node gPool8p92_pool92_part_0200
    gPool8p92_pool92_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0203 : BasePool := (.node gPool8p92_pool92_part_0199
    gPool8p92_pool92_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0204 : BasePool := (.node gPool8p92_pool92_part_0196
    gPool8p92_pool92_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0205 : BasePool := (.leaf ⟨((7699, -1768, -6140),
    (-1240, -9845, 1280), (-6268, -224, -7795)), 3, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0206 : BasePool := (.leaf ⟨((7885, 980, -6080), (3116,
    7885, 5312), (5312, -6080, 5909)), 3, 3, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0207 : BasePool := (.node gPool8p92_pool92_part_0205
    gPool8p92_pool92_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0208 : BasePool := (.leaf ⟨((5365, -5104, -6728),
    (3920, -5555, 7340), (-7480, -6572, -979)), 3, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0209 : BasePool := (.leaf ⟨((-2005, -2936, -9352),
    (-7720, 6355, -340), (6040, 7148, -3539)), 3, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0210 : BasePool := (.node gPool8p92_pool92_part_0208
    gPool8p92_pool92_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0211 : BasePool := (.node gPool8p92_pool92_part_0207
    gPool8p92_pool92_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0212 : BasePool := (.leaf ⟨((8845,
    -3364, -3248), (3620, 9325, 200), (2960, -1352, 9461)), 3, 6, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0213 : BasePool := (.leaf ⟨((3245, -8756,
    -3592), (8180, 685, 5720), (-4760, -4792, 7381)), 3, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0214 : BasePool := (.node gPool8p92_pool92_part_0212
    gPool8p92_pool92_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0215 : BasePool := (.leaf ⟨((6125, 700,
    -7880), (-7868, -499, -6160), (-824, 9968, 245)), 4, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0216 : BasePool := (.leaf ⟨((-4915, 8620, -1280),
    (-8236, -5075, -2552), (-2848, -200, 9589)), 4, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0217 : BasePool := (.node gPool8p92_pool92_part_0215
    gPool8p92_pool92_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0218 : BasePool := (.node gPool8p92_pool92_part_0214
    gPool8p92_pool92_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0219 : BasePool := (.node gPool8p92_pool92_part_0211
    gPool8p92_pool92_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0220 : BasePool := (.node gPool8p92_pool92_part_0204
    gPool8p92_pool92_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0221 : BasePool := (.leaf ⟨((-9043, -1460, 4024), (-3980,
    -595, -9160), (1576, -9880, -43)), 4, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0222 : BasePool := (.leaf ⟨((-1421, -4960, -8572), (928,
    8555, -5104), (9860, -1520, -755)), 4, 3, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0223 : BasePool := (.node gPool8p92_pool92_part_0221
    gPool8p92_pool92_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0224 : BasePool := (.leaf ⟨((-8845, 2320, 4060), (-4304,
    -7435, -5128), (1828, -6280, 7571)), 4, 3, 19,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0225 : BasePool := (.leaf ⟨((1165, 8480, 5180), (-5536,
    4885, -6752), (-8252, -2080, 5261)), 4, 3, 22,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0226 : BasePool := (.node gPool8p92_pool92_part_0224
    gPool8p92_pool92_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0227 : BasePool := (.node gPool8p92_pool92_part_0223
    gPool8p92_pool92_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0228 : BasePool := (.leaf ⟨((-1067, 8456, 5240), (2456,
    -4883, 8380), (9640, 2180, -1555)),
    4, 4, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0229 : BasePool := (.leaf ⟨((8275, -3112, -4684), (-200,
    -8491, 5288), (-5620, -4280, -7085)), 4,
    6, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0230 : BasePool := (.node gPool8p92_pool92_part_0228
    gPool8p92_pool92_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0231 : BasePool := (.leaf ⟨((-685, -332, 9976), (1420,
    -9901, -232), (9880, 1400, 725)), 4,
    6, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0232 : BasePool := (.leaf ⟨((-8845, 1856, -4292), (1120,
    -8075, -5800), (-4540, -5608, 6931)), 2, 5,
    7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0233 : BasePool := (.node gPool8p92_pool92_part_0231
    gPool8p92_pool92_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0234 : BasePool := (.node gPool8p92_pool92_part_0230
    gPool8p92_pool92_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0235 : BasePool := (.node gPool8p92_pool92_part_0227
    gPool8p92_pool92_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0236 : BasePool := (.leaf ⟨((7027, 3440, -6236), (-7120,
    3595, -6040), (164, 8680,
    4973)), 3, 3, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0237 : BasePool := (.leaf ⟨((1595, 580, 9860), (-6740,
    -7237, 1516), (7220, -6884, -763)),
    3, 6, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0238 : BasePool := (.node gPool8p92_pool92_part_0236
    gPool8p92_pool92_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0239 : BasePool := (.leaf ⟨((8809, -4462, 1610), (4738,
    8441, -2530), (-230, 2990, 9545)),
    4, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0240 : BasePool := (.leaf ⟨((-1805, -5380, -8240),
    (-2780,
    8315, -4820), (9440, 1420, -2995)), 3,
    0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0241 : BasePool := (.node gPool8p92_pool92_part_0239
    gPool8p92_pool92_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0242 : BasePool := (.node gPool8p92_pool92_part_0238
    gPool8p92_pool92_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0243 : BasePool := (.leaf ⟨((2605, 9640, -620), (3560,
    -1555, -9220), (-8980, 2180,
    -3835)), 1, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0244 : BasePool := (.leaf ⟨((3177, 9486, 150), (8730,
    -2985,
    3870), (3714, -1098, -9225)),
    0, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0245 : BasePool := (.node gPool8p92_pool92_part_0243
    gPool8p92_pool92_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0246 : BasePool := (.leaf ⟨((-1527, -9486, -2790),
    (-2790,
    -2295, 9330), (-9486, 2202,
    -2295)), 0, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0247 : BasePool := (.leaf ⟨((-7675, 3500, -5380), (-3268,
    -9349, -1420), (-5524, 668,
    8315)), 1, 1, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0248 : BasePool := (.node gPool8p92_pool92_part_0246
    gPool8p92_pool92_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0249 : BasePool := (.node gPool8p92_pool92_part_0245
    gPool8p92_pool92_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0250 : BasePool := (.node gPool8p92_pool92_part_0242
    gPool8p92_pool92_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0251 : BasePool := (.node gPool8p92_pool92_part_0235
    gPool8p92_pool92_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0252 : BasePool := (.node gPool8p92_pool92_part_0220
    gPool8p92_pool92_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0253 : BasePool := (.node gPool8p92_pool92_part_0189
    gPool8p92_pool92_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0254 : BasePool := (.node gPool8p92_pool92_part_0126
    gPool8p92_pool92_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0255 : BasePool := (.leaf ⟨((5675,
    8120, 1400), (5656, -5075, 6508), (5992, -2900, -7469)), 1, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0256 : BasePool := (.leaf ⟨((8051, -4420,
    3968), (3268, -2285, -9176), (4960, 8680, -395)), 1, 2, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0257 : BasePool := (.node gPool8p92_pool92_part_0255
    gPool8p92_pool92_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0258 : BasePool := (.leaf ⟨((2957, 4220,
    8576), (-6020, 7795, -1760), (-7424, -4640, 4843)), 1, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0259 : BasePool := (.leaf ⟨((-6773, 640, 7336),
    (-2080, 9395, -2740), (-7064, -3380, -6227)), 1, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0260 : BasePool := (.node gPool8p92_pool92_part_0258
    gPool8p92_pool92_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0261 : BasePool := (.node gPool8p92_pool92_part_0257
    gPool8p92_pool92_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0262 : BasePool := (.leaf ⟨((7675,
    5380, -3500), (4684, -965, 8788), (4388, -8380, -3259)), 1, 3, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0263 : BasePool := (.leaf ⟨((9107, -4060,
    824), (-2660, -4205, 8680), (-3176, -8120, -4907)), 1, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0264 : BasePool := (.node gPool8p92_pool92_part_0262
    gPool8p92_pool92_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0265 : BasePool := (.leaf ⟨((8435,
    -4480, -2980), (4352, 8939, -1120), (3164, -352, 9485)), 1, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0266 : BasePool := (.leaf ⟨((-7483, -4156,
    5180), (-5644, -133, -8260), (3500, -9100, -2245)), 1, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0267 : BasePool := (.node gPool8p92_pool92_part_0265
    gPool8p92_pool92_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0268 : BasePool := (.node gPool8p92_pool92_part_0264
    gPool8p92_pool92_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0269 : BasePool := (.node gPool8p92_pool92_part_0261
    gPool8p92_pool92_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0270 : BasePool := (.leaf ⟨((-2605, -1492, -9544),
    (-8660,
    -4019, 2992), (-4280, 9040, -245)), 1, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0271 : BasePool := (.leaf ⟨((6355, 7720, 340), (6040,
    -5237,
    6016), (4820, -3616, -7987)), 1, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0272 : BasePool := (.node gPool8p92_pool92_part_0270
    gPool8p92_pool92_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0273 : BasePool := (.leaf ⟨((7675, -4388, 4684), (-3500,
    3259, 8788), (-5380, -8380, 965)), 1, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0274 : BasePool := (.leaf ⟨((-6035, 3016, -7388), (7480,
    5365, -3920), (2780, -7888, -5491)), 1, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0275 : BasePool := (.node gPool8p92_pool92_part_0273
    gPool8p92_pool92_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0276 : BasePool := (.node gPool8p92_pool92_part_0272
    gPool8p92_pool92_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0277 : BasePool := (.leaf ⟨((7885, 2380, -5680), (5452,
    -6989, 4640), (-2864, -6752, -6805)), 2, 1, 24,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0278 : BasePool := (.leaf ⟨((6931, 5800, 4292), (-5608,
    8075, -1856), (-4540, -1120, 8845)), 2, 3, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0279 : BasePool := (.node gPool8p92_pool92_part_0277
    gPool8p92_pool92_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0280 : BasePool := (.leaf ⟨((-7381, -4792, -4760),
    (-5720,
    685, 8180), (-3592, 8756, -3245)), 2, 4, 10,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0281 : BasePool := (.leaf ⟨((-8749, -568, -4820), (-4360,
    -3445, 8320), (-2132, 9376, 2765)), 2, 4, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0282 : BasePool := (.node gPool8p92_pool92_part_0280
    gPool8p92_pool92_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0283 : BasePool := (.node gPool8p92_pool92_part_0279
    gPool8p92_pool92_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0284 : BasePool := (.node gPool8p92_pool92_part_0276
    gPool8p92_pool92_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0285 : BasePool := (.node gPool8p92_pool92_part_0269
    gPool8p92_pool92_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0286 : BasePool := (.leaf ⟨((-3475, 200, -9380), (-8632,
    3851, 3280), (3676,
    9232, -1165)), 2, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0287 : BasePool := (.leaf ⟨((-8005, 5900, -1100), (5380,
    7867, 3044), (2660, 1844,
    -9467)), 2, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0288 : BasePool := (.node gPool8p92_pool92_part_0286
    gPool8p92_pool92_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0289 : BasePool := (.leaf ⟨((-1165, -7588, -6416), (9820,
    109, -1912), (1520,
    -6520, 7435)), 2, 6, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0290 : BasePool := (.leaf ⟨((-7493, -6124, -2540), (6524,
    -7493, -1180), (-1180,
    -2540, 9605)), 3, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0291 : BasePool := (.node gPool8p92_pool92_part_0289
    gPool8p92_pool92_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0292 : BasePool := (.node gPool8p92_pool92_part_0288
    gPool8p92_pool92_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0293 : BasePool := (.leaf ⟨((8053, 3704, -4640), (3896,
    -9197,
    -580), (-4480, -1340, -8845)), 3, 1, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0294 : BasePool := (.leaf ⟨((-2387, -9460, -2216), (3700,
    -2995,
    8800), (-8984, 1280, 4213)), 3, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0295 : BasePool := (.node gPool8p92_pool92_part_0293
    gPool8p92_pool92_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0296 : BasePool := (.leaf ⟨((-59, 7700, 6388), (-9988,
    325,
    -484), (-580, -6380, 7685)), 3, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0297 : BasePool := (.leaf ⟨((7157, -1520, 6824), (6800,
    -755, -7300),
    (1624, 9860, 493)), 3, 3, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0298 : BasePool := (.node gPool8p92_pool92_part_0296
    gPool8p92_pool92_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0299 : BasePool := (.node gPool8p92_pool92_part_0295
    gPool8p92_pool92_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0300 : BasePool := (.node gPool8p92_pool92_part_0292
    gPool8p92_pool92_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0301 : BasePool := (.leaf ⟨((4165, 8780, 2380), (8932,
    -3451, -2900), (-1724, 3332, -9275)), 3, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0302 : BasePool := (.leaf ⟨((-7315, 6820, -280), (-6428,
    -7021, -3080), (-2296, -2072, 9515)), 3, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0303 : BasePool := (.node gPool8p92_pool92_part_0301
    gPool8p92_pool92_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0304 : BasePool := (.leaf ⟨((7301, -6500, -2132),
    (2132, 5125, -8324), (6500, 5620, 5125)), 4, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0305 : BasePool := (.leaf ⟨((-5965, 3520, -7220), (2176,
    9365, 2768), (7732, 80, -6349)), 4, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0306 : BasePool := (.node gPool8p92_pool92_part_0304
    gPool8p92_pool92_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0307 : BasePool := (.node gPool8p92_pool92_part_0303
    gPool8p92_pool92_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0308 : BasePool := (.leaf ⟨((-9901, -140, 1432),
    (1268, -5555, 8224), (680, 8320, 5515)), 4, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0309 : BasePool := (.leaf ⟨((7531, 6560, -592), (-5408,
    5645, -6244), (-3760, 5020, 7795)), 4, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0310 : BasePool := (.node gPool8p92_pool92_part_0308
    gPool8p92_pool92_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0311 : BasePool := (.leaf ⟨((-3341, -4060, -8512),
    (7588, 4205, -4984), (5600, -8120, 1675)), 4, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0312 : BasePool := (.leaf ⟨((-5333, -8056, 2600), (7256,
    -5933, -3500), (4360, 20, 9005)), 4, 4, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0313 : BasePool := (.node gPool8p92_pool92_part_0311
    gPool8p92_pool92_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0314 : BasePool := (.node gPool8p92_pool92_part_0310
    gPool8p92_pool92_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0315 : BasePool := (.node gPool8p92_pool92_part_0307
    gPool8p92_pool92_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0316 : BasePool := (.node gPool8p92_pool92_part_0300
    gPool8p92_pool92_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0317 : BasePool := (.node gPool8p92_pool92_part_0285
    gPool8p92_pool92_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0318 : BasePool := (.leaf ⟨((2605, 9320, 2540), (-9640,
    2677, 64), (-620, -2464, 9677)), 4, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0319 : BasePool := (.leaf ⟨((-2605, -8980, -3560), (-620,
    3835, -9220), (9640, -2180, -1555)), 2, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0320 : BasePool := (.node gPool8p92_pool92_part_0318
    gPool8p92_pool92_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0321 : BasePool := (.leaf ⟨((4743, 4410, -7626), (7074,
    3255, 6282), (5250, -8370, -1575)), 0, 2, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0322 : BasePool := (.leaf ⟨((6917, -3244, -6460), (-356,
    -9083, 4180), (-7220, -2660, -6395)), 1, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0323 : BasePool := (.node gPool8p92_pool92_part_0321
    gPool8p92_pool92_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0324 : BasePool := (.node gPool8p92_pool92_part_0320
    gPool8p92_pool92_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0325 : BasePool := (.leaf ⟨((9605, 2540, -1180), (-2108,
    3781, -9020), (-1844, 8908, 4165)), 1, 1, 11,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0326 : BasePool := (.leaf ⟨((-8845, -2320, -4060), (4304,
    -7435, -5128), (-1828, -6280, 7571)), 1, 2, 22,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0327 : BasePool := (.node gPool8p92_pool92_part_0325
    gPool8p92_pool92_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0328 : BasePool := (.leaf ⟨((2675, -7120, 6500), (-496,
    6635, 7472), (-9628, -2320, 1421)), 1, 2,
    23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0329 : BasePool := (.leaf ⟨((3347, 680, 9404), (6920,
    -6955,
    -1960), (6404, 7160, -2797)), 1, 3, 24,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0330 : BasePool := (.node gPool8p92_pool92_part_0328
    gPool8p92_pool92_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0331 : BasePool := (.node gPool8p92_pool92_part_0327
    gPool8p92_pool92_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0332 : BasePool := (.node gPool8p92_pool92_part_0324
    gPool8p92_pool92_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0333 : BasePool := (.leaf ⟨((-9325, 200, 3620), (-3608,
    469,
    -9320), (-356, -9992,
    -365)), 1, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0334 : BasePool := (.leaf ⟨((-5485, -2020, -8120),
    (-2204,
    9715, -928), (8072, 1280,
    -5771)), 2, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0335 : BasePool := (.node gPool8p92_pool92_part_0333
    gPool8p92_pool92_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0336 : BasePool := (.leaf ⟨((-773, 9836, 1660), (836,
    1723,
    -9820), (-9940, -620,
    -955)), 3, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0337 : BasePool := (.leaf ⟨((3725, 7900, 4880), (-8228,
    371,
    5680), (4304, -6128, 6635)), 3,
    1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0338 : BasePool := (.node gPool8p92_pool92_part_0336
    gPool8p92_pool92_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0339 : BasePool := (.node gPool8p92_pool92_part_0335
    gPool8p92_pool92_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0340 : BasePool := (.leaf ⟨((-5645, -8260, -80), (7748,
    -5261, -3520), (2864, -2048,
    9365)), 3, 1, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0341 : BasePool := (.leaf ⟨((-7483, 4156, 5180), (5644,
    -133, 8260), (3500, 9100, -2245)),
    3, 1, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0342 : BasePool := (.node gPool8p92_pool92_part_0340
    gPool8p92_pool92_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0343 : BasePool := (.leaf ⟨((5365, 8120, 2320), (-3256,
    4525, -8308), (-7792, 3700,
    5069)), 3, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0344 : BasePool := (.leaf ⟨((7213, 4820, 4984), (-6700,
    2995, 6800), (1784, -8240, 5387)),
    3, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0345 : BasePool := (.node gPool8p92_pool92_part_0343
    gPool8p92_pool92_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0346 : BasePool := (.node gPool8p92_pool92_part_0342
    gPool8p92_pool92_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0347 : BasePool := (.node gPool8p92_pool92_part_0339
    gPool8p92_pool92_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0348 : BasePool := (.node gPool8p92_pool92_part_0332
    gPool8p92_pool92_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0349 : BasePool := (.leaf ⟨((7301, 4732, 4940), (4940,
    -8645,
    980), (4732, 1724, -8645)), 3, 4, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0350 : BasePool := (.leaf ⟨((6917, 3244, -6460), (356,
    -9083, -4180),
    (-7220, 2660, -6395)), 3, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0351 : BasePool := (.node gPool8p92_pool92_part_0349
    gPool8p92_pool92_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0352 : BasePool := (.leaf ⟨((-10003, 196, 40), (196,
    9203,
    3920),
    (40, 3920, -9205)), 4, 1, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0353 : BasePool := (.leaf ⟨((-4165, 2380, -8780), (8092,
    5381, -2380), (4156,
    -8092, -4165)), 4, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0354 : BasePool := (.node gPool8p92_pool92_part_0352
    gPool8p92_pool92_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0355 : BasePool := (.node gPool8p92_pool92_part_0351
    gPool8p92_pool92_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0356 : BasePool := (.leaf ⟨((-9613, 784, -2660), (-784,
    8437,
    5320), (2660, 5320, -8045)), 4, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0357 : BasePool := (.leaf ⟨((-5365, 2320, 8120), (8336,
    2995, 4652),
    (-1352, 9260, -3539)), 3, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0358 : BasePool := (.node gPool8p92_pool92_part_0356
    gPool8p92_pool92_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0359 : BasePool := (.leaf ⟨((9715, 2320, 580), (1856,
    -8845,
    4292),
    (1508, -4060, -9019)), 1, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0360 : BasePool := (.leaf ⟨((9275, 2380, 2900), (-3700,
    4525, 8120), (620,
    -8600, 5075)), 3, 0, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0361 : BasePool := (.node gPool8p92_pool92_part_0359
    gPool8p92_pool92_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0362 : BasePool := (.node gPool8p92_pool92_part_0358
    gPool8p92_pool92_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0363 : BasePool := (.node gPool8p92_pool92_part_0355
    gPool8p92_pool92_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0364 : BasePool := (.leaf ⟨((-5845, -3160, -7480),
    (-6472,
    7379, 1940), (4904, 5972, -6355)), 1, 1, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0365 : BasePool := (.leaf ⟨((-1595, 9860, 580), (8492,
    1669,
    -5020), (-5044, -308, -8635)), 3, 4, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0366 : BasePool := (.node gPool8p92_pool92_part_0364
    gPool8p92_pool92_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0367 : BasePool := (.leaf ⟨((6635, -7120, -2320), (5680,
    6805, -4640), (4880, 1760, 8555)), 1, 0, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0368 : BasePool := (.leaf ⟨((-1747, 2296, -9580), (-4696,
    -8747,
    -1240), (-8660, 4280, 2605)), 3, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0369 : BasePool := (.node gPool8p92_pool92_part_0367
    gPool8p92_pool92_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0370 : BasePool := (.node gPool8p92_pool92_part_0366
    gPool8p92_pool92_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0371 : BasePool := (.leaf ⟨((139, -9848, -1760),
    (4040, -1555, 9020), (-9152, -836, 3955)), 1, 1, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0372 : BasePool := (.leaf ⟨((2605, -9640, 620), (-3560,
    -1555, -9220), (8980, 2180, -3835)), 4, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0373 : BasePool := (.node gPool8p92_pool92_part_0371
    gPool8p92_pool92_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0374 : BasePool := (.leaf ⟨((-43, -4024, -9160),
    (-1576, -9043, 3980), (-9880, 1460, -595)), 1, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0375 : BasePool := (.leaf ⟨((-8147, -200, -5804), (5720,
    -2005, -7960), (-1004, -9800, 1747)), 1, 3, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0376 : BasePool := (.node gPool8p92_pool92_part_0374
    gPool8p92_pool92_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0377 : BasePool := (.node gPool8p92_pool92_part_0373
    gPool8p92_pool92_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0378 : BasePool := (.node gPool8p92_pool92_part_0370
    gPool8p92_pool92_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0379 : BasePool := (.node gPool8p92_pool92_part_0363
    gPool8p92_pool92_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0380 : BasePool := (.node gPool8p92_pool92_part_0348
    gPool8p92_pool92_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0381 : BasePool := (.node gPool8p92_pool92_part_0317
    gPool8p92_pool92_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0382 : BasePool := (.leaf ⟨((9005, 3500, 2600), (-4180,
    8627, 2864), (-1240, -3664, 9227)), 1, 6, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0383 : BasePool := (.leaf ⟨((1595, -7540, -6380), (-1732,
    6149, -7700), (9724, 2332, -325)), 2, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0384 : BasePool := (.node gPool8p92_pool92_part_0382
    gPool8p92_pool92_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0385 : BasePool := (.leaf ⟨((-1915, 20, 9820), (9404,
    2885,
    1828), (-2828, 9580, -571)), 2, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0386 : BasePool := (.leaf ⟨((-955, -1660, 9820), (2188,
    -9659, -1420), (9716, 2012, 1285)), 2, 4, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0387 : BasePool := (.node gPool8p92_pool92_part_0385
    gPool8p92_pool92_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0388 : BasePool := (.node gPool8p92_pool92_part_0384
    gPool8p92_pool92_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0389 : BasePool := (.leaf ⟨((5299, 3568, 7700), (560,
    -9205,
    3880), (8468, -1624, -5075)), 2, 4,
    23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0390 : BasePool := (.leaf ⟨((6355, -4360, 6380), (232,
    -8149, -5800), (7724, 3832, -5075)), 4, 1, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0391 : BasePool := (.node gPool8p92_pool92_part_0389
    gPool8p92_pool92_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0392 : BasePool := (.leaf ⟨((-7493, 6124, -2540), (-6524,
    -7493, 1180), (-1180, 2540, 9605)), 1, 4,
    18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0393 : BasePool := (.leaf ⟨((-903, 1530, -9846), (9954,
    585,
    -822), (450, -9870, -1575)), 0, 3, 22,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0394 : BasePool := (.node gPool8p92_pool92_part_0392
    gPool8p92_pool92_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0395 : BasePool := (.node gPool8p92_pool92_part_0391
    gPool8p92_pool92_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0396 : BasePool := (.node gPool8p92_pool92_part_0388
    gPool8p92_pool92_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0397 : BasePool := (.leaf ⟨((4309, 2488, 8680), (-6040,
    -6355, 4820), (6712, -7316,
    -1235)), 1, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0398 : BasePool := (.leaf ⟨((3445, 4040, -8480), (3832,
    -8851, -2660), (-8576, -2332,
    -4595)), 3, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0399 : BasePool := (.node gPool8p92_pool92_part_0397
    gPool8p92_pool92_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0400 : BasePool := (.leaf ⟨((4211, 8848, 2020), (4880,
    -4085, 7720), (7652, -2264,
    -6035)), 4, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0401 : BasePool := (.leaf ⟨((6523, -836, 7540), (-7564,
    -1477, 6380), (580, -9860, -1595)),
    1, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0402 : BasePool := (.node gPool8p92_pool92_part_0400
    gPool8p92_pool92_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0403 : BasePool := (.node gPool8p92_pool92_part_0399
    gPool8p92_pool92_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0404 : BasePool := (.leaf ⟨((-5845, -7480, -3160), (8120,
    -5365, -2320), (40,
    -3920, 9205)), 1, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0405 : BasePool := (.leaf ⟨((8467, -1256, 5180), (3256,
    8917, -3160), (-4220, 4360,
    7955)), 2, 4, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0406 : BasePool := (.node gPool8p92_pool92_part_0404
    gPool8p92_pool92_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0407 : BasePool := (.leaf ⟨((-8635, -580, -5020), (-1708,
    -9019, 3980), (-4756,
    4292, 7685)), 1, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0408 : BasePool := (.leaf ⟨((2803, 8704, 4060), (-8896,
    3947, -2320), (-3620, -2960,
    8845)), 1, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0409 : BasePool := (.node gPool8p92_pool92_part_0407
    gPool8p92_pool92_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0410 : BasePool := (.node gPool8p92_pool92_part_0406
    gPool8p92_pool92_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0411 : BasePool := (.node gPool8p92_pool92_part_0403
    gPool8p92_pool92_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0412 : BasePool := (.node gPool8p92_pool92_part_0396
    gPool8p92_pool92_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0413 : BasePool := (.leaf ⟨((-3307, -8224, 4640), (-9376,
    3443, -580), (-1120, -4540, -8845)), 1, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0414 : BasePool := (.leaf ⟨((1723, -9764, -1340), (2764,
    -827,
    9580), (-9460, -2020, 2555)), 1, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0415 : BasePool := (.node gPool8p92_pool92_part_0413
    gPool8p92_pool92_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0416 : BasePool := (.leaf ⟨((-2605, 8084, 5288), (8980,
    4045,
    -1760), (-3560, 4288, -8309)), 1, 6, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0417 : BasePool := (.leaf ⟨((1715, -9712, -1684), (-2320,
    -2059,
    9512), (-9580, -1240, -2605)), 1, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0418 : BasePool := (.node gPool8p92_pool92_part_0416
    gPool8p92_pool92_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0419 : BasePool := (.node gPool8p92_pool92_part_0415
    gPool8p92_pool92_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0420 : BasePool := (.leaf ⟨((5645, 8240, 580),
    (7952, -5611, 2320), (2236, -848, -9715)), 2, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0421 : BasePool := (.leaf ⟨((-7829, -6128, -1120),
    (-4880, 4915, 7220), (-3872, 6196, -6835)), 2, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0422 : BasePool := (.node gPool8p92_pool92_part_0420
    gPool8p92_pool92_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0423 : BasePool := (.leaf ⟨((365, -6520,
    -7580), (-6728, -5771, 4640), (-7396, 4928, -4595)), 2, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0424 : BasePool := (.leaf ⟨((8505, -5166,
    -1038), (-2790, -6087, 7434), (-4470, -6030, -6615)), 0, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0425 : BasePool := (.node gPool8p92_pool92_part_0423
    gPool8p92_pool92_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0426 : BasePool := (.node gPool8p92_pool92_part_0422
    gPool8p92_pool92_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0427 : BasePool := (.node gPool8p92_pool92_part_0419
    gPool8p92_pool92_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0428 : BasePool := (.leaf ⟨((-5145, 5562, -6534), (8370,
    1575, -5250), (-1890, -8166, -5463)), 0, 5, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0429 : BasePool := (.leaf ⟨((-7315, -6820, -280), (6428,
    -7021, 3080), (-2296, 2072, 9515)), 1, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0430 : BasePool := (.node gPool8p92_pool92_part_0428
    gPool8p92_pool92_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0431 : BasePool := (.leaf ⟨((-4091, 3100, -8588), (-6412,
    -7675, 284), (-6500, 5620, 5125)), 1, 2, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0432 : BasePool := (.leaf ⟨((403, 4360, -8996), (-9160,
    -3445, -2080), (-4004, 8320, 3853)), 1, 2, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0433 : BasePool := (.node gPool8p92_pool92_part_0431
    gPool8p92_pool92_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0434 : BasePool := (.node gPool8p92_pool92_part_0430
    gPool8p92_pool92_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0435 : BasePool := (.leaf ⟨((-5051, 6460, -5732), (532,
    -6395, -7676), (-8620, -4180, 2885)), 1, 3,
    8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0436 : BasePool := (.leaf ⟨((6125, -700, 7880), (7868,
    -499,
    -6160), (824, 9968, 245)), 1, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0437 : BasePool := (.node gPool8p92_pool92_part_0435
    gPool8p92_pool92_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0438 : BasePool := (.leaf ⟨((-9019, -3508, 2540), (-4060,
    4805, -7780), (1508, -8044, -5755)), 1, 4, 13,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0439 : BasePool := (.leaf ⟨((-6413, -6416, -4220),
    (-2384,
    -3563, 9040), (-7300, 6800, 755)), 1, 4, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0440 : BasePool := (.node gPool8p92_pool92_part_0438
    gPool8p92_pool92_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0441 : BasePool := (.node gPool8p92_pool92_part_0437
    gPool8p92_pool92_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0442 : BasePool := (.node gPool8p92_pool92_part_0434
    gPool8p92_pool92_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0443 : BasePool := (.node gPool8p92_pool92_part_0427
    gPool8p92_pool92_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0444 : BasePool := (.node gPool8p92_pool92_part_0412
    gPool8p92_pool92_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0445 : BasePool := (.leaf ⟨((-5845, -3160, -7480),
    (-6520,
    -3667,
    6644), (-4840, 8756, 83)), 1, 5, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0446 : BasePool := (.leaf ⟨((6931, -4292, -5800), (-5380,
    2285, -8120),
    (4808, 8744, -725)), 2, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0447 : BasePool := (.node gPool8p92_pool92_part_0445
    gPool8p92_pool92_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0448 : BasePool := (.leaf ⟨((9611, -2152, -1760), (1880,
    365, 9820),
    (-2048, -9764, 755)), 2, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0449 : BasePool := (.leaf ⟨((4973, 164, 8680), (-6236,
    7027,
    3440), (-6040,
    -7120, 3595)), 2, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0450 : BasePool := (.node gPool8p92_pool92_part_0448
    gPool8p92_pool92_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0451 : BasePool := (.node gPool8p92_pool92_part_0447
    gPool8p92_pool92_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0452 : BasePool := (.leaf ⟨((2605, -8660, 4280), (1492,
    -4019,
    -9040), (9544, 2992, 245)), 2, 1, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0453 : BasePool := (.leaf ⟨((7237, -3620, -5884), (-6700,
    -5755,
    -4700), (-1684, 7340, -6587)), 2, 2, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0454 : BasePool := (.node gPool8p92_pool92_part_0452
    gPool8p92_pool92_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0455 : BasePool := (.leaf ⟨((-9019, 2540, 3508), (1508,
    -5755, 8044), (4060, 7780, 4805)), 2, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0456 : BasePool := (.leaf ⟨((9467, 2660, -1844), (-1100,
    8005,
    5900), (3044, -5380, 7867)), 2, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0457 : BasePool := (.node gPool8p92_pool92_part_0455
    gPool8p92_pool92_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0458 : BasePool := (.node gPool8p92_pool92_part_0454
    gPool8p92_pool92_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0459 : BasePool := (.node gPool8p92_pool92_part_0451
    gPool8p92_pool92_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0460 : BasePool := (.leaf ⟨((7301, 6500,
    -2132), (-2132, 5125, 8324), (6500, -5620, 5125)), 2, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0461 : BasePool := (.leaf ⟨((-8051, -4700,
    3632), (5468, -3475, 7624), (-2320, 8120, 5365)), 2, 2, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0462 : BasePool := (.node gPool8p92_pool92_part_0460
    gPool8p92_pool92_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0463 : BasePool := (.leaf ⟨((5125,
    -3380, -7900), (-7844, 1915, -5908), (3508, 9220, -1669)), 2, 3, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0464 : BasePool := (.leaf ⟨((-965,
    8380, -5380), (-2036, 5125, 8348), (9748, 1900, 1211)), 2, 3, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0465 : BasePool := (.node gPool8p92_pool92_part_0463
    gPool8p92_pool92_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0466 : BasePool := (.node gPool8p92_pool92_part_0462
    gPool8p92_pool92_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0467 : BasePool := (.leaf ⟨((3725, -8380, 4000), (8644,
    1555, -4792), (3392, 5240, 7819)), 2, 3, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0468 : BasePool := (.leaf ⟨((-5947, -4204, -6860),
    (-4796,
    -4997, 7220), (-6460, 7580, 955)), 2, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0469 : BasePool := (.node gPool8p92_pool92_part_0467
    gPool8p92_pool92_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0470 : BasePool := (.leaf ⟨((7699, 1768, 6140), (1240,
    -9845, 1280), (6268, -224, -7795)), 2, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0471 : BasePool := (.leaf ⟨((7379, -6472, -1940), (-3160,
    -5845, 7480), (-5972, -4904, -6355)), 2, 4, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0472 : BasePool := (.node gPool8p92_pool92_part_0470
    gPool8p92_pool92_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0473 : BasePool := (.node gPool8p92_pool92_part_0469
    gPool8p92_pool92_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0474 : BasePool := (.node gPool8p92_pool92_part_0466
    gPool8p92_pool92_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0475 : BasePool := (.node gPool8p92_pool92_part_0459
    gPool8p92_pool92_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0476 : BasePool := (.leaf ⟨((4805, 6740, 5620), (4060,
    3973,
    -8236), (-7780, 6236,
    -827)), 2, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0477 : BasePool := (.leaf ⟨((-7955, 6040, -580), (760,
    43,
    -9976), (-6020, -7976, -493)),
    2, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0478 : BasePool := (.node gPool8p92_pool92_part_0476
    gPool8p92_pool92_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0479 : BasePool := (.leaf ⟨((-245, 2992, -9544), (-9040,
    4019, 1492), (4280, 8660, 2605)),
    2, 5, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0480 : BasePool := (.leaf ⟨((8491, 5288, -200), (4280,
    -7085, -5620), (-3112, 4684, -8275)), 3, 1,
    9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0481 : BasePool := (.node gPool8p92_pool92_part_0479
    gPool8p92_pool92_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0482 : BasePool := (.node gPool8p92_pool92_part_0478
    gPool8p92_pool92_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0483 : BasePool := (.leaf ⟨((9589, -2248, -1760), (760,
    7955, -6020), (2752, 5636, 7795)),
    3, 1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0484 : BasePool := (.leaf ⟨((-6773, -640, 7336), (2080,
    9395, 2740), (-7064, 3380, -6227)), 3, 2,
    1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0485 : BasePool := (.node gPool8p92_pool92_part_0483
    gPool8p92_pool92_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0486 : BasePool := (.leaf ⟨((4819, 2540, 8392), (-3308,
    9395, -944), (-8120, -2320, 5365)), 3, 2,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0487 : BasePool := (.leaf ⟨((8051, 4420, 3968), (-3268,
    -2285, 9176), (4960, -8680, -395)), 3, 2, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0488 : BasePool := (.node gPool8p92_pool92_part_0486
    gPool8p92_pool92_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0489 : BasePool := (.node gPool8p92_pool92_part_0485
    gPool8p92_pool92_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0490 : BasePool := (.node gPool8p92_pool92_part_0482
    gPool8p92_pool92_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0491 : BasePool := (.leaf ⟨((5125, 3380, 7900), (7844,
    1915,
    -5908), (-3508, 9220,
    -1669)), 3, 2, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0492 : BasePool := (.leaf ⟨((3947, -1280, 9104), (-6080,
    -7795, 1540), (6896, -6140,
    -3853)), 3, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0493 : BasePool := (.node gPool8p92_pool92_part_0491
    gPool8p92_pool92_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0494 : BasePool := (.leaf ⟨((6971, -3980, 5972), (7172,
    4165, -5596), (-260, 8180,
    5755)), 3, 3, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0495 : BasePool := (.leaf ⟨((5771, -8120, -928), (8072,
    5485, 2204), (-1280, -2020, 9715)),
    3, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0496 : BasePool := (.node gPool8p92_pool92_part_0494
    gPool8p92_pool92_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0497 : BasePool := (.node gPool8p92_pool92_part_0493
    gPool8p92_pool92_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0498 : BasePool := (.leaf ⟨((1709, -8312, 5300), (-9320,
    -3115, -1880), (3212,
    -4616, -8275)), 3, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0499 : BasePool := (.leaf ⟨((4019, -8492, 3440), (4820,
    -1235, -8680), (7792, 5144,
    3595)), 3, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0500 : BasePool := (.node gPool8p92_pool92_part_0498
    gPool8p92_pool92_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0501 : BasePool := (.leaf ⟨((9611, 2152, 1760), (-1880,
    365,
    9820), (2048, -9764,
    755)), 3, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0502 : BasePool := (.leaf ⟨((6355, -340, 7720), (-7148,
    3539, 6040), (-2936, -9352, 2005)),
    3, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0503 : BasePool := (.node gPool8p92_pool92_part_0501
    gPool8p92_pool92_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0504 : BasePool := (.node gPool8p92_pool92_part_0500
    gPool8p92_pool92_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0505 : BasePool := (.node gPool8p92_pool92_part_0497
    gPool8p92_pool92_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0506 : BasePool := (.node gPool8p92_pool92_part_0490
    gPool8p92_pool92_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0507 : BasePool := (.node gPool8p92_pool92_part_0475
    gPool8p92_pool92_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0508 : BasePool := (.node gPool8p92_pool92_part_0444
    gPool8p92_pool92_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0509 : BasePool := (.node gPool8p92_pool92_part_0381
    gPool8p92_pool92_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p92_pool92_part_0510 : BasePool := (.node gPool8p92_pool92_part_0254
    gPool8p92_pool92_part_0509)

/-- Generated certificate root. -/
noncomputable def pool92 : BasePool := gPool8p92_pool92_part_0510

theorem pool92_ok : poolValid 23 29 dirs23 dirs29 pool92 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
