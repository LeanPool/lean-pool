/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p32 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool32` for the quad geo pool6p32 case. -/
noncomputable abbrev gPool6p32_pool32Part0000 : BasePool := (.leaf ⟨((7885, 1634, -1862), (-190,
    -5795, -5890), (-2470, 5662, -5491)), 3, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0001 : BasePool := (.leaf ⟨((-3265, 3080, 6940), (-440,
    7465,
    -3520), (-7580, -1760, -2785)), 2, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0002 : BasePool := (.node gPool6p32_pool32Part0000
    gPool6p32_pool32Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0003 : BasePool := (.leaf ⟨((4225, -6100, 3640), (6700,
    2015, -4400), (2360, 5200, 5975)), 3, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0004 : BasePool := (.leaf ⟨((915, 4410, -6930), (-8190,
    -45,
    -1110), (-630, 6990, 4365)), 0, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0005 : BasePool := (.node gPool6p32_pool32Part0003
    gPool6p32_pool32Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0006 : BasePool := (.node gPool6p32_pool32Part0002
    gPool6p32_pool32Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0007 : BasePool := (.leaf ⟨((1235, -7790, -2470),
    (5054, -1235, 6422), (-6422, -2470, 4579)), 3, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0008 : BasePool := (.leaf ⟨((-6665, -2360, 4280),
    (-680, 7615, 3140), (-4840, 2180, -6335)), 2, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0009 : BasePool := (.node gPool6p32_pool32Part0007
    gPool6p32_pool32Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0010 : BasePool := (.leaf ⟨((3905, -5060, 5240),
    (1340, -5345, -6160), (7160, 3760, -1705)), 3, 0, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0011 : BasePool := (.leaf ⟨((2345, -7040, 3640),
    (-7840, -1505, 2140), (-1160, -4060, -7105)), 4, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0012 : BasePool := (.node gPool6p32_pool32Part0010
    gPool6p32_pool32Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0013 : BasePool := (.node gPool6p32_pool32Part0009
    gPool6p32_pool32Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0014 : BasePool := (.node gPool6p32_pool32Part0006
    gPool6p32_pool32Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0015 : BasePool := (.leaf ⟨((-5139, 2502, 5970), (3702,
    7389, 90), (-5310, 2730, -5715)), 0, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0016 : BasePool := (.leaf ⟨((-1485, -8070, 990), (-4806,
    1683, 6510), (-6558, 594, -4995)), 0, 4, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0017 : BasePool := (.node gPool6p32_pool32Part0015
    gPool6p32_pool32Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0018 : BasePool := (.leaf ⟨((-6751, -3760, 2932), (4768,
    -5345, 4124), (20, 5060, 6535)), 2, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0019 : BasePool := (.leaf ⟨((1633, -7280, -3556), (7840,
    2335, -1180), (2044, -3140, 7367)), 2, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0020 : BasePool := (.node gPool6p32_pool32Part0018
    gPool6p32_pool32Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0021 : BasePool := (.node gPool6p32_pool32Part0017
    gPool6p32_pool32Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0022 : BasePool := (.leaf ⟨((1375, -3788, -7216), (-6700,
    3641, -3188), (4640, 6380, -2465)), 2, 6, 8,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0023 : BasePool := (.leaf ⟨((-2345, 1160, 7840), (7816,
    -1015, 2488), (1312, 8120, -809)), 3, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0024 : BasePool := (.node gPool6p32_pool32Part0022
    gPool6p32_pool32Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0025 : BasePool := (.leaf ⟨((-4927, -6500, 1336), (5660,
    -4985, -3380), (3464, -1100, 7423)), 4, 3, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0026 : BasePool := (.leaf ⟨((4423, 3140, 6236), (-6940,
    2785, 3520), (-764, -7120, 4127)), 4, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0027 : BasePool := (.node gPool6p32_pool32Part0025
    gPool6p32_pool32Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0028 : BasePool := (.node gPool6p32_pool32Part0024
    gPool6p32_pool32Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0029 : BasePool := (.node gPool6p32_pool32Part0021
    gPool6p32_pool32Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0030 : BasePool := (.node gPool6p32_pool32Part0014
    gPool6p32_pool32Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0031 : BasePool := (.leaf ⟨((2465, -4640, -6380), (2320,
    6815, -4060), (7540, -580,
    3335)), 4, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0032 : BasePool := (.leaf ⟨((-6583, -4640, 1856), (-4640,
    6815, 580), (-1856, -580,
    -8033)), 3, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0033 : BasePool := (.node gPool6p32_pool32Part0031
    gPool6p32_pool32Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0034 : BasePool := (.leaf ⟨((-1805, -5510, -5890), (6346,
    2755, -4522), (4978,
    -5510, 3629)), 2, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0035 : BasePool := (.leaf ⟨((-575, -2360, -7900), (-7640,
    -2825, 1400), (-3100, 7400,
    -1985)), 2, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0036 : BasePool := (.node gPool6p32_pool32Part0034
    gPool6p32_pool32Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0037 : BasePool := (.node gPool6p32_pool32Part0033
    gPool6p32_pool32Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0038 : BasePool := (.leaf ⟨((4131, 7158, 90), (1242,
    -819,
    8130), (7050,
    -4050, -1485)), 0, 1, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0039 : BasePool := (.leaf ⟨((2205, -6510, 4590), (-7758,
    -2835, -294), (1806,
    -4230, -6867)), 0, 2, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0040 : BasePool := (.node gPool6p32_pool32Part0038
    gPool6p32_pool32Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0041 : BasePool := (.leaf ⟨((2205, 7290, 3210), (7962,
    -2115, -666), (234,
    3270, -7587)), 0, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0042 : BasePool := (.leaf ⟨((-6093, -3426, 4410), (-3870,
    -2115, -6990), (4026,
    -7218, -45)), 0, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0043 : BasePool := (.node gPool6p32_pool32Part0041
    gPool6p32_pool32Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0044 : BasePool := (.node gPool6p32_pool32Part0040
    gPool6p32_pool32Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0045 : BasePool := (.node gPool6p32_pool32Part0037
    gPool6p32_pool32Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0046 : BasePool := (.leaf ⟨((4509, 6138, 3210), (-5862,
    1341,
    5670), (3690, -5370, 5085)), 0, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0047 : BasePool := (.leaf ⟨((1343, 7976, -1700), (-2024,
    -1343,
    -7900), (-7900, 1700, 1735)), 2, 4, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0048 : BasePool := (.node gPool6p32_pool32Part0046
    gPool6p32_pool32Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0049 : BasePool := (.leaf ⟨((-3041, -7360, 2212), (-5488,
    3745, 4916), (-5380, 340, -6265)), 3, 2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0050 : BasePool := (.leaf ⟨((5825, 5860, -200), (-860,
    575,
    -8200), (-5800, 5800, 1015)), 4, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0051 : BasePool := (.node gPool6p32_pool32Part0049
    gPool6p32_pool32Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0052 : BasePool := (.node gPool6p32_pool32Part0048
    gPool6p32_pool32Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0053 : BasePool := (.leaf ⟨((3415, -3760, 6520),
    (7120, 3935, -1460), (-2440, 6220, 4865)), 3, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0054 : BasePool := (.leaf ⟨((-3123, -5886, 4890),
    (-6990, 45, -4410), (3114, -5802, -4995)), 0, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0055 : BasePool := (.node gPool6p32_pool32Part0053
    gPool6p32_pool32Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0056 : BasePool := (.leaf ⟨((-4985, 5660,
    -3380), (-6500, -4927, 1336), (-1100, 3464, 7423)), 3, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0057 : BasePool := (.leaf ⟨((-2349, 2610,
    -7482), (-7830, 435, 2610), (1218, 7830, 2349)), 0, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0058 : BasePool := (.node gPool6p32_pool32Part0056
    gPool6p32_pool32Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0059 : BasePool := (.node gPool6p32_pool32Part0055
    gPool6p32_pool32Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0060 : BasePool := (.node gPool6p32_pool32Part0052
    gPool6p32_pool32Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0061 : BasePool := (.node gPool6p32_pool32Part0045
    gPool6p32_pool32Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0062 : BasePool := (.node gPool6p32_pool32Part0030
    gPool6p32_pool32Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0063 : BasePool := (.leaf ⟨((6815, -4060, 2320), (-4060,
    -3103, 6496), (-2320, -6496, -4553)), 2, 5, 8,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0064 : BasePool := (.leaf ⟨((-1235, -4750, -6650),
    (-7790,
    2717, -494), (2470, 6194, -4883)), 3, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0065 : BasePool := (.node gPool6p32_pool32Part0063
    gPool6p32_pool32Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0066 : BasePool := (.leaf ⟨((-1235, 7790, 2470), (-4750,
    -2717, 6194), (6650, -494, 4883)), 3, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0067 : BasePool := (.leaf ⟨((-6583, 4640, -1856), (4640,
    6815, 580), (1856, -580, -8033)), 2, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0068 : BasePool := (.node gPool6p32_pool32Part0066
    gPool6p32_pool32Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0069 : BasePool := (.node gPool6p32_pool32Part0065
    gPool6p32_pool32Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0070 : BasePool := (.leaf ⟨((-319, 8120, -1508), (-7192,
    -1015, -3944), (-4060, 1160, 7105)), 2, 3, 11,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0071 : BasePool := (.leaf ⟨((2115, 7830, 1590), (-3870,
    -435, 7290), (6990, -2610, 3555)), 0, 0, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0072 : BasePool := (.node gPool6p32_pool32Part0070
    gPool6p32_pool32Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0073 : BasePool := (.leaf ⟨((-1235, 6422, -5054), (-2470,
    4579, 6422), (7790, 2470, 1235)), 3, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0074 : BasePool := (.leaf ⟨((-855, -4560, -6840), (8208,
    -855, -456), (-456, -6840, 4617)), 0, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0075 : BasePool := (.node gPool6p32_pool32Part0073
    gPool6p32_pool32Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0076 : BasePool := (.node gPool6p32_pool32Part0072
    gPool6p32_pool32Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0077 : BasePool := (.node gPool6p32_pool32Part0069
    gPool6p32_pool32Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0078 : BasePool := (.leaf ⟨((-5235, -4950, 4050), (-4050,
    -1485, -7050), (4950, -6450,
    -1485)), 0, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0079 : BasePool := (.leaf ⟨((-2135, -6440, -4720), (5080,
    -4865, 4340), (-6160, -1780,
    5215)), 2, 0, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0080 : BasePool := (.node gPool6p32_pool32Part0078
    gPool6p32_pool32Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0081 : BasePool := (.leaf ⟨((6185, 4640, 2920), (-4480,
    6815, -1340), (-3160,
    -580, 7615)), 2, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0082 : BasePool := (.leaf ⟨((-7155, -2190, 3510), (-3210,
    -1485, -7470), (2610,
    -7830, 435)), 0, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0083 : BasePool := (.node gPool6p32_pool32Part0081
    gPool6p32_pool32Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0084 : BasePool := (.node gPool6p32_pool32Part0080
    gPool6p32_pool32Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0085 : BasePool := (.leaf ⟨((1805, 7790, -2090), (1406,
    1805, 7942),
    (7942, -2090, -931)), 2, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0086 : BasePool := (.leaf ⟨((-2135, 5080, -6160), (6440,
    4865, 1780), (4720,
    -4340, -5215)), 2, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0087 : BasePool := (.node gPool6p32_pool32Part0085
    gPool6p32_pool32Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0088 : BasePool := (.leaf ⟨((-505, 4460, 6940), (-1340,
    -6905, 4340),
    (8140, -860, 1145)), 2, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0089 : BasePool := (.leaf ⟨((8095, 160, -1660), (-640,
    7895,
    -2360), (1540,
    2440, 7745)), 2, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0090 : BasePool := (.node gPool6p32_pool32Part0088
    gPool6p32_pool32Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0091 : BasePool := (.node gPool6p32_pool32Part0087
    gPool6p32_pool32Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0092 : BasePool := (.node gPool6p32_pool32Part0084
    gPool6p32_pool32Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0093 : BasePool := (.node gPool6p32_pool32Part0077
    gPool6p32_pool32Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0094 : BasePool := (.leaf ⟨((-7735, 2720, -1040),
    (1760, 2015, -7820), (-2320, -7540, -2465)), 2, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0095 : BasePool := (.leaf ⟨((-2349, 6282, 4830),
    (-7482, -99, -3510), (-2610, -5370, 5715)), 0, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0096 : BasePool := (.node gPool6p32_pool32Part0094
    gPool6p32_pool32Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0097 : BasePool := (.leaf ⟨((3555, -6786,
    -3102), (-6990, -1827, -4014), (2610, 4350, -6525)), 0, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0098 : BasePool := (.leaf ⟨((-1345, 8060,
    1240), (8060, 1505, -1040), (-1240, 1040, -8105)), 2, 0, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0099 : BasePool := (.node gPool6p32_pool32Part0097
    gPool6p32_pool32Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0100 : BasePool := (.node gPool6p32_pool32Part0096
    gPool6p32_pool32Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0101 : BasePool := (.leaf ⟨((-3385, 6740, -3380), (6020,
    185, -5660), (-4540, -4780, -4985)), 2, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0102 : BasePool := (.leaf ⟨((-3455, 3860, -6440), (2260,
    7295, 3160), (7160, -440, -4105)), 3, 0, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0103 : BasePool := (.node gPool6p32_pool32Part0101
    gPool6p32_pool32Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0104 : BasePool := (.leaf ⟨((-1985, 3620, -7160), (-4060,
    -6815, -2320), (-6920, 2960, 3415)), 3, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0105 : BasePool := (.leaf ⟨((-6815, 2780, -3760), (-4060,
    -6815, 2320), (-2320, 3760, 6985)), 4, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0106 : BasePool := (.node gPool6p32_pool32Part0104
    gPool6p32_pool32Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0107 : BasePool := (.node gPool6p32_pool32Part0103
    gPool6p32_pool32Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0108 : BasePool := (.node gPool6p32_pool32Part0100
    gPool6p32_pool32Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0109 : BasePool := (.leaf ⟨((2465, -6380, -4640), (7060,
    -385, 4280), (-3520, -5240, 5335)), 4, 0,
    10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0110 : BasePool := (.leaf ⟨((3789, -7098, 1890), (-3402,
    189, 7530), (-6510, -4230, -2835)), 0, 1, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0111 : BasePool := (.node gPool6p32_pool32Part0109
    gPool6p32_pool32Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0112 : BasePool := (.leaf ⟨((2643, 7830, -126), (1674,
    -435,
    8082), (7650, -2610, -1725)), 0, 2, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0113 : BasePool := (.leaf ⟨((-3555, 2610, -6990), (3102,
    -6525, -4014), (-6786, -4350, 1827)), 0, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0114 : BasePool := (.node gPool6p32_pool32Part0112
    gPool6p32_pool32Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0115 : BasePool := (.node gPool6p32_pool32Part0111
    gPool6p32_pool32Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0116 : BasePool := (.leaf ⟨((-5235, -6210, 1530), (3618,
    -1245, 7326), (-5274, 5310, 3507)), 0, 3,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0117 : BasePool := (.leaf ⟨((4509, -3210, 6138), (-3690,
    5085, 5370), (-5862, -5670, 1341)), 0, 3, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0118 : BasePool := (.node gPool6p32_pool32Part0116
    gPool6p32_pool32Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0119 : BasePool := (.leaf ⟨((45, 6990, -4410), (-7218,
    -2115, -3426), (-4026, 3870, 6093)), 0, 3,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0120 : BasePool := (.leaf ⟨((2925, 4350, -6390), (6786,
    1827, 4350), (3702, -6786, -2925)), 0, 4, 2,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0121 : BasePool := (.node gPool6p32_pool32Part0119
    gPool6p32_pool32Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0122 : BasePool := (.node gPool6p32_pool32Part0118
    gPool6p32_pool32Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0123 : BasePool := (.node gPool6p32_pool32Part0115
    gPool6p32_pool32Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0124 : BasePool := (.node gPool6p32_pool32Part0108
    gPool6p32_pool32Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0125 : BasePool := (.node gPool6p32_pool32Part0093
    gPool6p32_pool32Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0126 : BasePool := (.node gPool6p32_pool32Part0062
    gPool6p32_pool32Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0127 : BasePool := (.leaf ⟨((6525, 4950, 1110), (-1914,
    4077,
    -6930), (-4698, 5214, 4365)), 0, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0128 : BasePool := (.leaf ⟨((-5373, 4014, -4830), (-2190,
    -7155,
    -3510), (-5886, -1002, 5715)), 0, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0129 : BasePool := (.node gPool6p32_pool32Part0127
    gPool6p32_pool32Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0130 : BasePool := (.leaf ⟨((-1245, 522, -8154), (-3690,
    -7395, 90), (-7290, 3654, 1347)), 0, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0131 : BasePool := (.leaf ⟨((1485, -4950, 6450), (3210,
    6381,
    4158), (-7470, 1758, 3069)), 0, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0132 : BasePool := (.node gPool6p32_pool32Part0130
    gPool6p32_pool32Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0133 : BasePool := (.node gPool6p32_pool32Part0129
    gPool6p32_pool32Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0134 : BasePool := (.leaf ⟨((2115, 7290, -3270),
    (1590, -3699, -7218), (-7830, 1218, -2349)), 0, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0135 : BasePool := (.leaf ⟨((-2115, -7962, 666),
    (7290, -2205, -3210), (3270, -234, 7587)), 0, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0136 : BasePool := (.node gPool6p32_pool32Part0134
    gPool6p32_pool32Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0137 : BasePool := (.leaf ⟨((-1485, -5634,
    5862), (8130, -963, 1134), (-90, 5970, 5715)), 0, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0138 : BasePool := (.leaf ⟨((5345, 5060, 3760),
    (-1340, -3905, 7160), (6160, -5240, -1705)), 2, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0139 : BasePool := (.node gPool6p32_pool32Part0137
    gPool6p32_pool32Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0140 : BasePool := (.node gPool6p32_pool32Part0136
    gPool6p32_pool32Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0141 : BasePool := (.node gPool6p32_pool32Part0133
    gPool6p32_pool32Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0142 : BasePool := (.leaf ⟨((1495, -5440, 6040), (-4960,
    4255, 5060), (-6440, -4540, -2495)), 3, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0143 : BasePool := (.leaf ⟨((6335, -4280, 3140), (-4840,
    -6665, 680), (2180, -2360, -7615)), 3, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0144 : BasePool := (.node gPool6p32_pool32Part0142
    gPool6p32_pool32Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0145 : BasePool := (.leaf ⟨((6185, -4640, -2920), (4480,
    6815, -1340), (3160, -580, 7615)), 3, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0146 : BasePool := (.leaf ⟨((2825, -7400, 2360), (1400,
    -1985, -7900), (7640, 3100, 575)), 3, 0, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0147 : BasePool := (.node gPool6p32_pool32Part0145
    gPool6p32_pool32Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0148 : BasePool := (.node gPool6p32_pool32Part0144
    gPool6p32_pool32Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0149 : BasePool := (.leaf ⟨((3905, -5240, -5060), (-7160,
    -1705, -3760), (1340, 6160, -5345)), 4, 0, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0150 : BasePool := (.leaf ⟨((3, 8154, 1350), (7830, -435,
    2610), (2646, 1278, -7725)), 0, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0151 : BasePool := (.node gPool6p32_pool32Part0149
    gPool6p32_pool32Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0152 : BasePool := (.leaf ⟨((-3507, -7326, -1530), (5310,
    -1245, -6210), (5274, -3618, 5235)), 0, 1, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0153 : BasePool := (.leaf ⟨((6867, -294, 4590), (-4230,
    2835, 6510), (-1806, -7758, 2205)), 0, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0154 : BasePool := (.node gPool6p32_pool32Part0152
    gPool6p32_pool32Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0155 : BasePool := (.node gPool6p32_pool32Part0151
    gPool6p32_pool32Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0156 : BasePool := (.node gPool6p32_pool32Part0148
    gPool6p32_pool32Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0157 : BasePool := (.node gPool6p32_pool32Part0141
    gPool6p32_pool32Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0158 : BasePool := (.leaf ⟨((-5373, 5886, -2190), (4830,
    5715, 3510), (4014, 1002,
    -7155)), 0, 1, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0159 : BasePool := (.leaf ⟨((3459, -738, 7470), (7038,
    -2541, -3510), (2610, 7830, -435)),
    0, 1, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0160 : BasePool := (.node gPool6p32_pool32Part0158
    gPool6p32_pool32Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0161 : BasePool := (.leaf ⟨((7347, 846, 3690), (990,
    -8205,
    -90), (3654, 522, -7395)), 0,
    1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0162 : BasePool := (.leaf ⟨((2205, -3210, 7290), (-7578,
    1485, 2946), (-2454, -7470, -2547)), 0, 2, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0163 : BasePool := (.node gPool6p32_pool32Part0161
    gPool6p32_pool32Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0164 : BasePool := (.node gPool6p32_pool32Part0160
    gPool6p32_pool32Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0165 : BasePool := (.leaf ⟨((2643, -7830, 126), (-1674,
    -435, 8082), (-7650, -2610, -1725)),
    0, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0166 : BasePool := (.leaf ⟨((-3123, 6990, 3114), (5886,
    45,
    5802), (4890, 4410, -4995)), 0, 3, 9,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0167 : BasePool := (.node gPool6p32_pool32Part0165
    gPool6p32_pool32Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0168 : BasePool := (.leaf ⟨((45, -6990, -4410), (7218,
    -2115, 3426), (-4026, -3870, 6093)), 0, 3,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0169 : BasePool := (.leaf ⟨((2835, 7290, 2670), (7158,
    -3555, 2106), (3006, 1590, -7533)), 0, 3, 14,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0170 : BasePool := (.node gPool6p32_pool32Part0168
    gPool6p32_pool32Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0171 : BasePool := (.node gPool6p32_pool32Part0167
    gPool6p32_pool32Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0172 : BasePool := (.node gPool6p32_pool32Part0164
    gPool6p32_pool32Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0173 : BasePool := (.leaf ⟨((-4563, -2190, 6534), (6066,
    -4995, 2562), (3270, 6210,
    4365)), 0, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0174 : BasePool := (.leaf ⟨((5085, 5370, -3690), (5670,
    -1341, 5862), (3210, -6138,
    -4509)), 0, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0175 : BasePool := (.node gPool6p32_pool32Part0173
    gPool6p32_pool32Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0176 : BasePool := (.leaf ⟨((5715, 3510, 4830), (5370,
    -99,
    -6282), (-2610, 7482,
    -2349)), 0, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0177 : BasePool := (.leaf ⟨((3555, -5646, -4878), (-2610,
    -6003, 5046), (-6990, -630,
    -4365)), 0, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0178 : BasePool := (.node gPool6p32_pool32Part0176
    gPool6p32_pool32Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0179 : BasePool := (.node gPool6p32_pool32Part0175
    gPool6p32_pool32Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0180 : BasePool := (.leaf ⟨((45, 2946, -7722), (8190,
    -1053,
    -354),
    (-1110, -7650, -2925)), 0, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0181 : BasePool := (.leaf ⟨((2115, -7290, 3270), (-1590,
    -3699, -7218),
    (7830, 1218, -2349)), 0, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0182 : BasePool := (.node gPool6p32_pool32Part0180
    gPool6p32_pool32Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0183 : BasePool := (.leaf ⟨((-4995, 6462, -1266), (6510,
    5085, 270),
    (990, -834, -8163)), 0, 6, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0184 : BasePool := (.leaf ⟨((3885, 5994, 4158), (5670,
    483,
    -5994), (-4590,
    5670, -3885)), 0, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0185 : BasePool := (.node gPool6p32_pool32Part0183
    gPool6p32_pool32Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0186 : BasePool := (.node gPool6p32_pool32Part0182
    gPool6p32_pool32Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0187 : BasePool := (.node gPool6p32_pool32Part0179
    gPool6p32_pool32Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0188 : BasePool := (.node gPool6p32_pool32Part0172
    gPool6p32_pool32Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0189 : BasePool := (.node gPool6p32_pool32Part0157
    gPool6p32_pool32Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0190 : BasePool := (.leaf ⟨((-2115, 7962,
    -666), (-7290, -2205, -3210), (-3270, -234, 7587)), 0, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0191 : BasePool := (.leaf ⟨((3415, 7120,
    -2440), (-7472, 3529, -160), (904, 2272, 7895)), 2, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0192 : BasePool := (.node gPool6p32_pool32Part0190
    gPool6p32_pool32Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0193 : BasePool := (.leaf ⟨((-7775, 2800,
    140), (1792, 5281, -6100), (-2156, -5708, -5575)), 2, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0194 : BasePool := (.leaf ⟨((-2887, 3884, 6700),
    (-7316, -3713, -1000), (2540, -6280, 4735)), 2, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0195 : BasePool := (.node gPool6p32_pool32Part0193
    gPool6p32_pool32Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0196 : BasePool := (.node gPool6p32_pool32Part0192
    gPool6p32_pool32Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0197 : BasePool := (.leaf ⟨((-4345,
    -4060, 5740), (196, -6815, -4672), (7028, -2320, 3679)), 2, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0198 : BasePool := (.leaf ⟨((-7105, 1160,
    4060), (3896, 4865, 5428), (-1628, 6580, -4729)), 2, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0199 : BasePool := (.node gPool6p32_pool32Part0197
    gPool6p32_pool32Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0200 : BasePool := (.leaf ⟨((-287, -5660,
    -6016), (-8260, 185, 220), (-16, 6020, -5663)), 2, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0201 : BasePool := (.leaf ⟨((-6943, 1760, -4124),
    (-3440, 2785, 6980), (2876, 7580, -1607)), 2, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0202 : BasePool := (.node gPool6p32_pool32Part0200
    gPool6p32_pool32Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0203 : BasePool := (.node gPool6p32_pool32Part0199
    gPool6p32_pool32Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0204 : BasePool := (.node gPool6p32_pool32Part0196
    gPool6p32_pool32Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0205 : BasePool := (.leaf ⟨((-4831, -2320, 6292), (5792,
    2465, 5356), (-3380, 7540, 185)), 2, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0206 : BasePool := (.leaf ⟨((-6689, 4780, 848), (-4852,
    -6535, -1436), (-160, -1660, 8095)), 2, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0207 : BasePool := (.node gPool6p32_pool32Part0205
    gPool6p32_pool32Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0208 : BasePool := (.leaf ⟨((-1849, 5732, -5660), (5060,
    5345, 3760), (6268, -2624, -4705)), 2, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0209 : BasePool := (.leaf ⟨((7945, -1160, -1960), (-248,
    -7511, 3440), (-2264, -3248, -7255)), 2, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0210 : BasePool := (.node gPool6p32_pool32Part0208
    gPool6p32_pool32Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0211 : BasePool := (.node gPool6p32_pool32Part0207
    gPool6p32_pool32Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0212 : BasePool := (.leaf ⟨((-4831, 5708, 3520), (4460,
    -505, 6940), (5008, 5956, -2785)), 2, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0213 : BasePool := (.leaf ⟨((-3335, 7540, -580), (4780,
    2593, 6224), (5860, 2176, -5407)), 2, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0214 : BasePool := (.node gPool6p32_pool32Part0212
    gPool6p32_pool32Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0215 : BasePool := (.leaf ⟨((2695, 3364, 7052), (-3740,
    7105, -1960), (-6860, -2552, 3839)), 2, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0216 : BasePool := (.leaf ⟨((-2425, 7868, 724), (-7900,
    -2401, -368), (-140, -800, 8225)), 2, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0217 : BasePool := (.node gPool6p32_pool32Part0215
    gPool6p32_pool32Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0218 : BasePool := (.node gPool6p32_pool32Part0214
    gPool6p32_pool32Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0219 : BasePool := (.node gPool6p32_pool32Part0211
    gPool6p32_pool32Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0220 : BasePool := (.node gPool6p32_pool32Part0204
    gPool6p32_pool32Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0221 : BasePool := (.leaf ⟨((2465, 4640, -6380), (7760,
    -223, 2836), (1420, -6836, -4423)),
    2, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0222 : BasePool := (.leaf ⟨((-4985, -3380, 5660), (-1100,
    7423, 3464), (-6500, 1336, -4927)), 2, 5,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0223 : BasePool := (.node gPool6p32_pool32Part0221
    gPool6p32_pool32Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0224 : BasePool := (.leaf ⟨((-7895, 2272, -904), (-160,
    -3529, -7472), (-2440, -7120, 3415)), 2,
    5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0225 : BasePool := (.leaf ⟨((1375, 7732, 2576), (-3500,
    -1799, 7268), (7360, -2300, 2975)), 2, 5, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0226 : BasePool := (.node gPool6p32_pool32Part0224
    gPool6p32_pool32Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0227 : BasePool := (.node gPool6p32_pool32Part0223
    gPool6p32_pool32Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0228 : BasePool := (.leaf ⟨((-5945, -3332, 4676), (4060,
    -7199, 32), (4060, 2320, 6815)), 2,
    6, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0229 : BasePool := (.leaf ⟨((-2825, 6328, -4504), (1400,
    5129, 6328), (7640, 1400, -2825)), 2, 6, 11,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0230 : BasePool := (.node gPool6p32_pool32Part0228
    gPool6p32_pool32Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0231 : BasePool := (.leaf ⟨((-6905, -3548, -2836), (3940,
    -2111, -6952), (2260, -7160, 3455)), 2, 6,
    11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0232 : BasePool := (.leaf ⟨((7585, -2444, 2192), (-2540,
    -7865, 20), (2080, -692, -7969)), 2, 6, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0233 : BasePool := (.node gPool6p32_pool32Part0231
    gPool6p32_pool32Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0234 : BasePool := (.node gPool6p32_pool32Part0230
    gPool6p32_pool32Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0235 : BasePool := (.node gPool6p32_pool32Part0227
    gPool6p32_pool32Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0236 : BasePool := (.leaf ⟨((2335, -7840, 1180), (976,
    1505,
    8068), (-7868, -2140,
    1351)), 3, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0237 : BasePool := (.leaf ⟨((3935, 5440, 4820), (7024,
    -4255, -932), (1868, 4540, -6649)),
    3, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0238 : BasePool := (.node gPool6p32_pool32Part0236
    gPool6p32_pool32Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0239 : BasePool := (.leaf ⟨((4417, 6680, 2044), (-5960,
    4865, -3020), (-3644, 140, 7417)),
    3, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0240 : BasePool := (.leaf ⟨((-1247, -5104, -6380), (704,
    -6497, 5060), (-8140, 220, 1415)), 3, 4,
    2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0241 : BasePool := (.node gPool6p32_pool32Part0239
    gPool6p32_pool32Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0242 : BasePool := (.node gPool6p32_pool32Part0238
    gPool6p32_pool32Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0243 : BasePool := (.leaf ⟨((-6751, 4768, 20), (3760,
    5345,
    -5060), (-2932, -4124,
    -6535)), 3, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0244 : BasePool := (.leaf ⟨((3415, -7120, 2440), (2960,
    -1193, -7624), (6920, 4024,
    2057)), 3, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0245 : BasePool := (.node gPool6p32_pool32Part0243
    gPool6p32_pool32Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0246 : BasePool := (.leaf ⟨((4735, 6548, -1736), (-3220,
    4039, 6452), (5960, -3020,
    4865)), 3, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0247 : BasePool := (.leaf ⟨((-6335, 2180, 4840), (1540,
    -6457, 4924), (5080, 4676, 4543)),
    3, 5, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0248 : BasePool := (.node gPool6p32_pool32Part0246
    gPool6p32_pool32Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0249 : BasePool := (.node gPool6p32_pool32Part0245
    gPool6p32_pool32Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0250 : BasePool := (.node gPool6p32_pool32Part0242
    gPool6p32_pool32Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0251 : BasePool := (.node gPool6p32_pool32Part0235
    gPool6p32_pool32Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0252 : BasePool := (.node gPool6p32_pool32Part0220
    gPool6p32_pool32Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0253 : BasePool := (.node gPool6p32_pool32Part0189
    gPool6p32_pool32Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0254 : BasePool := (.node gPool6p32_pool32Part0126
    gPool6p32_pool32Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0255 : BasePool := (.leaf ⟨((-6185, -5464,
    448), (3160, -4105, -6440), (4480, -4648, 5161)), 3, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0256 : BasePool := (.leaf ⟨((2015, 7540, 2720),
    (6100, 377, -5564), (-5200, 3364, -5473)), 3, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0257 : BasePool := (.node gPool6p32_pool32Part0255
    gPool6p32_pool32Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0258 : BasePool := (.leaf ⟨((5855, 5824, 332),
    (-1040, 1505, -8060), (-5740, 5668, 1799)), 3, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0259 : BasePool := (.leaf ⟨((2815, -7540, -1880),
    (5260, 377, 6364), (-5720, -3364, 4927)), 3, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0260 : BasePool := (.node gPool6p32_pool32Part0258
    gPool6p32_pool32Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0261 : BasePool := (.node gPool6p32_pool32Part0257
    gPool6p32_pool32Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0262 : BasePool := (.leaf ⟨((-5945, 3332,
    -4676), (-4060, -7199, 32), (-4060, 2320, 6815)), 3, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0263 : BasePool := (.leaf ⟨((1495, -6040, -5440),
    (-7832, -2551, 680), (-2176, 5032, -6185)), 4, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0264 : BasePool := (.node gPool6p32_pool32Part0262
    gPool6p32_pool32Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0265 : BasePool := (.leaf ⟨((-3839, 5048, 5300),
    (5480, -1985, 5860), (4852, 6236, -2425)), 4, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0266 : BasePool := (.leaf ⟨((2873, 5764, -5180), (-2236,
    -4673, -6440), (-7420, 3640, -65)), 4, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0267 : BasePool := (.node gPool6p32_pool32Part0265
    gPool6p32_pool32Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0268 : BasePool := (.node gPool6p32_pool32Part0264
    gPool6p32_pool32Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0269 : BasePool := (.node gPool6p32_pool32Part0261
    gPool6p32_pool32Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0270 : BasePool := (.leaf ⟨((-2825,
    7640, 1400), (-7336, -2135, -3152), (-2552, -2320, 7511)), 4, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0271 : BasePool := (.leaf ⟨((5033, 3160,
    -5744), (-1960, -6185, -5120), (-6256, 4480, -3017)), 4, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0272 : BasePool := (.node gPool6p32_pool32Part0270
    gPool6p32_pool32Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0273 : BasePool := (.leaf ⟨((-2681,
    7340, -2692), (-6092, -3745, -4144), (-4900, 640, 6625)), 4, 3, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0274 : BasePool := (.leaf ⟨((3265,
    -6940, 3080), (4196, -1145, -7028), (6328, 4340, 3071)), 4, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0275 : BasePool := (.node gPool6p32_pool32Part0273
    gPool6p32_pool32Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0276 : BasePool := (.node gPool6p32_pool32Part0272
    gPool6p32_pool32Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0277 : BasePool := (.leaf ⟨((7223, 3520, 1936), (-3520,
    7465, -440), (-1936, -440, 8023)), 4, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0278 : BasePool := (.leaf ⟨((-8095, 160, 1660), (-1616,
    -2785, -7612), (412, -7780, 2759)), 4, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0279 : BasePool := (.node gPool6p32_pool32Part0277
    gPool6p32_pool32Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0280 : BasePool := (.leaf ⟨((-575, -5800, -5860), (5608,
    4031, -4540), (6044, -4292, 3655)), 4, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0281 : BasePool := (.leaf ⟨((8225, -800, -140), (368,
    2401,
    7900), (-724, -7868, 2425)), 4, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0282 : BasePool := (.node gPool6p32_pool32Part0280
    gPool6p32_pool32Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0283 : BasePool := (.node gPool6p32_pool32Part0279
    gPool6p32_pool32Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0284 : BasePool := (.node gPool6p32_pool32Part0276
    gPool6p32_pool32Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0285 : BasePool := (.node gPool6p32_pool32Part0269
    gPool6p32_pool32Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0286 : BasePool := (.leaf ⟨((4423, 6836, -1420), (2836,
    -223, 7760), (6380, -4640, -2465)), 4, 4,
    1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0287 : BasePool := (.leaf ⟨((8263, 116, 140), (-116,
    -1537,
    8120), (140, -8120, -1535)), 4, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0288 : BasePool := (.node gPool6p32_pool32Part0286
    gPool6p32_pool32Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0289 : BasePool := (.leaf ⟨((-1033, -56, 8200), (-1144,
    -8183, -200), (8120, -1160, 1015)), 4, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0290 : BasePool := (.leaf ⟨((-2015, 7820, 1760), (-2348,
    -2311, 7580), (7664, 1348, 2785)), 4, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0291 : BasePool := (.node gPool6p32_pool32Part0289
    gPool6p32_pool32Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0292 : BasePool := (.node gPool6p32_pool32Part0288
    gPool6p32_pool32Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0293 : BasePool := (.leaf ⟨((-3487, 7216, 2020), (-5216,
    -3937, 5060), (5380, 860, 6215)), 4, 4,
    18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0294 : BasePool := (.leaf ⟨((-3335, 6380, -4060), (-308,
    4319, 7040), (7556, 2992, -1505)), 4, 4, 18,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0295 : BasePool := (.node gPool6p32_pool32Part0293
    gPool6p32_pool32Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0296 : BasePool := (.leaf ⟨((-1015, -200, 8200), (1160,
    -8183, -56), (8120, 1144, 1033)), 4, 6, 5,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0297 : BasePool := (.leaf ⟨((3385, -3364, -6748), (4540,
    6815, -1120), (6020, -3248, 4639)), 4, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0298 : BasePool := (.node gPool6p32_pool32Part0296
    gPool6p32_pool32Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0299 : BasePool := (.node gPool6p32_pool32Part0295
    gPool6p32_pool32Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0300 : BasePool := (.node gPool6p32_pool32Part0292
    gPool6p32_pool32Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0301 : BasePool := (.leaf ⟨((1865, -3440, -7280), (7280,
    3913, 16), (3440, -6416, 3913)), 4,
    6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0302 : BasePool := (.leaf ⟨((3265, -6628, 3704), (7580,
    3079, -1172), (-440, 3860, 7295)), 4, 6, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0303 : BasePool := (.node gPool6p32_pool32Part0301
    gPool6p32_pool32Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0304 : BasePool := (.leaf ⟨((1985, 5860, -5480), (-3100,
    5767, 5044), (7400, 844, 3583)), 4, 6, 10,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0305 : BasePool := (.leaf ⟨((185, -8060, -1820), (8060,
    577,
    -1736), (1820, -1736, 7873)), 4, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0306 : BasePool := (.node gPool6p32_pool32Part0304
    gPool6p32_pool32Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0307 : BasePool := (.node gPool6p32_pool32Part0303
    gPool6p32_pool32Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0308 : BasePool := (.leaf ⟨((1015, -5800, -5800), (5080,
    5033, -4144), (6440, -3056, 4183)), 4, 6,
    12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0309 : BasePool := (.leaf ⟨((-3265, -7400, -1700), (440,
    1663, -8084), (7580, -3284, -263)), 4, 6, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0310 : BasePool := (.node gPool6p32_pool32Part0308
    gPool6p32_pool32Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0311 : BasePool := (.leaf ⟨((-1985, -7900, 1400), (7780,
    -1543, 2324), (-1960, 1876, 7807)), 4, 6,
    18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0312 : BasePool := (.leaf ⟨((-7105, -1160, 4060), (-2552,
    7511, -2320), (-3364, -3248, -6815)), 4, 4, 7,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0313 : BasePool := (.node gPool6p32_pool32Part0311
    gPool6p32_pool32Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0314 : BasePool := (.node gPool6p32_pool32Part0310
    gPool6p32_pool32Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0315 : BasePool := (.node gPool6p32_pool32Part0307
    gPool6p32_pool32Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0316 : BasePool := (.node gPool6p32_pool32Part0300
    gPool6p32_pool32Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0317 : BasePool := (.node gPool6p32_pool32Part0285
    gPool6p32_pool32Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0318 : BasePool := (.leaf ⟨((-2615, 1120, 7760), (4640,
    6815, 580),
    (-6320, 4540, -2785)), 2, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0319 : BasePool := (.leaf ⟨((2975, -7360, -2300), (7360,
    1975, 3200),
    (-2300, -3200, 7265)), 2, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0320 : BasePool := (.node gPool6p32_pool32Part0318
    gPool6p32_pool32Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0321 : BasePool := (.leaf ⟨((-3265, 6940, -3080), (-7580,
    -2785,
    1760), (440, 3520, 7465)), 4, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0322 : BasePool := (.leaf ⟨((-1505, -4060, 7040), (2140,
    -7105, -3640),
    (7840, 1160, 2345)), 4, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0323 : BasePool := (.node gPool6p32_pool32Part0321
    gPool6p32_pool32Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0324 : BasePool := (.node gPool6p32_pool32Part0320
    gPool6p32_pool32Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0325 : BasePool := (.leaf ⟨((-3265, 440, -7580), (3080,
    -7465,
    -1760), (-6940, -3520, 2785)), 2, 0, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0326 : BasePool := (.leaf ⟨((1015, -5800, 5800), (-200,
    5825, 5860),
    (-8200, -860, 575)), 3, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0327 : BasePool := (.node gPool6p32_pool32Part0325
    gPool6p32_pool32Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0328 : BasePool := (.leaf ⟨((6335, 5080, -1540), (-1160,
    -1015,
    -8120), (-5180, 6440, -65)), 3, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0329 : BasePool := (.leaf ⟨((4995, -6210, -2190), (2562,
    4365,
    -6534), (6066, 3270, 4563)), 0, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0330 : BasePool := (.node gPool6p32_pool32Part0328
    gPool6p32_pool32Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0331 : BasePool := (.node gPool6p32_pool32Part0327
    gPool6p32_pool32Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0332 : BasePool := (.node gPool6p32_pool32Part0324
    gPool6p32_pool32Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0333 : BasePool := (.leaf ⟨((-3213, 1134,
    -7530), (-1650, 7875, 1890), (7434, 2238, -2835)), 0, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0334 : BasePool := (.leaf ⟨((6045, -3510, -4410),
    (-1674, -7293, 3510), (-5382, -1674, -6045)), 0, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0335 : BasePool := (.node gPool6p32_pool32Part0333
    gPool6p32_pool32Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0336 : BasePool := (.leaf ⟨((915, 5418,
    -6174), (-4410, 5565, 4230), (6930, 2826, 3507)), 0, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0337 : BasePool := (.leaf ⟨((6525, -2082, 4626),
    (2610, -5085, -5970), (4350, 6174, -3357)), 0, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0338 : BasePool := (.node gPool6p32_pool32Part0336
    gPool6p32_pool32Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0339 : BasePool := (.node gPool6p32_pool32Part0335
    gPool6p32_pool32Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0340 : BasePool := (.leaf ⟨((6525,
    2082, -4626), (-2610, -5085, -5970), (-4350, 6174, -3357)), 0, 6, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0341 : BasePool := (.leaf ⟨((-2115,
    1758, -7794), (-5310, 5715, 2730), (5970, 5706, -333)), 0, 6, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0342 : BasePool := (.node gPool6p32_pool32Part0340
    gPool6p32_pool32Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0343 : BasePool := (.leaf ⟨((8159,
    140, 1312), (-812, -5945, 5684), (1040, -5740, -5855)), 2, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0344 : BasePool := (.leaf ⟨((5113, -5684,
    3140), (-3916, -5887, -4280), (5180, 1160, -6335)), 2, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0345 : BasePool := (.node gPool6p32_pool32Part0343
    gPool6p32_pool32Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0346 : BasePool := (.node gPool6p32_pool32Part0342
    gPool6p32_pool32Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0347 : BasePool := (.node gPool6p32_pool32Part0339
    gPool6p32_pool32Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0348 : BasePool := (.node gPool6p32_pool32Part0332
    gPool6p32_pool32Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0349 : BasePool := (.leaf ⟨((-2015, -8000, 500), (-4400,
    673, -6964), (6700, -1964, -4423)), 2, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0350 : BasePool := (.leaf ⟨((-575, -8156, 1208), (-860,
    -1145, -8140), (8200, -692, -769)), 2, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0351 : BasePool := (.node gPool6p32_pool32Part0349
    gPool6p32_pool32Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0352 : BasePool := (.leaf ⟨((-7615, -680, -3140), (328,
    7871, -2500), (3196, -2428, -7225)), 4, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0353 : BasePool := (.leaf ⟨((-5953, -2696, -5060), (5704,
    -2047, -5620), (580, -7540, 3335)), 4, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0354 : BasePool := (.node gPool6p32_pool32Part0352
    gPool6p32_pool32Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0355 : BasePool := (.node gPool6p32_pool32Part0351
    gPool6p32_pool32Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0356 : BasePool := (.leaf ⟨((4865, 2956, 5992), (-5260,
    6265, 1180), (-4120, -4508, 5569)), 4, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0357 : BasePool := (.leaf ⟨((-2755, 7714, -1102), (7790,
    2755, -190), (190, -1102, -8189)), 3, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0358 : BasePool := (.node gPool6p32_pool32Part0356
    gPool6p32_pool32Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0359 : BasePool := (.leaf ⟨((-4735, 6700, -1000), (3500,
    1375, -7360), (-5800, -4640, -3625)), 3, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0360 : BasePool := (.leaf ⟨((-7155, 3510, 2190), (4134,
    6237, 3510), (-162, 4134, -7155)), 0, 1, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0361 : BasePool := (.node gPool6p32_pool32Part0359
    gPool6p32_pool32Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0362 : BasePool := (.node gPool6p32_pool32Part0358
    gPool6p32_pool32Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0363 : BasePool := (.node gPool6p32_pool32Part0355
    gPool6p32_pool32Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0364 : BasePool := (.leaf ⟨((575, 6044, 5608), (-5860,
    -3655, 4540), (5800, -4292, 4031)),
    2, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0365 : BasePool := (.leaf ⟨((6881, 592, -4540), (800,
    -8225,
    140), (-4508, -556, -6905)), 3, 4, 1,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0366 : BasePool := (.node gPool6p32_pool32Part0364
    gPool6p32_pool32Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0367 : BasePool := (.leaf ⟨((-5887, 5684, -1160), (-116,
    1537, 8120), (5800, 5800, -1015)), 2, 1, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0368 : BasePool := (.leaf ⟨((1015, -5800, 5800), (-8120,
    -1537, -116), (1160, -5684, -5887)), 3, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0369 : BasePool := (.node gPool6p32_pool32Part0367
    gPool6p32_pool32Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0370 : BasePool := (.node gPool6p32_pool32Part0366
    gPool6p32_pool32Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0371 : BasePool := (.leaf ⟨((-1235, 4750, 6650), (7790,
    2717, -494), (-2470, 6194, -4883)), 2, 5,
    0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0372 : BasePool := (.leaf ⟨((7315, 3230, -2090), (-1102,
    6061, 5510), (3686, -4598, 5795)), 3, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0373 : BasePool := (.node gPool6p32_pool32Part0371
    gPool6p32_pool32Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0374 : BasePool := (.leaf ⟨((6003, 4350, -3654), (-5046,
    6525, -522), (2610, 2610, 7395)), 0, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0375 : BasePool := (.leaf ⟨((5191, 4060, 4988), (812,
    5945,
    -5684), (-6380, 4060, 3335)), 2, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0376 : BasePool := (.node gPool6p32_pool32Part0374
    gPool6p32_pool32Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0377 : BasePool := (.node gPool6p32_pool32Part0373
    gPool6p32_pool32Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0378 : BasePool := (.node gPool6p32_pool32Part0370
    gPool6p32_pool32Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0379 : BasePool := (.node gPool6p32_pool32Part0363
    gPool6p32_pool32Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0380 : BasePool := (.node gPool6p32_pool32Part0348
    gPool6p32_pool32Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0381 : BasePool := (.node gPool6p32_pool32Part0317
    gPool6p32_pool32Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0382 : BasePool := (.leaf ⟨((1725, -2610, 7650), (-4950,
    -6525, -1110),
    (6390, -4350, -2925)), 0, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0383 : BasePool := (.leaf ⟨((2465, 4640, -6380), (6880,
    -4535, -640),
    (-3860, -5120, -5215)), 2, 0, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0384 : BasePool := (.node gPool6p32_pool32Part0382
    gPool6p32_pool32Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0385 : BasePool := (.leaf ⟨((-1975, -8000, -640), (-8000,
    2015,
    -500), (640, 500, -8225)), 3, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0386 : BasePool := (.leaf ⟨((-2755, -1102, 7714), (-7790,
    589, -2698),
    (-190, -8170, -1235)), 2, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0387 : BasePool := (.node gPool6p32_pool32Part0385
    gPool6p32_pool32Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0388 : BasePool := (.node gPool6p32_pool32Part0384
    gPool6p32_pool32Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0389 : BasePool := (.leaf ⟨((-2465, -1040, 7820), (2320,
    7735, 1760), (-7540, 2720, -2015)), 2, 0, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0390 : BasePool := (.leaf ⟨((-4865, 1460, 6520), (6220,
    3935,
    3760), (-2440, 7120, -3415)), 3, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0391 : BasePool := (.node gPool6p32_pool32Part0389
    gPool6p32_pool32Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0392 : BasePool := (.leaf ⟨((-4365, -3690, -5970),
    (-6342,
    5085, 1494), (3006, 5370, -5517)), 0, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0393 : BasePool := (.leaf ⟨((2835, 4890, 6030), (522,
    -6525,
    5046), (7746, -1350, -2547)), 0, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0394 : BasePool := (.node gPool6p32_pool32Part0392
    gPool6p32_pool32Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0395 : BasePool := (.node gPool6p32_pool32Part0391
    gPool6p32_pool32Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0396 : BasePool := (.node gPool6p32_pool32Part0388
    gPool6p32_pool32Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0397 : BasePool := (.leaf ⟨((-99, 7482,
    -3510), (-6282, -2349, -4830), (-5370, 2610, 5715)), 0, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0398 : BasePool := (.leaf ⟨((-5085, -5370,
    3690), (-1494, 5517, 5970), (-6342, 3006, -4365)), 0, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0399 : BasePool := (.node gPool6p32_pool32Part0397
    gPool6p32_pool32Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0400 : BasePool := (.leaf ⟨((2925, -4350,
    -6390), (-5454, -6003, 1590), (-5478, 3654, -4995)), 0, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0401 : BasePool := (.leaf ⟨((7965, 1590, 1530),
    (1530, -8109, 462), (1590, -162, -8109)), 0, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0402 : BasePool := (.node gPool6p32_pool32Part0400
    gPool6p32_pool32Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0403 : BasePool := (.node gPool6p32_pool32Part0399
    gPool6p32_pool32Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0404 : BasePool := (.leaf ⟨((-4703,
    -4304, -5260), (6304, -5153, -1420), (-2540, -4820, 6215)), 2, 1, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0405 : BasePool := (.leaf ⟨((-3871,
    -7228, -1040), (1820, 185, -8060), (7072, -4004, 1505)), 2, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0406 : BasePool := (.node gPool6p32_pool32Part0404
    gPool6p32_pool32Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0407 : BasePool := (.leaf ⟨((-4001,
    -1268, -7120), (-20, -8135, 1460), (-7232, 724, 3935)), 2, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0408 : BasePool := (.leaf ⟨((6881, 4508,
    -800), (4540, -6905, 140), (-592, -556, -8225)), 2, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0409 : BasePool := (.node gPool6p32_pool32Part0407
    gPool6p32_pool32Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0410 : BasePool := (.node gPool6p32_pool32Part0406
    gPool6p32_pool32Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0411 : BasePool := (.node gPool6p32_pool32Part0403
    gPool6p32_pool32Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0412 : BasePool := (.node gPool6p32_pool32Part0396
    gPool6p32_pool32Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0413 : BasePool := (.leaf ⟨((-1145, -8156, 692), (-860,
    -575, -8200), (8140, -1208, -769)), 2, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0414 : BasePool := (.leaf ⟨((-4985, -5156, -4108),
    (-5860,
    5825, -200), (3020, 2792, -7169)), 2, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0415 : BasePool := (.node gPool6p32_pool32Part0413
    gPool6p32_pool32Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0416 : BasePool := (.leaf ⟨((-7337, -3784, 400), (-3016,
    6313, 4400), (-2320, 3760, -6985)), 3, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0417 : BasePool := (.leaf ⟨((-2887, -3884, -6700), (7316,
    -3713, -1000), (-2540, -6280, 4735)), 3, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0418 : BasePool := (.node gPool6p32_pool32Part0416
    gPool6p32_pool32Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0419 : BasePool := (.node gPool6p32_pool32Part0415
    gPool6p32_pool32Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0420 : BasePool := (.leaf ⟨((3385, -7540, -20), (-3380,
    -1537, 7384), (-6740, -3016, -3713)), 3, 5,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0421 : BasePool := (.leaf ⟨((2015, -3284, -7312), (7540,
    3335, 580), (2720, -6812, 3809)), 3, 5, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0422 : BasePool := (.node gPool6p32_pool32Part0420
    gPool6p32_pool32Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0423 : BasePool := (.leaf ⟨((-5335, 6016, -1912), (-640,
    1975, 8000), (6280, 5312, -809)), 3, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0424 : BasePool := (.leaf ⟨((2615, 1120, 7760), (7840,
    -457,
    -2576), (80, 8176, -1207)), 3, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0425 : BasePool := (.node gPool6p32_pool32Part0423
    gPool6p32_pool32Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0426 : BasePool := (.node gPool6p32_pool32Part0422
    gPool6p32_pool32Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0427 : BasePool := (.node gPool6p32_pool32Part0419
    gPool6p32_pool32Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0428 : BasePool := (.leaf ⟨((1985, 1960, -7780), (-1400,
    -7807, -2324), (-7900, 1876, -1543)), 3,
    6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0429 : BasePool := (.leaf ⟨((2465, -7760, -1420), (4640,
    223, 6836), (-6380, -2836, 4423)), 3, 6, 4,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0430 : BasePool := (.node gPool6p32_pool32Part0428
    gPool6p32_pool32Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0431 : BasePool := (.leaf ⟨((7585, 2444, -2192), (2540,
    -7865, 20), (-2080, -692, -7969)), 3, 6, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0432 : BasePool := (.leaf ⟨((4995, -990, 6510), (-4410,
    5565, 4230), (-4890, -6030, 2835)), 0, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0433 : BasePool := (.node gPool6p32_pool32Part0431
    gPool6p32_pool32Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0434 : BasePool := (.node gPool6p32_pool32Part0430
    gPool6p32_pool32Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0435 : BasePool := (.leaf ⟨((-5945, -4060, 4060), (-5684,
    3335, -4988), (812, -6380, -5191)), 3, 3,
    10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0436 : BasePool := (.leaf ⟨((2115, -5310, 5970), (-7290,
    1245, 3690), (-3270, -6210, -4365)), 0, 0, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0437 : BasePool := (.node gPool6p32_pool32Part0435
    gPool6p32_pool32Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0438 : BasePool := (.leaf ⟨((-2615, -1120, -7760),
    (-4640,
    6815, 580), (6320, 4540, -2785)), 3, 0,
    15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0439 : BasePool := (.leaf ⟨((-589, -7790, -2698), (-1102,
    2755, -7714), (8170, -190, -1235)), 3, 3, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0440 : BasePool := (.node gPool6p32_pool32Part0438
    gPool6p32_pool32Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0441 : BasePool := (.node gPool6p32_pool32Part0437
    gPool6p32_pool32Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0442 : BasePool := (.node gPool6p32_pool32Part0434
    gPool6p32_pool32Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0443 : BasePool := (.node gPool6p32_pool32Part0427
    gPool6p32_pool32Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0444 : BasePool := (.node gPool6p32_pool32Part0412
    gPool6p32_pool32Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0445 : BasePool := (.leaf ⟨((-3265, -440, 7580), (-3080,
    -7465,
    -1760), (6940, -3520, 2785)), 3, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0446 : BasePool := (.leaf ⟨((1485, 4950, -6450), (-3210,
    6381, 4158),
    (7470, 1758, 3069)), 0, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0447 : BasePool := (.node gPool6p32_pool32Part0445
    gPool6p32_pool32Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0448 : BasePool := (.leaf ⟨((-7225, -2500, -3140),
    (-3748,
    1889,
    7120), (-1436, 7648, -2785)), 2, 4, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0449 : BasePool := (.leaf ⟨((7105, 4060, 1160), (-1628,
    4729, -6580),
    (-3896, 5428, 4865)), 2, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0450 : BasePool := (.node gPool6p32_pool32Part0448
    gPool6p32_pool32Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0451 : BasePool := (.node gPool6p32_pool32Part0447
    gPool6p32_pool32Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0452 : BasePool := (.leaf ⟨((2015, 500, -8000), (-6700,
    -4423, -1964), (-4400, 6964, -673)), 2, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0453 : BasePool := (.leaf ⟨((-6185, 5464, -448), (-3160,
    -4105,
    -6440), (-4480, -4648, 5161)), 2, 5, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0454 : BasePool := (.node gPool6p32_pool32Part0452
    gPool6p32_pool32Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0455 : BasePool := (.leaf ⟨((-3745, 7360, -340), (5488,
    3041, 5380), (4916, 2212, -6265)), 3, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0456 : BasePool := (.leaf ⟨((3625, -232, -7424), (-7400,
    599,
    -3632), (640, 8240, 55)), 3, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0457 : BasePool := (.node gPool6p32_pool32Part0455
    gPool6p32_pool32Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0458 : BasePool := (.node gPool6p32_pool32Part0454
    gPool6p32_pool32Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0459 : BasePool := (.node gPool6p32_pool32Part0451
    gPool6p32_pool32Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0460 : BasePool := (.leaf ⟨((-1015, 7816, -2488),
    (1160, -2345, -7840), (-8120, -1312, -809)), 3, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0461 : BasePool := (.leaf ⟨((-3335, -580, -7540),
    (4060, 6815, -2320), (6380, -4640, -2465)), 4, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0462 : BasePool := (.node gPool6p32_pool32Part0460
    gPool6p32_pool32Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0463 : BasePool := (.leaf ⟨((-5191, -812, 6380),
    (-4060, -5945, -4060), (4988, -5684, 3335)), 3, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0464 : BasePool := (.leaf ⟨((4031, 5800, 4292), (-7192,
    3625, 1856), (-580, -4640, 6815)), 3, 3, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0465 : BasePool := (.node gPool6p32_pool32Part0463
    gPool6p32_pool32Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0466 : BasePool := (.node gPool6p32_pool32Part0462
    gPool6p32_pool32Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0467 : BasePool := (.leaf ⟨((5191, -6380, 812),
    (-4988, -3335, 5684), (-4060, -4060, -5945)), 2, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0468 : BasePool := (.leaf ⟨((4031, 580, 7192), (4292,
    -6815, -1856), (5800, 4640, -3625)), 4, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0469 : BasePool := (.node gPool6p32_pool32Part0467
    gPool6p32_pool32Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0470 : BasePool := (.leaf ⟨((-6973, -2470, -3686),
    (-2090, 7885, -1330), (3914, -190, -7277)), 2, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0471 : BasePool := (.leaf ⟨((1805, -2090, 7790),
    (-7942, 931, 2090), (-1406, -7942, -1805)), 3, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0472 : BasePool := (.node gPool6p32_pool32Part0470
    gPool6p32_pool32Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0473 : BasePool := (.node gPool6p32_pool32Part0469
    gPool6p32_pool32Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0474 : BasePool := (.node gPool6p32_pool32Part0466
    gPool6p32_pool32Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0475 : BasePool := (.node gPool6p32_pool32Part0459
    gPool6p32_pool32Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0476 : BasePool := (.leaf ⟨((-4365, -6930, 1110), (-630,
    -915, -8190), (6990, -4410, -45)), 0, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0477 : BasePool := (.leaf ⟨((5235, 270, 6390), (1530,
    7965,
    -1590), (-6210, 2190, 4995)), 0, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0478 : BasePool := (.node gPool6p32_pool32Part0476
    gPool6p32_pool32Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0479 : BasePool := (.leaf ⟨((-3335, -7540, -580), (-7420,
    3385, -1340), (1460, -20, -8135)), 4, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0480 : BasePool := (.leaf ⟨((3455, 2260, 7160), (3860,
    -7295, 440), (6440, 3160, -4105)), 3, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0481 : BasePool := (.node gPool6p32_pool32Part0479
    gPool6p32_pool32Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0482 : BasePool := (.node gPool6p32_pool32Part0478
    gPool6p32_pool32Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0483 : BasePool := (.leaf ⟨((-4735, -4820, 4760), (-6740,
    3935, -2720), (-680, -5440, -6185)), 3, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0484 : BasePool := (.leaf ⟨((-3335, 1460, -7420), (580,
    8135, 1340), (7540, 20, -3385)), 4, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0485 : BasePool := (.node gPool6p32_pool32Part0483
    gPool6p32_pool32Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0486 : BasePool := (.leaf ⟨((3555, 6990, -2610), (6786,
    -1827, 4350), (3102, -4014, -6525)), 0, 1, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0487 : BasePool := (.leaf ⟨((-4995, 6390, 1590), (1974,
    3357, -7290), (-6282, -4026, -3555)), 0, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0488 : BasePool := (.node gPool6p32_pool32Part0486
    gPool6p32_pool32Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0489 : BasePool := (.node gPool6p32_pool32Part0485
    gPool6p32_pool32Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0490 : BasePool := (.node gPool6p32_pool32Part0482
    gPool6p32_pool32Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0491 : BasePool := (.leaf ⟨((3, 1890, 8046), (-5454,
    -6045,
    1422), (6210, -5310, 1245)), 0, 3, 9,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0492 : BasePool := (.leaf ⟨((-2115, -3870, -6990), (7830,
    435, -2610), (1590, -7290, 3555)), 0, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0493 : BasePool := (.node gPool6p32_pool32Part0491
    gPool6p32_pool32Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0494 : BasePool := (.leaf ⟨((-2015, -7820, 1760), (7540,
    -2465, -2320), (2720, 1040, 7735)), 2, 0, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0495 : BasePool := (.leaf ⟨((-5575, -1700, 5860), (-6100,
    1735, -5300), (-140, -7900, -2425)), 4, 0, 4,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0496 : BasePool := (.node gPool6p32_pool32Part0494
    gPool6p32_pool32Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0497 : BasePool := (.node gPool6p32_pool32Part0493
    gPool6p32_pool32Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0498 : BasePool := (.leaf ⟨((2643, 1674, -7650), (7830,
    -435, 2610), (126, -8082, -1725)), 0,
    1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0499 : BasePool := (.leaf ⟨((-867, -3006, 7650), (2610,
    -7395, -2610), (7794, 2142, 1725)), 0, 1, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0500 : BasePool := (.node gPool6p32_pool32Part0498
    gPool6p32_pool32Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0501 : BasePool := (.leaf ⟨((99, 1782, 8070), (-6618,
    4851,
    -990), (-4950, -6450, 1485)), 0, 1, 7,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0502 : BasePool := (.leaf ⟨((6909, 1062, 4410), (-1638,
    -6909, 4230), (4230, -4410, -5565)), 0, 1, 10,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0503 : BasePool := (.node gPool6p32_pool32Part0501
    gPool6p32_pool32Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0504 : BasePool := (.node gPool6p32_pool32Part0500
    gPool6p32_pool32Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0505 : BasePool := (.node gPool6p32_pool32Part0497
    gPool6p32_pool32Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0506 : BasePool := (.node gPool6p32_pool32Part0490
    gPool6p32_pool32Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0507 : BasePool := (.node gPool6p32_pool32Part0475
    gPool6p32_pool32Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0508 : BasePool := (.node gPool6p32_pool32Part0444
    gPool6p32_pool32Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0509 : BasePool := (.node gPool6p32_pool32Part0381
    gPool6p32_pool32Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p32_pool32Part0510 : BasePool := (.node gPool6p32_pool32Part0254
    gPool6p32_pool32Part0509)

/-- Generated certificate root. -/
noncomputable def pool32 : BasePool := gPool6p32_pool32Part0510

theorem pool32_ok : poolValid 19 29 dirs19 dirs29 pool32 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
