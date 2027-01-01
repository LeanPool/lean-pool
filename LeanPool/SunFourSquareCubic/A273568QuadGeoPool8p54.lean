/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p54 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool54` for the quad geo pool8p54 case. -/
noncomputable abbrev gPool8p54_pool54_part_0000 : BasePool := (.leaf ⟨((755, 9820, -1760), (4220,
    1285, 8980), (9040, -1420, -4045)), 4, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0001 : BasePool := (.leaf ⟨((-6345, -4770, 6090), (-7578,
    5415, -3654), (-1554, -6930, -7047)), 0, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0002 : BasePool := (.node gPool8p54_pool54_part_0000
    gPool8p54_pool54_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0003 : BasePool := (.leaf ⟨((5481, 3630, 7542),
    (-6090, -4455, 6570), (5742, -8190, -231)), 0, 3, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0004 : BasePool := (.leaf ⟨((-8555, -1520, 4960),
    (-5104, 755, -8572), (928, -9860, -1421)), 1, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0005 : BasePool := (.node gPool8p54_pool54_part_0003
    gPool8p54_pool54_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0006 : BasePool := (.node gPool8p54_pool54_part_0002
    gPool8p54_pool54_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0007 : BasePool := (.leaf ⟨((2765, 4820,
    -8320), (-8404, -2995, -4528), (-4672, 8240, 3221)), 1, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0008 : BasePool := (.leaf ⟨((2299, -3668,
    9020), (2780, -8635, -4220), (9332, 3476, -965)), 2, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0009 : BasePool := (.node gPool8p54_pool54_part_0007
    gPool8p54_pool54_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0010 : BasePool := (.leaf ⟨((827, -5620,
    8236), (-7780, 4805, 4060), (-6236, -6740, -3973)), 2, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0011 : BasePool := (.leaf ⟨((7405, 1660, -6520),
    (2372, 8429, 4840), (6296, -5128, 5845)), 2, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0012 : BasePool := (.node gPool8p54_pool54_part_0010
    gPool8p54_pool54_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0013 : BasePool := (.node gPool8p54_pool54_part_0009
    gPool8p54_pool54_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0014 : BasePool := (.node gPool8p54_pool54_part_0006
    gPool8p54_pool54_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0015 : BasePool := (.leaf ⟨((-4213, -8984, 1280), (2216,
    -2387, -9460), (8800, -3700, 2995)), 3, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0016 : BasePool := (.leaf ⟨((8525, 1900, -4880), (1172,
    -9779, -1760), (-5104, 928, -8555)), 4, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0017 : BasePool := (.node gPool8p54_pool54_part_0015
    gPool8p54_pool54_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0018 : BasePool := (.leaf ⟨((5365, -2320, 8120), (5104,
    8555, -928), (-6728, 4640, 5771)), 4, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0019 : BasePool := (.leaf ⟨((-6835, -620, -7280), (-7220,
    -955, 6860), (-1120, 9940, 205)), 4, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0020 : BasePool := (.node gPool8p54_pool54_part_0018
    gPool8p54_pool54_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0021 : BasePool := (.node gPool8p54_pool54_part_0017
    gPool8p54_pool54_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0022 : BasePool := (.leaf ⟨((5481, 3258, -7710), (-5742,
    8169, -630), (6090, 4770, 6345)), 0, 1, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0023 : BasePool := (.leaf ⟨((1525, 4880, 8600), (400,
    -8725,
    4880), (9880, -400, -1525)), 4, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0024 : BasePool := (.node gPool8p54_pool54_part_0022
    gPool8p54_pool54_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0025 : BasePool := (.leaf ⟨((-2583, -7506, -6090), (3510,
    5145, -7830), (9006, -4158, 1305)), 0, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0026 : BasePool := (.leaf ⟨((1719, 8658, -4710), (2358,
    4281, 8730), (9570, -2610, -1305)), 0, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0027 : BasePool := (.node gPool8p54_pool54_part_0025
    gPool8p54_pool54_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0028 : BasePool := (.node gPool8p54_pool54_part_0024
    gPool8p54_pool54_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0029 : BasePool := (.node gPool8p54_pool54_part_0021
    gPool8p54_pool54_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0030 : BasePool := (.node gPool8p54_pool54_part_0014
    gPool8p54_pool54_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0031 : BasePool := (.leaf ⟨((1805, 9440, 2780), (8240,
    -2995, 4820), (5380, 1420, -8315)),
    1, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0032 : BasePool := (.leaf ⟨((7795, 1540, -6080), (-2660,
    9595, -980), (5680, 2380, 7885)), 1, 0,
    12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0033 : BasePool := (.node gPool8p54_pool54_part_0031
    gPool8p54_pool54_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0034 : BasePool := (.leaf ⟨((-1595, -6380, -7540),
    (-6380,
    -5165, 5720), (-7540, 5720, -3245)),
    2, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0035 : BasePool := (.leaf ⟨((-8725, -400, -4880), (-4880,
    1525, 8600), (400, 9880, -1525)), 2, 0,
    13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0036 : BasePool := (.node gPool8p54_pool54_part_0034
    gPool8p54_pool54_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0037 : BasePool := (.node gPool8p54_pool54_part_0033
    gPool8p54_pool54_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0038 : BasePool := (.leaf ⟨((8555, 4640, -2320), (-2848,
    461, -9580), (-4336, 8852,
    1715)), 1, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0039 : BasePool := (.leaf ⟨((4589, 3752, 8060), (4360,
    6955,
    -5720), (-7748, 6136, 1555)),
    1, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0040 : BasePool := (.node gPool8p54_pool54_part_0038
    gPool8p54_pool54_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0041 : BasePool := (.leaf ⟨((8051, 3968, -4420), (-4960,
    395, -8680), (-3268, 9176, 2285)),
    1, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0042 : BasePool := (.leaf ⟨((-4997, -4796, -7220),
    (-4204,
    -5947, 6860), (-7580, 6460, 955)), 1,
    1, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0043 : BasePool := (.node gPool8p54_pool54_part_0041
    gPool8p54_pool54_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0044 : BasePool := (.node gPool8p54_pool54_part_0040
    gPool8p54_pool54_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0045 : BasePool := (.node gPool8p54_pool54_part_0037
    gPool8p54_pool54_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0046 : BasePool := (.leaf ⟨((-4595, -8480, -2660), (8576,
    -3445, -3832),
    (2332, -4040, 8851)), 1, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0047 : BasePool := (.leaf ⟨((2605, 9580, 1240), (1684,
    -1715, 9712), (9512,
    -2320, -2059)), 1, 2, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0048 : BasePool := (.node gPool8p54_pool54_part_0046
    gPool8p54_pool54_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0049 : BasePool := (.leaf ⟨((7571, -6280, -1828), (-5128,
    -7435, 4304),
    (-4060, -2320, -8845)), 1, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0050 : BasePool := (.leaf ⟨((-4915, 4880, 7220), (7664,
    -1525, 6248),
    (4148, 8600, -2989)), 1, 3, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0051 : BasePool := (.node gPool8p54_pool54_part_0049
    gPool8p54_pool54_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0052 : BasePool := (.node gPool8p54_pool54_part_0048
    gPool8p54_pool54_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0053 : BasePool := (.leaf ⟨((-4235, 7480, -5120), (1144,
    -5165, -8492), (-8992, -4180, 1331)), 1, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0054 : BasePool := (.leaf ⟨((2605, -6920, -6740), (-9496,
    -3115, -472), (-1772, 6520, -7379)), 1, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0055 : BasePool := (.node gPool8p54_pool54_part_0053
    gPool8p54_pool54_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0056 : BasePool := (.leaf ⟨((-6443, 7480, 1624),
    (-680, 1555, -9860), (-7624, -6460, -493)), 1, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0057 : BasePool := (.leaf ⟨((-109, 9512, -3100),
    (-9800, -725, -1880), (-2012, 3016, 9325)), 1, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0058 : BasePool := (.node gPool8p54_pool54_part_0056
    gPool8p54_pool54_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0059 : BasePool := (.node gPool8p54_pool54_part_0055
    gPool8p54_pool54_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0060 : BasePool := (.node gPool8p54_pool54_part_0052
    gPool8p54_pool54_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0061 : BasePool := (.node gPool8p54_pool54_part_0045
    gPool8p54_pool54_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0062 : BasePool := (.node gPool8p54_pool54_part_0030
    gPool8p54_pool54_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0063 : BasePool := (.leaf ⟨((8075, -3352, -4864), (5800,
    6061, 5452), (1120, -7220, 6835)), 1, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0064 : BasePool := (.leaf ⟨((5755, -4700, 6700), (-1420,
    7493, 6476), (-8060, -4676, 3643)), 1, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0065 : BasePool := (.node gPool8p54_pool54_part_0063
    gPool8p54_pool54_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0066 : BasePool := (.leaf ⟨((-325, -2332, -9724), (7700,
    6149, -1732), (6380, -7540, 1595)), 1, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0067 : BasePool := (.leaf ⟨((-725, 7048, -7064), (5800,
    6061, 5452), (8120, -3700, -4525)), 1, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0068 : BasePool := (.node gPool8p54_pool54_part_0066
    gPool8p54_pool54_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0069 : BasePool := (.node gPool8p54_pool54_part_0065
    gPool8p54_pool54_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0070 : BasePool := (.leaf ⟨((-4205, 7336, -5348), (-8120,
    -5675, -1400), (-4060, 3752, 8339)), 1,
    6, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0071 : BasePool := (.leaf ⟨((-1363, -1484, 9800), (5684,
    7987, 2000), (-8120, 5840, -245)), 3, 1, 19,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0072 : BasePool := (.node gPool8p54_pool54_part_0070
    gPool8p54_pool54_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0073 : BasePool := (.leaf ⟨((4403, -4940, -7504), (-8780,
    -595, -4760), (1904, 8680, -4597)), 3, 3,
    12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0074 : BasePool := (.leaf ⟨((-5771, 6728, -4640), (6520,
    365, -7580), (-4928, -7396, -4595)), 3, 4, 20,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0075 : BasePool := (.node gPool8p54_pool54_part_0073
    gPool8p54_pool54_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0076 : BasePool := (.node gPool8p54_pool54_part_0072
    gPool8p54_pool54_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0077 : BasePool := (.node gPool8p54_pool54_part_0069
    gPool8p54_pool54_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0078 : BasePool := (.leaf ⟨((-7685, 1628, 6196), (-6380,
    -2821, -7172), (580, -9460,
    3205)), 3, 6, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0079 : BasePool := (.leaf ⟨((-773, 836, -9940), (9836,
    1723,
    -620), (1660, -9820, -955)),
    4, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0080 : BasePool := (.node gPool8p54_pool54_part_0078
    gPool8p54_pool54_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0081 : BasePool := (.leaf ⟨((-2605, -7340, 6280), (5932,
    -6349, -4960), (7624, 2432,
    6005)), 4, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0082 : BasePool := (.leaf ⟨((-9019, 580, -4292), (3892,
    5435, -7444), (1900, -8380,
    -5125)), 4, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0083 : BasePool := (.node gPool8p54_pool54_part_0081
    gPool8p54_pool54_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0084 : BasePool := (.node gPool8p54_pool54_part_0080
    gPool8p54_pool54_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0085 : BasePool := (.leaf ⟨((3277, -2320, 9164), (9040,
    3605, -2320),
    (-2764, 9040, 3277)), 4, 3, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0086 : BasePool := (.leaf ⟨((-1747, 9580, 2296), (-8660,
    -2605, 4280), (4696,
    -1240, 8747)), 4, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0087 : BasePool := (.node gPool8p54_pool54_part_0085
    gPool8p54_pool54_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0088 : BasePool := (.leaf ⟨((1301, -8768, -4640), (-9920,
    -1165, -580),
    (-32, 4676, -8845)), 4, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0089 : BasePool := (.leaf ⟨((4595, -2960, 8380), (-3280,
    8203, 4696), (-8260,
    -4904, 2797)), 4, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0090 : BasePool := (.node gPool8p54_pool54_part_0088
    gPool8p54_pool54_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0091 : BasePool := (.node gPool8p54_pool54_part_0087
    gPool8p54_pool54_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0092 : BasePool := (.node gPool8p54_pool54_part_0084
    gPool8p54_pool54_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0093 : BasePool := (.node gPool8p54_pool54_part_0077
    gPool8p54_pool54_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0094 : BasePool := (.leaf ⟨((7685, -580, 6380),
    (4292, -6931, -5800), (4756, 7192, -5075)), 1, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0095 : BasePool := (.leaf ⟨((-2185, 7130, -6670),
    (-6026, 4393, 6670), (7682, 5474, 3335)), 1, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0096 : BasePool := (.node gPool8p54_pool54_part_0094
    gPool8p54_pool54_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0097 : BasePool := (.leaf ⟨((8809, 4462, 1610),
    (-4738, 8441, 2530), (-230, -2990, 9545)), 2, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0098 : BasePool := (.leaf ⟨((8855, -2530, -3910),
    (-4462, -7015, -5566), (-1334, 6670, -7337)), 1, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0099 : BasePool := (.node gPool8p54_pool54_part_0097
    gPool8p54_pool54_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0100 : BasePool := (.node gPool8p54_pool54_part_0096
    gPool8p54_pool54_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0101 : BasePool := (.leaf ⟨((-5075,
    5800, 6380), (7192, 6931, -580), (-4756, 4292, -7685)), 2, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0102 : BasePool := (.leaf ⟨((9395, -2740,
    -2080), (-2540, -9605, 1180), (-2320, -580, -9715)), 1, 0, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0103 : BasePool := (.node gPool8p54_pool54_part_0101
    gPool8p54_pool54_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0104 : BasePool := (.leaf ⟨((-8555,
    4640, 2320), (1760, 6805, -7120), (-4880, -5680, -6635)), 3, 0, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0105 : BasePool := (.leaf ⟨((-9225,
    -150, 3870), (-3714, 3177, -8730), (-1098, -9486, -2985)), 0, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0106 : BasePool := (.node gPool8p54_pool54_part_0104
    gPool8p54_pool54_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0107 : BasePool := (.node gPool8p54_pool54_part_0103
    gPool8p54_pool54_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0108 : BasePool := (.node gPool8p54_pool54_part_0100
    gPool8p54_pool54_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0109 : BasePool := (.leaf ⟨((1555, -8840, 4420), (1768,
    4651, 8680), (-9724, -568, 2285)), 1, 4, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0110 : BasePool := (.leaf ⟨((-245, 2992, 9544), (-9040,
    4019, -1492), (-4280, -8660, 2605)), 1, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0111 : BasePool := (.node gPool8p54_pool54_part_0109
    gPool8p54_pool54_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0112 : BasePool := (.leaf ⟨((-9515, 2296, 2072), (-280,
    -7315, 6820), (3080, 6428, 7021)), 2, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0113 : BasePool := (.leaf ⟨((2245, 9100, 3500), (-8260,
    -133, 5644), (5180, -4156, 7483)), 2, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0114 : BasePool := (.node gPool8p54_pool54_part_0112
    gPool8p54_pool54_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0115 : BasePool := (.node gPool8p54_pool54_part_0111
    gPool8p54_pool54_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0116 : BasePool := (.leaf ⟨((-9331, 3280, 1508), (2992,
    9365, -1856), (-2020, -1280, -9715)), 3, 3, 19,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0117 : BasePool := (.leaf ⟨((-9715, -1280, -2020), (928,
    5771, -8120), (2204, -8072, -5485)), 3, 4, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0118 : BasePool := (.node gPool8p54_pool54_part_0116
    gPool8p54_pool54_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0119 : BasePool := (.leaf ⟨((-855, 3510, 9330), (-4470,
    -8505, 2790), (8910, -3930, 2295)), 0, 0, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0120 : BasePool := (.leaf ⟨((5607, -774, 8250), (450,
    9975,
    630), (-8274, 18, 5625)), 0, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0121 : BasePool := (.node gPool8p54_pool54_part_0119
    gPool8p54_pool54_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0122 : BasePool := (.node gPool8p54_pool54_part_0118
    gPool8p54_pool54_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0123 : BasePool := (.node gPool8p54_pool54_part_0115
    gPool8p54_pool54_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0124 : BasePool := (.node gPool8p54_pool54_part_0108
    gPool8p54_pool54_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0125 : BasePool := (.node gPool8p54_pool54_part_0093
    gPool8p54_pool54_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0126 : BasePool := (.node gPool8p54_pool54_part_0062
    gPool8p54_pool54_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0127 : BasePool := (.leaf ⟨((-8429, -328, 5380), (440,
    -9995, 80), (5372, 304,
    8435)), 3, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0128 : BasePool := (.leaf ⟨((-8525, -4000, 3380), (1408,
    4469, 8840), (-5044, 8008,
    -3245)), 4, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0129 : BasePool := (.node gPool8p54_pool54_part_0127
    gPool8p54_pool54_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0130 : BasePool := (.leaf ⟨((-3335, -5474, 7682), (6670,
    4393, 6026), (-6670,
    7130, 2185)), 2, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0131 : BasePool := (.leaf ⟨((-7675, 3100, 5620), (3620,
    9325, -200), (-5300, 1880,
    -8275)), 4, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0132 : BasePool := (.node gPool8p54_pool54_part_0130
    gPool8p54_pool54_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0133 : BasePool := (.node gPool8p54_pool54_part_0129
    gPool8p54_pool54_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0134 : BasePool := (.leaf ⟨((-7623, 5310, 3714), (-2214,
    3255, -9198),
    (-6090, -7830, -1305)), 0, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0135 : BasePool := (.leaf ⟨((-3335, 5474, -7682), (-6670,
    4393, 6026),
    (6670, 7130, 2185)), 3, 6, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0136 : BasePool := (.node gPool8p54_pool54_part_0134
    gPool8p54_pool54_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0137 : BasePool := (.leaf ⟨((5075, -3880, 7700), (-8584,
    -3115, 4088),
    (812, -8680, -4909)), 1, 2, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0138 : BasePool := (.leaf ⟨((2005, -5720, -7960), (-9464,
    -3245, -52),
    (-2552, 7540, -6061)), 2, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0139 : BasePool := (.node gPool8p54_pool54_part_0137
    gPool8p54_pool54_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0140 : BasePool := (.node gPool8p54_pool54_part_0136
    gPool8p54_pool54_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0141 : BasePool := (.node gPool8p54_pool54_part_0133
    gPool8p54_pool54_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0142 : BasePool := (.leaf ⟨((-725, -232, 9976),
    (1400, 9901, 332), (-9880, 1420, -685)), 3, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0143 : BasePool := (.leaf ⟨((2419, 9692, 560), (-3620,
    365, 9320), (9008, -2456, 3595)), 4, 1, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0144 : BasePool := (.node gPool8p54_pool54_part_0142
    gPool8p54_pool54_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0145 : BasePool := (.leaf ⟨((-3451, 4468, 8260), (4060,
    8645, -2980), (-8468, 2324, -4795)), 4, 4, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0146 : BasePool := (.leaf ⟨((9395, 2740, -2080), (2540,
    -9605, -1180), (-2320, 580, -9715)), 3, 0, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0147 : BasePool := (.node gPool8p54_pool54_part_0145
    gPool8p54_pool54_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0148 : BasePool := (.node gPool8p54_pool54_part_0144
    gPool8p54_pool54_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0149 : BasePool := (.leaf ⟨((-6087, -2790,
    7434), (-5166, 8505, -1038), (-6030, -4470, -6615)), 0, 2, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0150 : BasePool := (.leaf ⟨((1301, 8768,
    4640), (9920, -1165, -580), (32, 4676, -8845)), 1, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0151 : BasePool := (.node gPool8p54_pool54_part_0149
    gPool8p54_pool54_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0152 : BasePool := (.leaf ⟨((-8525, 4000,
    -3380), (-1408, 4469, 8840), (5044, 8008, -3245)), 1, 4, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0153 : BasePool := (.leaf ⟨((-9019, 1508, 4060),
    (580, 9715, -2320), (-4292, -1856, -8845)), 2, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0154 : BasePool := (.node gPool8p54_pool54_part_0152
    gPool8p54_pool54_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0155 : BasePool := (.node gPool8p54_pool54_part_0151
    gPool8p54_pool54_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0156 : BasePool := (.node gPool8p54_pool54_part_0148
    gPool8p54_pool54_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0157 : BasePool := (.node gPool8p54_pool54_part_0141
    gPool8p54_pool54_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0158 : BasePool := (.leaf ⟨((9715, -580, -2320), (-1508,
    -9019, -4060), (-1856, 4292, -8845)), 4, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0159 : BasePool := (.leaf ⟨((-1595, 580, 9860), (9860,
    -493,
    1624), (580, 9976, -493)), 2, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0160 : BasePool := (.node gPool8p54_pool54_part_0158
    gPool8p54_pool54_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0161 : BasePool := (.leaf ⟨((2185, 1702, 9614), (9430,
    2185,
    -2530), (-2530, 9614, -1127)), 2, 6, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0162 : BasePool := (.leaf ⟨((5075, 4756, 7192), (6380,
    -7685, 580), (5800, 4292, -6931)), 4, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0163 : BasePool := (.node gPool8p54_pool54_part_0161
    gPool8p54_pool54_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0164 : BasePool := (.node gPool8p54_pool54_part_0160
    gPool8p54_pool54_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0165 : BasePool := (.leaf ⟨((-5543, -5750, 6026), (-8326,
    4025, -3818), (-230, -7130, -7015)), 2, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0166 : BasePool := (.leaf ⟨((-3335, 230, -9430), (-9338,
    -1495, 3266), (-1334, 9890, 713)), 4, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0167 : BasePool := (.node gPool8p54_pool54_part_0165
    gPool8p54_pool54_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0168 : BasePool := (.leaf ⟨((-4025, -5750, 7130), (1334,
    7337, 6670), (-9062, 3634, -2185)), 2, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0169 : BasePool := (.leaf ⟨((7337, -1334, -6670), (3910,
    8855, 2530), (5566, -4462, 7015)), 3, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0170 : BasePool := (.node gPool8p54_pool54_part_0168
    gPool8p54_pool54_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0171 : BasePool := (.node gPool8p54_pool54_part_0167
    gPool8p54_pool54_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0172 : BasePool := (.node gPool8p54_pool54_part_0164
    gPool8p54_pool54_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0173 : BasePool := (.leaf ⟨((-8315, 4420, 3380), (4420,
    1555, 8840), (3380, 8840, -3245)), 2, 0, 8,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0174 : BasePool := (.leaf ⟨((-5435, 580, -8380), (3620,
    -8845, -2960), (-7580, -4640, 4595)), 2, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0175 : BasePool := (.node gPool8p54_pool54_part_0173
    gPool8p54_pool54_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0176 : BasePool := (.leaf ⟨((8845, -1340, -4480), (-4060,
    2555, -8780), (2320, 9580, 1715)), 2, 0, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0177 : BasePool := (.leaf ⟨((-5755, 7300, 3700), (4700,
    -755, 8800), (6700, 6800, -2995)), 4, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0178 : BasePool := (.node gPool8p54_pool54_part_0176
    gPool8p54_pool54_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0179 : BasePool := (.node gPool8p54_pool54_part_0175
    gPool8p54_pool54_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0180 : BasePool := (.leaf ⟨((725, -1880, -9800), (-5800,
    -8075, 1120), (-8120, 5600, -1675)), 4, 0,
    14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0181 : BasePool := (.leaf ⟨((-8775, 4794, 342), (2850,
    4617,
    8406), (3870, 7470, -5415)), 0, 5, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0182 : BasePool := (.node gPool8p54_pool54_part_0180
    gPool8p54_pool54_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0183 : BasePool := (.leaf ⟨((7575, -6534, -162), (4050,
    4887, -7734), (5130, 5790, 6345)), 0, 5, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0184 : BasePool := (.leaf ⟨((-3245, 9160, 2380), (4760,
    -595, 8780), (8180, 3980, -4165)), 1, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0185 : BasePool := (.node gPool8p54_pool54_part_0183
    gPool8p54_pool54_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0186 : BasePool := (.node gPool8p54_pool54_part_0182
    gPool8p54_pool54_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0187 : BasePool := (.node gPool8p54_pool54_part_0179
    gPool8p54_pool54_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0188 : BasePool := (.node gPool8p54_pool54_part_0172
    gPool8p54_pool54_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0189 : BasePool := (.node gPool8p54_pool54_part_0157
    gPool8p54_pool54_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0190 : BasePool := (.leaf ⟨((-8075, 1120, 5800), (5600,
    -1675, 8120), (1880,
    9800, 725)), 1, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0191 : BasePool := (.leaf ⟨((8635, -4220, -2780), (-5020,
    -7795, -3760), (-580, 4640,
    -8845)), 1, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0192 : BasePool := (.node gPool8p54_pool54_part_0190
    gPool8p54_pool54_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0193 : BasePool := (.leaf ⟨((1715, -2320, -9580), (4480,
    8845, -1340), (8780,
    -4060, 2555)), 1, 0, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0194 : BasePool := (.leaf ⟨((-245, 9040, 4280), (5840,
    3605,
    -7280), (-8120, 2320,
    -5365)), 2, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0195 : BasePool := (.node gPool8p54_pool54_part_0193
    gPool8p54_pool54_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0196 : BasePool := (.node gPool8p54_pool54_part_0192
    gPool8p54_pool54_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0197 : BasePool := (.leaf ⟨((-6955, 5720, 4360), (680,
    -5515, 8320),
    (7160, 6080, 3445)), 2, 0, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0198 : BasePool := (.leaf ⟨((5125, 5380, -6700), (6500,
    2675, 7120), (5620,
    -8000, -2125)), 2, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0199 : BasePool := (.node gPool8p54_pool54_part_0197
    gPool8p54_pool54_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0200 : BasePool := (.leaf ⟨((-8045, 5320, 2660), (5320,
    4435, 7220),
    (2660, 7220, -6395)), 2, 0, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0201 : BasePool := (.leaf ⟨((1595, 580, 9860), (9820,
    -1165,
    -1520), (1060,
    9920, -755)), 3, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0202 : BasePool := (.node gPool8p54_pool54_part_0200
    gPool8p54_pool54_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0203 : BasePool := (.node gPool8p54_pool54_part_0199
    gPool8p54_pool54_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0204 : BasePool := (.node gPool8p54_pool54_part_0196
    gPool8p54_pool54_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0205 : BasePool := (.leaf ⟨((3115, 1880, -9320), (-3880,
    9205, 560), (8680, 3440, 3595)), 3, 0, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0206 : BasePool := (.leaf ⟨((-7675, 5620, 3100), (-5300,
    -8275,
    1880), (3620, -200, 9325)), 4, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0207 : BasePool := (.node gPool8p54_pool54_part_0205
    gPool8p54_pool54_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0208 : BasePool := (.leaf ⟨((-1305, -990, 9870), (-3654,
    9303,
    450), (-9222, -3546, -1575)), 0, 1, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0209 : BasePool := (.leaf ⟨((-1305, 2610, 9570), (-6714,
    6873,
    -2790), (-7302, -6786, 855)), 0, 1, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0210 : BasePool := (.node gPool8p54_pool54_part_0208
    gPool8p54_pool54_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0211 : BasePool := (.node gPool8p54_pool54_part_0207
    gPool8p54_pool54_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0212 : BasePool := (.leaf ⟨((4311, -5310, -7302),
    (1530, -7545, 6390), (-8898, -3870, -2439)), 0, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0213 : BasePool := (.leaf ⟨((5895, -7470, -3090),
    (2682, 5415, -7974), (7626, 3870, 5193)), 0, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0214 : BasePool := (.node gPool8p54_pool54_part_0212
    gPool8p54_pool54_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0215 : BasePool := (.leaf ⟨((2727, 3870, -8814),
    (9414, -2985, 1602), (-2010, -8730, -4455)), 0, 2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0216 : BasePool := (.leaf ⟨((-8217, 5310, 2094),
    (-5706, -7545, -3258), (-150, -3870, 9225)), 0, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0217 : BasePool := (.node gPool8p54_pool54_part_0215
    gPool8p54_pool54_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0218 : BasePool := (.node gPool8p54_pool54_part_0214
    gPool8p54_pool54_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0219 : BasePool := (.node gPool8p54_pool54_part_0211
    gPool8p54_pool54_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0220 : BasePool := (.node gPool8p54_pool54_part_0204
    gPool8p54_pool54_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0221 : BasePool := (.leaf ⟨((2295, 4770, -8490), (9738,
    -1065, 2034), (66, -8730, -4887)), 0, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0222 : BasePool := (.leaf ⟨((8841, -2790, -3762), (450,
    8505, -5250), (4662, 4470, 7641)), 0, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0223 : BasePool := (.node gPool8p54_pool54_part_0221
    gPool8p54_pool54_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0224 : BasePool := (.leaf ⟨((-2313, 8250, 5166), (2334,
    5625, -7938), (-9450, -630, -3225)), 0, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0225 : BasePool := (.leaf ⟨((4089, 2430, 8802), (7830,
    -5895, -2010), (4698, 7710, -4311)), 0, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0226 : BasePool := (.node gPool8p54_pool54_part_0224
    gPool8p54_pool54_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0227 : BasePool := (.node gPool8p54_pool54_part_0223
    gPool8p54_pool54_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0228 : BasePool := (.leaf ⟨((-2871, -2610, 9222), (-6570,
    7545, 90), (-6978, -6030, -3879)), 0, 2, 24,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0229 : BasePool := (.leaf ⟨((5625, -18, 8274), (630,
    -9975,
    -450), (8250, 774, -5607)), 0, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0230 : BasePool := (.node gPool8p54_pool54_part_0228
    gPool8p54_pool54_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0231 : BasePool := (.leaf ⟨((-1305, -3654, 9222), (990,
    -9303, -3546), (9870, 450, 1575)), 0, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0232 : BasePool := (.leaf ⟨((-585, -4698, 8814), (-7470,
    -5655, -3510), (6630, -6786, -3177)), 0, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0233 : BasePool := (.node gPool8p54_pool54_part_0231
    gPool8p54_pool54_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0234 : BasePool := (.node gPool8p54_pool54_part_0230
    gPool8p54_pool54_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0235 : BasePool := (.node gPool8p54_pool54_part_0227
    gPool8p54_pool54_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0236 : BasePool := (.leaf ⟨((-1285, -1420, -9820), (8980,
    4045, -1760), (4220, -9040, 755)),
    1, 0, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0237 : BasePool := (.leaf ⟨((685, 1420, 9880), (8180,
    -5755,
    260), (5720, 8060, -1555)), 1, 0, 8,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0238 : BasePool := (.node gPool8p54_pool54_part_0236
    gPool8p54_pool54_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0239 : BasePool := (.leaf ⟨((-5435, 580, 8380), (3620,
    -8845, 2960), (7580, 4640, 4595)), 1, 0, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0240 : BasePool := (.leaf ⟨((-7435, -2320, 6280), (-1520,
    -8555, -4960), (6520, -4640, 6005)), 2, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0241 : BasePool := (.node gPool8p54_pool54_part_0239
    gPool8p54_pool54_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0242 : BasePool := (.node gPool8p54_pool54_part_0238
    gPool8p54_pool54_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0243 : BasePool := (.leaf ⟨((3595, -560, 9320), (-3440,
    9205, 1880), (-8680, -3880, 3115)), 2, 0,
    12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0244 : BasePool := (.leaf ⟨((-7795, 2660, 5680), (1540,
    9595, -2380), (-6080, -980, -7885)), 2, 0, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0245 : BasePool := (.node gPool8p54_pool54_part_0243
    gPool8p54_pool54_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0246 : BasePool := (.leaf ⟨((5995, -5120, -6160), (-4480,
    4235, -7880), (6640, 7480, 245)), 2, 0,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0247 : BasePool := (.leaf ⟨((955, -620, -9940), (7220,
    -6835, 1120), (-6860, -7280, -205)), 2, 0, 19,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0248 : BasePool := (.node gPool8p54_pool54_part_0246
    gPool8p54_pool54_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0249 : BasePool := (.node gPool8p54_pool54_part_0245
    gPool8p54_pool54_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0250 : BasePool := (.node gPool8p54_pool54_part_0242
    gPool8p54_pool54_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0251 : BasePool := (.node gPool8p54_pool54_part_0235
    gPool8p54_pool54_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0252 : BasePool := (.node gPool8p54_pool54_part_0220
    gPool8p54_pool54_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0253 : BasePool := (.node gPool8p54_pool54_part_0189
    gPool8p54_pool54_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0254 : BasePool := (.node gPool8p54_pool54_part_0126
    gPool8p54_pool54_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0255 : BasePool := (.leaf ⟨((-9395, 2320, 2540),
    (-2080, -9715, 1180), (2740, 580, 9605)), 2, 0, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0256 : BasePool := (.leaf ⟨((-1165, -5180, 8480), (-9380,
    -2245, -2660), (3280, -8260, -4595)), 3, 0, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0257 : BasePool := (.node gPool8p54_pool54_part_0255
    gPool8p54_pool54_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0258 : BasePool := (.leaf ⟨((-2165, -8680, -4480),
    (-8680, -395, 4960), (-4480, 4960, -7445)), 4, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0259 : BasePool := (.leaf ⟨((-5755, -2540, 7780),
    (-7340, -2605, -6280), (3620, -9320, -365)), 4, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0260 : BasePool := (.node gPool8p54_pool54_part_0258
    gPool8p54_pool54_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0261 : BasePool := (.node gPool8p54_pool54_part_0257
    gPool8p54_pool54_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0262 : BasePool := (.leaf ⟨((-4885,
    2080, -8480), (-8480, -3445, 4040), (-2080, 9160, 3445)), 4, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0263 : BasePool := (.leaf ⟨((-395,
    -4960, -8680), (-4960, -7445, 4480), (-8680, 4480, -2165)), 4, 0, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0264 : BasePool := (.node gPool8p54_pool54_part_0262
    gPool8p54_pool54_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0265 : BasePool := (.leaf ⟨((3465, -6930, -6330), (-6534,
    3063, -6930), (6738, 6534, -3465)), 0, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0266 : BasePool := (.leaf ⟨((8361, -5202, -1770), (-4698,
    -8439, 2610), (-2850, -1350, -9495)), 0, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0267 : BasePool := (.node gPool8p54_pool54_part_0265
    gPool8p54_pool54_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0268 : BasePool := (.node gPool8p54_pool54_part_0264
    gPool8p54_pool54_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0269 : BasePool := (.node gPool8p54_pool54_part_0261
    gPool8p54_pool54_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0270 : BasePool := (.leaf ⟨((5655, -7830, -2610), (-1278,
    2295, -9654), (8154, 5790, 297)), 0, 2,
    9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0271 : BasePool := (.leaf ⟨((-5481, 6090, 5742), (7710,
    6345, 630), (-3258, 4770, -8169)), 0, 2, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0272 : BasePool := (.node gPool8p54_pool54_part_0270
    gPool8p54_pool54_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0273 : BasePool := (.leaf ⟨((-7545, -1530, 6390), (5202,
    -7335, 4386), (4014, 6630, 6327)), 0, 2,
    12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0274 : BasePool := (.leaf ⟨((-1527, 2790, -9486), (9486,
    -2295, -2202), (-2790, -9330, -2295)), 0, 2,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0275 : BasePool := (.node gPool8p54_pool54_part_0273
    gPool8p54_pool54_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0276 : BasePool := (.node gPool8p54_pool54_part_0272
    gPool8p54_pool54_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0277 : BasePool := (.leaf ⟨((-729, -90, 9978), (2430,
    -9705,
    90), (9678, 2430, 729)), 0,
    2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0278 : BasePool := (.leaf ⟨((-7335, 6654, 1422), (1770,
    -153, 9846), (6570, 7470, -1065)), 0, 5, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0279 : BasePool := (.node gPool8p54_pool54_part_0277
    gPool8p54_pool54_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0280 : BasePool := (.leaf ⟨((-5655, -4698, -6786), (3870,
    -8775, 2850), (-7290, -1014, 6777)), 0, 6,
    4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0281 : BasePool := (.leaf ⟨((1305, 9870, 990), (6090, -9,
    -7938), (-7830, 1638, -6009)), 0, 6, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0282 : BasePool := (.node gPool8p54_pool54_part_0280
    gPool8p54_pool54_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0283 : BasePool := (.node gPool8p54_pool54_part_0279
    gPool8p54_pool54_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0284 : BasePool := (.node gPool8p54_pool54_part_0276
    gPool8p54_pool54_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0285 : BasePool := (.node gPool8p54_pool54_part_0269
    gPool8p54_pool54_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0286 : BasePool := (.leaf ⟨((-2295, 9738, 66), (-4770,
    -1065, -8730),
    (-8490, -2034, 4887)), 0, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0287 : BasePool := (.leaf ⟨((-1065, -1422, 9846), (6570,
    7335, 1770),
    (-7470, 6654, 153)), 0, 6, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0288 : BasePool := (.node gPool8p54_pool54_part_0286
    gPool8p54_pool54_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0289 : BasePool := (.leaf ⟨((-2985, 1098, 9486), (-3870,
    -9225,
    -150), (8730, -3714, 3177)), 0, 6, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0290 : BasePool := (.leaf ⟨((-4525, -2380, -8600), (3700,
    -9275,
    620), (-8120, -2900, 5075)), 2, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0291 : BasePool := (.node gPool8p54_pool54_part_0289
    gPool8p54_pool54_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0292 : BasePool := (.node gPool8p54_pool54_part_0288
    gPool8p54_pool54_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0293 : BasePool := (.leaf ⟨((6805, -1760, -7120),
    (-4640, -8555, -2320), (-5680, 4880, -6635)), 2, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0294 : BasePool := (.leaf ⟨((-6355, -6040, -4820),
    (4360, -7955, 4220), (-6380, 580, 7685)), 2, 0, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0295 : BasePool := (.node gPool8p54_pool54_part_0293
    gPool8p54_pool54_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0296 : BasePool := (.leaf ⟨((-6955, -680, 7160),
    (-5720, -5515, -6080), (4360, -8320, 3445)), 3, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0297 : BasePool := (.leaf ⟨((1525, 4880, -8600),
    (400, -8725, -4880), (-9880, 400, -1525)), 3, 0, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0298 : BasePool := (.node gPool8p54_pool54_part_0296
    gPool8p54_pool54_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0299 : BasePool := (.node gPool8p54_pool54_part_0295
    gPool8p54_pool54_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0300 : BasePool := (.node gPool8p54_pool54_part_0292
    gPool8p54_pool54_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0301 : BasePool := (.leaf ⟨((4085, -4880, 7720), (7120,
    -3595, -6040), (5720, 7960, 2005)), 4, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0302 : BasePool := (.leaf ⟨((2765, -8780, -3920), (-4820,
    -4795, 7340), (-8320, -140, -5555)), 4, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0303 : BasePool := (.node gPool8p54_pool54_part_0301
    gPool8p54_pool54_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0304 : BasePool := (.leaf ⟨((9005, -3500, -2600), (3500,
    2245, 9100), (-2600, -9100, 3245)), 4, 0, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0305 : BasePool := (.leaf ⟨((-187, -1540, 9884), (-2380,
    -9595, -1540), (9716, -2380, -187)), 1, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0306 : BasePool := (.node gPool8p54_pool54_part_0304
    gPool8p54_pool54_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0307 : BasePool := (.node gPool8p54_pool54_part_0303
    gPool8p54_pool54_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0308 : BasePool := (.leaf ⟨((-7867, 5900, 1844), (5380,
    8005, -2660), (-3044, -1100, -9467)), 1, 2,
    9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0309 : BasePool := (.leaf ⟨((-493, 6020, 7976), (580,
    -7955,
    6040), (9976, 760, 43)), 1, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0310 : BasePool := (.node gPool8p54_pool54_part_0308
    gPool8p54_pool54_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0311 : BasePool := (.leaf ⟨((-3083, 3760, -8744), (-6160,
    -7795, -1180), (-7256, 5020, 4717)), 1, 2, 12,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0312 : BasePool := (.leaf ⟨((6085, -5180, -6020), (7756,
    2245, 5908), (-1708, -8260, 5381)), 1, 2, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0313 : BasePool := (.node gPool8p54_pool54_part_0311
    gPool8p54_pool54_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0314 : BasePool := (.node gPool8p54_pool54_part_0310
    gPool8p54_pool54_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0315 : BasePool := (.node gPool8p54_pool54_part_0307
    gPool8p54_pool54_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0316 : BasePool := (.node gPool8p54_pool54_part_0300
    gPool8p54_pool54_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0317 : BasePool := (.node gPool8p54_pool54_part_0285
    gPool8p54_pool54_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0318 : BasePool := (.leaf ⟨((3091, -260, -9512), (9412,
    1555, 3016),
    (1400, -9880, 725)), 1, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0319 : BasePool := (.leaf ⟨((3205, 2020, -9260), (-7916,
    -4805, -3788),
    (-5212, 8540, 59)), 1, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0320 : BasePool := (.node gPool8p54_pool54_part_0318
    gPool8p54_pool54_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0321 : BasePool := (.leaf ⟨((-1805, 5380, -8240), (5884,
    -6125,
    -5288), (-7888, -5800, -2059)), 1, 2, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0322 : BasePool := (.leaf ⟨((5485, -3080, 7780), (3256,
    9355,
    1408), (-7708, 1760, 6131)), 1, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0323 : BasePool := (.node gPool8p54_pool54_part_0321
    gPool8p54_pool54_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0324 : BasePool := (.node gPool8p54_pool54_part_0320
    gPool8p54_pool54_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0325 : BasePool := (.leaf ⟨((-205, -1120, -9940),
    (9856, 1675, -392), (1708, -9800, 1069)), 1, 2, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0326 : BasePool := (.leaf ⟨((6283, -4040, -6656), (6520,
    7405, 1660), (4256, -5380, 7283)), 1, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0327 : BasePool := (.node gPool8p54_pool54_part_0325
    gPool8p54_pool54_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0328 : BasePool := (.leaf ⟨((5515, -5720, -6080),
    (7064, -685, 7052), (-4448, -8180, 3661)), 1, 2, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0329 : BasePool := (.leaf ⟨((4819, -2540, 8392), (3308,
    9395, 944), (-8120, 2320, 5365)), 1, 2, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0330 : BasePool := (.node gPool8p54_pool54_part_0328
    gPool8p54_pool54_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0331 : BasePool := (.node gPool8p54_pool54_part_0327
    gPool8p54_pool54_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0332 : BasePool := (.node gPool8p54_pool54_part_0324
    gPool8p54_pool54_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0333 : BasePool := (.leaf ⟨((245, 4664,
    -8848), (-8120, -5075, -2900), (-5840, 7252, 3661)), 1, 5, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0334 : BasePool := (.leaf ⟨((755, 1520, 9860),
    (-6800, -7157, 1624), (7300, -6824, 493)), 1, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0335 : BasePool := (.node gPool8p54_pool54_part_0333
    gPool8p54_pool54_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0336 : BasePool := (.leaf ⟨((2245, -812, -9716),
    (2660, -9541, 1412), (-9380, -2900, -1925)), 1, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0337 : BasePool := (.leaf ⟨((5125, -596, 8572), (-5380,
    -8005, 2660), (6700, -5972, -4421)), 1, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0338 : BasePool := (.node gPool8p54_pool54_part_0336
    gPool8p54_pool54_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0339 : BasePool := (.node gPool8p54_pool54_part_0335
    gPool8p54_pool54_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0340 : BasePool := (.leaf ⟨((6355, -1940,
    7480), (-6380, 4147, 6496), (-4360, -8896, 1397)), 1, 5, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0341 : BasePool := (.leaf ⟨((9605, -1396,
    -2428), (2020, -2555, 9460), (-1940, -9572, -2171)), 1, 5, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0342 : BasePool := (.node gPool8p54_pool54_part_0340
    gPool8p54_pool54_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0343 : BasePool := (.leaf ⟨((-4205,
    -3080, -8540), (-8120, -2933, 5056), (-4060, 9056, -1267)), 1, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0344 : BasePool := (.leaf ⟨((-6805,
    2864, 6752), (-5680, -7885, -2380), (4640, -5452, 6989)), 1, 5, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0345 : BasePool := (.node gPool8p54_pool54_part_0343
    gPool8p54_pool54_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0346 : BasePool := (.node gPool8p54_pool54_part_0342
    gPool8p54_pool54_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0347 : BasePool := (.node gPool8p54_pool54_part_0339
    gPool8p54_pool54_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0348 : BasePool := (.node gPool8p54_pool54_part_0332
    gPool8p54_pool54_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0349 : BasePool := (.leaf ⟨((-6955, 7160, 680), (-1960,
    -2797, 9404), (6920, 6404, 3347)), 1, 5,
    14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0350 : BasePool := (.leaf ⟨((6835, 5104, -5228), (-7280,
    5365, -4280), (620, 6728, 7379)), 1, 5, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0351 : BasePool := (.node gPool8p54_pool54_part_0349
    gPool8p54_pool54_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0352 : BasePool := (.leaf ⟨((-5125, 8324, 2132), (5620,
    5125, -6500), (-6500, -2132, -7301)), 1, 5,
    15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0353 : BasePool := (.leaf ⟨((-5995, -400, 8000), (6640,
    -5837, 4684), (4480, 8116, 3763)), 1, 5, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0354 : BasePool := (.node gPool8p54_pool54_part_0352
    gPool8p54_pool54_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0355 : BasePool := (.node gPool8p54_pool54_part_0351
    gPool8p54_pool54_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0356 : BasePool := (.leaf ⟨((5435, 5492, 6356), (-7580,
    6469, 892), (-3620, -5300, 7675)), 1,
    5, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0357 : BasePool := (.leaf ⟨((-8845, 1616, 4388), (2320,
    -6635, 7120), (4060, 7312, 5491)), 1, 5, 16,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0358 : BasePool := (.node gPool8p54_pool54_part_0356
    gPool8p54_pool54_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0359 : BasePool := (.leaf ⟨((-4595, -2660, -8480), (7580,
    -6157, -2176), (-4640, -7424, 4843)), 1,
    5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0360 : BasePool := (.leaf ⟨((8045, 2660, -5320), (2660,
    -9613, -784), (-5320, -784, -8437)), 1, 5, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0361 : BasePool := (.node gPool8p54_pool54_part_0359
    gPool8p54_pool54_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0362 : BasePool := (.node gPool8p54_pool54_part_0358
    gPool8p54_pool54_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0363 : BasePool := (.node gPool8p54_pool54_part_0355
    gPool8p54_pool54_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0364 : BasePool := (.leaf ⟨((-3595, -6040, -7120),
    (-8680,
    4973, 164), (3440, 6236,
    -7027)), 1, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0365 : BasePool := (.leaf ⟨((1915, -5348, 8236), (20,
    -8389,
    -5452), (9820, 1060,
    -1595)), 1, 5, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0366 : BasePool := (.node gPool8p54_pool54_part_0364
    gPool8p54_pool54_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0367 : BasePool := (.leaf ⟨((7435, -5624, -3632), (6520,
    7315, 2020), (1520,
    -3868, 9101)), 1, 5, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0368 : BasePool := (.leaf ⟨((-3955, 4004, -8272), (-6820,
    -7315, -280), (-6160,
    5528, 5621)), 1, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0369 : BasePool := (.node gPool8p54_pool54_part_0367
    gPool8p54_pool54_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0370 : BasePool := (.node gPool8p54_pool54_part_0366
    gPool8p54_pool54_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0371 : BasePool := (.leaf ⟨((4595, 4640, 7580), (-8480,
    4843, 2176),
    (-2660, -7424, 6157)), 1, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0372 : BasePool := (.leaf ⟨((-5675, -3752, 7336), (1400,
    8339, 5348), (-8120,
    4060, -4205)), 1, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0373 : BasePool := (.node gPool8p54_pool54_part_0371
    gPool8p54_pool54_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0374 : BasePool := (.leaf ⟨((3245, 2600, -9100), (8840,
    2603, 3896), (3380,
    -9304, -1453)), 1, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0375 : BasePool := (.leaf ⟨((245, 8120, 5840), (-9800,
    1363,
    -1484), (-2000,
    -5684, 7987)), 1, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0376 : BasePool := (.node gPool8p54_pool54_part_0374
    gPool8p54_pool54_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0377 : BasePool := (.node gPool8p54_pool54_part_0373
    gPool8p54_pool54_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0378 : BasePool := (.node gPool8p54_pool54_part_0370
    gPool8p54_pool54_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0379 : BasePool := (.node gPool8p54_pool54_part_0363
    gPool8p54_pool54_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0380 : BasePool := (.node gPool8p54_pool54_part_0348
    gPool8p54_pool54_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0381 : BasePool := (.node gPool8p54_pool54_part_0317
    gPool8p54_pool54_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0382 : BasePool := (.leaf ⟨((5845,
    -4088, -7016), (-40, -8659, 5012), (-8120, -2900, -5075)), 1, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0383 : BasePool := (.leaf ⟨((1525,
    5608, -8144), (8600, -4819, -1708), (-4880, -6740, -5555)), 1, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0384 : BasePool := (.node gPool8p54_pool54_part_0382
    gPool8p54_pool54_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0385 : BasePool := (.leaf ⟨((5645, 6656, 4892), (4480,
    -7445, 4960), (6940, -608, -7181)), 1, 6, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0386 : BasePool := (.leaf ⟨((8627, -3664, -3500), (2864,
    9227, -2600), (4180, 1240, 9005)), 2, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0387 : BasePool := (.node gPool8p54_pool54_part_0385
    gPool8p54_pool54_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0388 : BasePool := (.node gPool8p54_pool54_part_0384
    gPool8p54_pool54_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0389 : BasePool := (.leaf ⟨((-1267, -5056, -8540), (9056,
    2933, -3080), (4060, -8120, 4205)), 2, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0390 : BasePool := (.leaf ⟨((1019, 4292, 8980), (4820,
    7685,
    -4220), (-8708, 4756, -1285)), 2, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0391 : BasePool := (.node gPool8p54_pool54_part_0389
    gPool8p54_pool54_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0392 : BasePool := (.leaf ⟨((-5419, 8408, -200), (-4360,
    -2605, 8620), (7192, 4756, 5075)), 2, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0393 : BasePool := (.leaf ⟨((1291, -8912, -4360), (9040,
    -755, 4220), (-4088, -4484, 7955)), 2, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0394 : BasePool := (.node gPool8p54_pool54_part_0392
    gPool8p54_pool54_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0395 : BasePool := (.node gPool8p54_pool54_part_0391
    gPool8p54_pool54_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0396 : BasePool := (.node gPool8p54_pool54_part_0388
    gPool8p54_pool54_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0397 : BasePool := (.leaf ⟨((1285, 8980, 4220), (-8708,
    -1019, 4820), (4756, -4292, 7685)), 2, 1,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0398 : BasePool := (.leaf ⟨((4309, 6712, -6040), (8680,
    -1235, 4820), (2488, -7316, -6355)), 2, 1, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0399 : BasePool := (.node gPool8p54_pool54_part_0397
    gPool8p54_pool54_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0400 : BasePool := (.leaf ⟨((-3245, -4760, 8180), (-3592,
    -7381, -5720), (8756, -4792, 685)), 2, 1,
    15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0401 : BasePool := (.leaf ⟨((8557, -3224, -4060), (4376,
    8693, 2320), (2780, -3760, 8845)), 2, 1, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0402 : BasePool := (.node gPool8p54_pool54_part_0400
    gPool8p54_pool54_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0403 : BasePool := (.node gPool8p54_pool54_part_0399
    gPool8p54_pool54_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0404 : BasePool := (.leaf ⟨((1901, 668, -9800), (-9820,
    365,
    -1880), (232, 9976, 725)), 2, 1,
    17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0405 : BasePool := (.leaf ⟨((-2549, -7832, -5680),
    (-8600,
    4525, -2380), (4432, 4276, -7885)), 2, 1, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0406 : BasePool := (.node gPool8p54_pool54_part_0404
    gPool8p54_pool54_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0407 : BasePool := (.leaf ⟨((-4085, -4880, -7720),
    (-8848,
    4211, 2020), (2264, 7652, -6035)), 2, 1,
    17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0408 : BasePool := (.leaf ⟨((2605, 1240, -9580), (-9512,
    2059, -2320), (1684, 9712, 1715)), 2, 1, 18,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0409 : BasePool := (.node gPool8p54_pool54_part_0407
    gPool8p54_pool54_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0410 : BasePool := (.node gPool8p54_pool54_part_0406
    gPool8p54_pool54_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0411 : BasePool := (.node gPool8p54_pool54_part_0403
    gPool8p54_pool54_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0412 : BasePool := (.node gPool8p54_pool54_part_0396
    gPool8p54_pool54_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0413 : BasePool := (.leaf ⟨((4589, 3752, -8060), (4360,
    6955, 5720), (7748,
    -6136, 1555)), 2, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0414 : BasePool := (.leaf ⟨((-2675, -8000, -5380), (-928,
    5771, -8120), (9596,
    -1672, -2285)), 2, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0415 : BasePool := (.node gPool8p54_pool54_part_0413
    gPool8p54_pool54_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0416 : BasePool := (.leaf ⟨((-2765, -4820, -8320), (2132,
    -8749, 4360),
    (-9376, -568, 3445)), 2, 1, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0417 : BasePool := (.leaf ⟨((-3949, -7132, 5800), (-2020,
    -5485, -8120),
    (8968, -4376, 725)), 2, 1, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0418 : BasePool := (.node gPool8p54_pool54_part_0416
    gPool8p54_pool54_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0419 : BasePool := (.node gPool8p54_pool54_part_0415
    gPool8p54_pool54_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0420 : BasePool := (.leaf ⟨((-5965, -3520, -7220), (8032,
    -2699, -5320), (-76, -8968, 4435)), 2, 1, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0421 : BasePool := (.leaf ⟨((-8819, 4708, -400), (3940,
    7795,
    4880), (2608, 4144, -8725)), 2, 1, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0422 : BasePool := (.node gPool8p54_pool54_part_0420
    gPool8p54_pool54_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0423 : BasePool := (.leaf ⟨((-6061, -5800, 5452), (3352,
    -8075, -4864), (7220, -1120, 6835)), 2, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0424 : BasePool := (.leaf ⟨((1229, 1760, 9772), (-7328,
    6805,
    -304), (-6700, -7120, 2125)), 2, 2, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0425 : BasePool := (.node gPool8p54_pool54_part_0423
    gPool8p54_pool54_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0426 : BasePool := (.node gPool8p54_pool54_part_0422
    gPool8p54_pool54_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0427 : BasePool := (.node gPool8p54_pool54_part_0419
    gPool8p54_pool54_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0428 : BasePool := (.leaf ⟨((-6635, -4880,
    -5680), (4304, 3725, -8228), (6128, -7900, -371)), 2, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0429 : BasePool := (.leaf ⟨((-8581, 4700, 2092),
    (3308, 1925, 9244), (3940, 8620, -3205)), 2, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0430 : BasePool := (.node gPool8p54_pool54_part_0428
    gPool8p54_pool54_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0431 : BasePool := (.leaf ⟨((7795, -6080,
    -1540), (-5536, -5515, -6248), (2948, 5720, -7661)), 2, 2, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0432 : BasePool := (.leaf ⟨((-1421, 2320,
    -9628), (7472, 6635, 496), (6500, -7120, -2675)), 2, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0433 : BasePool := (.node gPool8p54_pool54_part_0431
    gPool8p54_pool54_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0434 : BasePool := (.node gPool8p54_pool54_part_0430
    gPool8p54_pool54_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0435 : BasePool := (.leaf ⟨((245, 7880, 6160), (-824,
    -6125,
    7868), (9968, -700, 499)), 2, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0436 : BasePool := (.leaf ⟨((-6469,
    2780, 7108), (2092, -8315, 5156), (7340, 4820, 4795)), 2, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0437 : BasePool := (.node gPool8p54_pool54_part_0435
    gPool8p54_pool54_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0438 : BasePool := (.leaf ⟨((4211,
    4880, -7652), (8848, -4085, 2264), (-2020, -7720, -6035)), 2, 2, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0439 : BasePool := (.leaf ⟨((7675,
    -6380, -700), (6404, 7685, 172), (428, -580, 9979)), 2, 2, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0440 : BasePool := (.node gPool8p54_pool54_part_0438
    gPool8p54_pool54_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0441 : BasePool := (.node gPool8p54_pool54_part_0437
    gPool8p54_pool54_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0442 : BasePool := (.node gPool8p54_pool54_part_0434
    gPool8p54_pool54_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0443 : BasePool := (.node gPool8p54_pool54_part_0427
    gPool8p54_pool54_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0444 : BasePool := (.node gPool8p54_pool54_part_0412
    gPool8p54_pool54_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0445 : BasePool := (.leaf ⟨((-1165, -580, -9920), (4676,
    -8845, -32), (-8768, -4640, 1301)), 2, 2,
    23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0446 : BasePool := (.leaf ⟨((-2797, 440, -9596), (-200,
    -9995, -400), (-9604, 80, 2803)), 2, 2, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0447 : BasePool := (.node gPool8p54_pool54_part_0445
    gPool8p54_pool54_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0448 : BasePool := (.leaf ⟨((-2605, -4756, -8408),
    (-8620,
    5075, -200), (4360, 7192, -5419)), 2, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0449 : BasePool := (.leaf ⟨((1165, -944, -9892), (-3280,
    9365, -1280), (9380, 3392, 781)), 2, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0450 : BasePool := (.node gPool8p54_pool54_part_0448
    gPool8p54_pool54_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0451 : BasePool := (.node gPool8p54_pool54_part_0447
    gPool8p54_pool54_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0452 : BasePool := (.leaf ⟨((-685, -4792, -8756), (-5720,
    7381, -3592), (8180, 4760, -3245)), 2, 5, 2,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0453 : BasePool := (.leaf ⟨((-725, -9512, -3016), (-1400,
    3091, -9412), (9880, -260, -1555)), 2, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0454 : BasePool := (.node gPool8p54_pool54_part_0452
    gPool8p54_pool54_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0455 : BasePool := (.leaf ⟨((3835, 7132, 5876), (620,
    6149,
    -7868), (-9220, 3380, 1915)), 2, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0456 : BasePool := (.leaf ⟨((245, -6160, -7880), (-2000,
    7693, -6076), (9800, 1724, -1043)), 2, 5, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0457 : BasePool := (.node gPool8p54_pool54_part_0455
    gPool8p54_pool54_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0458 : BasePool := (.node gPool8p54_pool54_part_0454
    gPool8p54_pool54_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0459 : BasePool := (.node gPool8p54_pool54_part_0451
    gPool8p54_pool54_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0460 : BasePool := (.leaf ⟨((595, -1460, -9880), (-3980,
    9043, -1576), (9160, 4024, -43)),
    2, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0461 : BasePool := (.leaf ⟨((8075, -2584, -5312), (-1880,
    7405, -6460), (5600, 6212, 5491)), 2, 5,
    10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0462 : BasePool := (.node gPool8p54_pool54_part_0460
    gPool8p54_pool54_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0463 : BasePool := (.leaf ⟨((-8435, 3292, 4256), (-2980,
    3731, -8792), (-4480, -8680, -2165)),
    2, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0464 : BasePool := (.leaf ⟨((9355, -440, -3520), (-3080,
    -5933, -7444), (-1760, 8044, -5683)), 2,
    5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0465 : BasePool := (.node gPool8p54_pool54_part_0463
    gPool8p54_pool54_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0466 : BasePool := (.node gPool8p54_pool54_part_0462
    gPool8p54_pool54_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0467 : BasePool := (.leaf ⟨((5965, 2176, -7732), (-3520,
    9365, -80), (7220, 2768,
    6349)), 2, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0468 : BasePool := (.leaf ⟨((-9205, 2768, 2776), (3440,
    9101, 2332), (-1880, 3100,
    -9325)), 2, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0469 : BasePool := (.node gPool8p54_pool54_part_0467
    gPool8p54_pool54_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0470 : BasePool := (.leaf ⟨((7445, -6016, -2912), (-1280,
    2995, -9460), (6560,
    7412, 1459)), 2, 6, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0471 : BasePool := (.leaf ⟨((4085, 2264, 8848), (7720,
    -6035, -2020), (4880, 7652,
    -4211)), 2, 6, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0472 : BasePool := (.node gPool8p54_pool54_part_0470
    gPool8p54_pool54_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0473 : BasePool := (.node gPool8p54_pool54_part_0469
    gPool8p54_pool54_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0474 : BasePool := (.node gPool8p54_pool54_part_0466
    gPool8p54_pool54_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0475 : BasePool := (.node gPool8p54_pool54_part_0459
    gPool8p54_pool54_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0476 : BasePool := (.leaf ⟨((1715, -1684, 9712), (-9580,
    -2605, 1240), (2320, -9512, -2059)), 2, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0477 : BasePool := (.leaf ⟨((2005, 7960, 5720), (-9800,
    1747,
    1004), (-200, -5804, 8147)), 2, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0478 : BasePool := (.node gPool8p54_pool54_part_0476
    gPool8p54_pool54_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0479 : BasePool := (.leaf ⟨((-3245, -2600, -9100),
    (-5720,
    8203, -304), (7540, 5104, -4147)), 2, 6, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0480 : BasePool := (.leaf ⟨((-755, 1060, 9920), (-4700,
    -8813,
    584), (8800, -4616, 1163)), 2, 6, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0481 : BasePool := (.node gPool8p54_pool54_part_0479
    gPool8p54_pool54_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0482 : BasePool := (.node gPool8p54_pool54_part_0478
    gPool8p54_pool54_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0483 : BasePool := (.leaf ⟨((1525, -6248, 7664),
    (8600, -2989, -4148), (4880, 7220, 4915)), 2, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0484 : BasePool := (.leaf ⟨((1235, 5144, -8492),
    (-8680, -3595, -3440), (-4820, 7792, 4019)), 2, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0485 : BasePool := (.node gPool8p54_pool54_part_0483
    gPool8p54_pool54_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0486 : BasePool := (.leaf ⟨((3115, 472,
    -9496), (6520, -7379, 1772), (-6920, -6740, -2605)), 2, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0487 : BasePool := (.leaf ⟨((-3245, -5900,
    7400), (6860, 3923, 6136), (-6520, 7064, 2773)), 2, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0488 : BasePool := (.node gPool8p54_pool54_part_0486
    gPool8p54_pool54_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0489 : BasePool := (.node gPool8p54_pool54_part_0485
    gPool8p54_pool54_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0490 : BasePool := (.node gPool8p54_pool54_part_0482
    gPool8p54_pool54_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0491 : BasePool := (.leaf ⟨((5381, 5908, 6020), (-8260,
    2245, 5180), (1708, -7756, 6085)), 3, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0492 : BasePool := (.leaf ⟨((-5485, 2020, 8120), (7132,
    -3949, 5800), (4376, 8968, 725)), 3, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0493 : BasePool := (.node gPool8p54_pool54_part_0491
    gPool8p54_pool54_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0494 : BasePool := (.leaf ⟨((4085, -5720, -7120), (728,
    -7571, 6500), (-9104, -3172, -2675)), 3, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0495 : BasePool := (.leaf ⟨((7237, -5884, -3620), (-1684,
    -6587, 7340), (-6700, -4700, -5755)), 3, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0496 : BasePool := (.node gPool8p54_pool54_part_0494
    gPool8p54_pool54_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0497 : BasePool := (.node gPool8p54_pool54_part_0493
    gPool8p54_pool54_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0498 : BasePool := (.leaf ⟨((-4435, 5320, 7220), (8968,
    2699, 3520), (-76, 8032, -5965)), 3, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0499 : BasePool := (.leaf ⟨((-1453, 1396, 9800), (6196,
    7853, -200), (-7720, 6040, -2005)), 3, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0500 : BasePool := (.node gPool8p54_pool54_part_0498
    gPool8p54_pool54_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0501 : BasePool := (.leaf ⟨((1267, 9056, 4060), (-5056,
    -2933, 8120), (8540, -3080, 4205)), 3, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0502 : BasePool := (.leaf ⟨((5125, -1900, 8380), (-8348,
    1211, 5380), (-2036, -9748, -965)), 3, 1, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0503 : BasePool := (.node gPool8p54_pool54_part_0501
    gPool8p54_pool54_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0504 : BasePool := (.node gPool8p54_pool54_part_0500
    gPool8p54_pool54_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0505 : BasePool := (.node gPool8p54_pool54_part_0497
    gPool8p54_pool54_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0506 : BasePool := (.node gPool8p54_pool54_part_0490
    gPool8p54_pool54_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0507 : BasePool := (.node gPool8p54_pool54_part_0475
    gPool8p54_pool54_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0508 : BasePool := (.node gPool8p54_pool54_part_0444
    gPool8p54_pool54_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0509 : BasePool := (.node gPool8p54_pool54_part_0381
    gPool8p54_pool54_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p54_pool54_part_0510 : BasePool := (.node gPool8p54_pool54_part_0254
    gPool8p54_pool54_part_0509)

/-- Generated certificate root. -/
noncomputable def pool54 : BasePool := gPool8p54_pool54_part_0510

theorem pool54_ok : poolValid 23 29 dirs23 dirs29 pool54 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
