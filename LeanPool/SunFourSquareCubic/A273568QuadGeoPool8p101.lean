/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p101 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool101` for the quad geo pool8p101 case. -/
noncomputable abbrev gPool8p101_pool101_part_0000 : BasePool := (.leaf ⟨((2605, 9320, -2540),
    (-2104,
    3115, 9272), (9428, -1880, 2771)), 3, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0001 : BasePool := (.leaf ⟨((-4085, 4880, -7720),
    (8848,
    4211,
    -2020), (2264, -7652, -6035)), 4, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0002 : BasePool := (.node gPool8p101_pool101_part_0000
    gPool8p101_pool101_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0003 : BasePool := (.leaf ⟨((-1715, 4480, 8780),
    (-6272,
    6379, -4480), (-7604, -6272, 1715)), 2, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0004 : BasePool := (.leaf ⟨((2995, -8240, -4820),
    (4528,
    -3221, 8320), (-8404, -4672, 2765)), 1, 1, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0005 : BasePool := (.node gPool8p101_pool101_part_0003
    gPool8p101_pool101_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0006 : BasePool := (.node gPool8p101_pool101_part_0002
    gPool8p101_pool101_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0007 : BasePool := (.leaf ⟨((-4045, -8980,
    1760), (-8084, 2605, -5288), (4288, -3560, -8309)), 1, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0008 : BasePool := (.leaf ⟨((3445, -6080,
    -7160), (1504, 7885, -5972), (9272, 980, 3629)), 1, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0009 : BasePool := (.node gPool8p101_pool101_part_0007
    gPool8p101_pool101_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0010 : BasePool := (.leaf ⟨((1235, -980,
    -9880), (9836, -1235, 1352), (-1352, -9880, 811)), 3, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0011 : BasePool := (.leaf ⟨((3451, -4060,
    8468), (-8468, 2555, 4676), (-4060, -8780, -2555)), 4, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0012 : BasePool := (.node gPool8p101_pool101_part_0010
    gPool8p101_pool101_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0013 : BasePool := (.node gPool8p101_pool101_part_0009
    gPool8p101_pool101_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0014 : BasePool := (.node gPool8p101_pool101_part_0006
    gPool8p101_pool101_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0015 : BasePool := (.leaf ⟨((469, 9320, 3608), (-9992,
    365, 356), (200, -3620, 9325)), 4, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0016 : BasePool := (.leaf ⟨((2995, 9440, -1420), (8800,
    -3307, -3424), (-3700, -224, -9293)), 4, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0017 : BasePool := (.node gPool8p101_pool101_part_0015
    gPool8p101_pool101_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0018 : BasePool := (.leaf ⟨((-8845, 1828, -4304),
    (-4060,
    -7571, 5128), (-2320, 6280, 7435)), 4, 6, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0019 : BasePool := (.leaf ⟨((-6451, 7568, -1100),
    (-6160,
    -5995, -5120), (-4532, -2624, 8525)), 2, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0020 : BasePool := (.node gPool8p101_pool101_part_0018
    gPool8p101_pool101_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0021 : BasePool := (.node gPool8p101_pool101_part_0017
    gPool8p101_pool101_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0022 : BasePool := (.leaf ⟨((3445, 6080, -7160),
    (-1504,
    7885, 5972), (9272, -980, 3629)), 3, 3, 2,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0023 : BasePool := (.leaf ⟨((1861, 8452, -5020),
    (-8180,
    4165, 3980), (5452, 3364, 7685)), 2, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0024 : BasePool := (.node gPool8p101_pool101_part_0022
    gPool8p101_pool101_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0025 : BasePool := (.leaf ⟨((-9787, 484, 2020), (1516,
    -4987, 8540), (1420, 8660, 4805)), 4, 1, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0026 : BasePool := (.leaf ⟨((-5653, -8240, 496),
    (-3440,
    1805, -9220), (7504, -5380, -3853)), 4, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0027 : BasePool := (.node gPool8p101_pool101_part_0025
    gPool8p101_pool101_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0028 : BasePool := (.node gPool8p101_pool101_part_0024
    gPool8p101_pool101_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0029 : BasePool := (.node gPool8p101_pool101_part_0021
    gPool8p101_pool101_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0030 : BasePool := (.node gPool8p101_pool101_part_0014
    gPool8p101_pool101_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0031 : BasePool := (.leaf ⟨((8645, 4060, 2980), (4468,
    -3451, -8260), (-2324, 8468,
    -4795)), 4, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0032 : BasePool := (.leaf ⟨((3947, 1280, -9104), (6080,
    -7795, 1540), (-6896, -6140,
    -3853)), 2, 2, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0033 : BasePool := (.node gPool8p101_pool101_part_0031
    gPool8p101_pool101_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0034 : BasePool := (.leaf ⟨((7795, 6020, -1760),
    (-5636,
    7955, 2248), (2752, -760,
    9589)), 3, 3, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0035 : BasePool := (.leaf ⟨((9325, 1880, 3100), (-2776,
    9205, 2768), (-2332, -3440, 9101)),
    3, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0036 : BasePool := (.node gPool8p101_pool101_part_0034
    gPool8p101_pool101_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0037 : BasePool := (.node gPool8p101_pool101_part_0033
    gPool8p101_pool101_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0038 : BasePool := (.leaf ⟨((-5365, 4280, 7280), (8120,
    245, 5840), (2320, 9040,
    -3605)), 1, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0039 : BasePool := (.leaf ⟨((-3879, -8250, -4122),
    (-3630,
    -2745, 8910), (-8478, 4950,
    -1929)), 0, 2, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0040 : BasePool := (.node gPool8p101_pool101_part_0038
    gPool8p101_pool101_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0041 : BasePool := (.leaf ⟨((3829, -1928, 9040), (6920,
    7085, -1420), (-6128,
    6796, 4045)), 1, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0042 : BasePool := (.leaf ⟨((-5261, 3520, -7748),
    (-2048,
    -9365, -2864), (-8260, 80,
    5645)), 1, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0043 : BasePool := (.node gPool8p101_pool101_part_0041
    gPool8p101_pool101_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0044 : BasePool := (.node gPool8p101_pool101_part_0040
    gPool8p101_pool101_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0045 : BasePool := (.node gPool8p101_pool101_part_0037
    gPool8p101_pool101_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0046 : BasePool := (.leaf ⟨((5755, -2540, 7780),
    (-1508,
    9019,
    4060), (-8044, -3508, 4805)), 1, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0047 : BasePool := (.leaf ⟨((-8435, -3164, -4352),
    (-2980,
    9485,
    -1120), (4480, 352, -8939)), 1, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0048 : BasePool := (.node gPool8p101_pool101_part_0046
    gPool8p101_pool101_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0049 : BasePool := (.leaf ⟨((-2995, 8240, 4820),
    (-6800,
    -5387, 4984), (6700, -1784, 7213)), 1, 5, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0050 : BasePool := (.leaf ⟨((9355, -440, 3520), (-3080,
    -5933,
    7444), (1760, -8044, -5683)), 1, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0051 : BasePool := (.node gPool8p101_pool101_part_0049
    gPool8p101_pool101_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0052 : BasePool := (.node gPool8p101_pool101_part_0048
    gPool8p101_pool101_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0053 : BasePool := (.leaf ⟨((1555, -3560, -9220),
    (7528, -5621, 3440), (-6404, -7472, 1805)), 2, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0054 : BasePool := (.leaf ⟨((571, 1828, -9820), (9580,
    -2885, 20), (-2828, -9404, -1915)), 2, 1, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0055 : BasePool := (.node gPool8p101_pool101_part_0053
    gPool8p101_pool101_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0056 : BasePool := (.leaf ⟨((-1229, -9920, 428),
    (4928, -235, 8704), (-8620, 1280, 4915)), 2, 2, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0057 : BasePool := (.leaf ⟨((6451, 6160, 4532), (-7568,
    5995, 2624), (-1100, -5120, 8525)), 2, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0058 : BasePool := (.node gPool8p101_pool101_part_0056
    gPool8p101_pool101_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0059 : BasePool := (.node gPool8p101_pool101_part_0055
    gPool8p101_pool101_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0060 : BasePool := (.node gPool8p101_pool101_part_0052
    gPool8p101_pool101_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0061 : BasePool := (.node gPool8p101_pool101_part_0045
    gPool8p101_pool101_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0062 : BasePool := (.node gPool8p101_pool101_part_0030
    gPool8p101_pool101_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0063 : BasePool := (.leaf ⟨((1555, 9220, 3560), (-6404,
    -1805, 7472), (7528, -3440, 5621)), 2, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0064 : BasePool := (.leaf ⟨((2995, -1280, -9460),
    (-6016,
    7445, -2912), (7412, 6560, 1459)), 2, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0065 : BasePool := (.node gPool8p101_pool101_part_0063
    gPool8p101_pool101_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0066 : BasePool := (.leaf ⟨((5381, -2380, 8092), (8092,
    4165, -4156), (-2380, 8780, 4165)), 2, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0067 : BasePool := (.leaf ⟨((6955, 1960, 6920), (-1352,
    9811, -1420), (-7064, 52, 7085)), 2, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0068 : BasePool := (.node gPool8p101_pool101_part_0066
    gPool8p101_pool101_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0069 : BasePool := (.node gPool8p101_pool101_part_0065
    gPool8p101_pool101_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0070 : BasePool := (.leaf ⟨((-3781, -892, 9220),
    (-3700,
    9275, -620), (-8492, -3644, -3835)), 2, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0071 : BasePool := (.leaf ⟨((-6931, 4808, 5380), (5800,
    -725, 8120), (4292, 8744, -2285)), 2, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0072 : BasePool := (.node gPool8p101_pool101_part_0070
    gPool8p101_pool101_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0073 : BasePool := (.leaf ⟨((2059, -1712, -9640),
    (2320,
    -9485, 2180), (-9512, -2684, -1555)), 2, 4, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0074 : BasePool := (.leaf ⟨((5299, -3568, -7700),
    (-560,
    -9205, 3880), (-8468, -1624, -5075)), 3, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0075 : BasePool := (.node gPool8p101_pool101_part_0073
    gPool8p101_pool101_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0076 : BasePool := (.node gPool8p101_pool101_part_0072
    gPool8p101_pool101_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0077 : BasePool := (.node gPool8p101_pool101_part_0069
    gPool8p101_pool101_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0078 : BasePool := (.leaf ⟨((7379, 6472, 1940), (3160,
    -5845, 7480), (5972, -4904, -6355)),
    3, 1, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0079 : BasePool := (.leaf ⟨((3245, 9460, -280), (9332,
    -3149, 1760), (1576, -832, -9845)), 3, 1,
    18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0080 : BasePool := (.node gPool8p101_pool101_part_0078
    gPool8p101_pool101_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0081 : BasePool := (.leaf ⟨((-773, 836, 9940), (9836,
    1723, 620), (-1660, 9820, -955)), 3, 1,
    20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0082 : BasePool := (.leaf ⟨((3115, -3880, 8680),
    (-6328,
    5971, 4940), (-7096, -7028, -595)), 3, 1, 24,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0083 : BasePool := (.node gPool8p101_pool101_part_0081
    gPool8p101_pool101_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0084 : BasePool := (.node gPool8p101_pool101_part_0080
    gPool8p101_pool101_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0085 : BasePool := (.leaf ⟨((-6317, -6280, -4556),
    (200,
    -6005, 8000), (-7756, 4960, 3917)),
    3, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0086 : BasePool := (.leaf ⟨((2605, 620, 9640), (-8236,
    -5075, 2552), (5048, -8600, -811)), 3, 2,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0087 : BasePool := (.node gPool8p101_pool101_part_0085
    gPool8p101_pool101_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0088 : BasePool := (.leaf ⟨((5621, -3560, 7472), (7528,
    -1555, -6404), (3440, 9220, 1805)), 3,
    3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0089 : BasePool := (.leaf ⟨((7237, 3620, 5884), (6700,
    -5755, -4700), (1684, 7340, -6587)), 3, 3, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0090 : BasePool := (.node gPool8p101_pool101_part_0088
    gPool8p101_pool101_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0091 : BasePool := (.node gPool8p101_pool101_part_0087
    gPool8p101_pool101_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0092 : BasePool := (.node gPool8p101_pool101_part_0084
    gPool8p101_pool101_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0093 : BasePool := (.node gPool8p101_pool101_part_0077
    gPool8p101_pool101_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0094 : BasePool := (.leaf ⟨((5741, -4388, 6920),
    (-7580,
    365, 6520), (-3112,
    -8984, -3115)), 3, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0095 : BasePool := (.leaf ⟨((965, -4220, 9020), (9932,
    -251, -1180), (724, 9068,
    4165)), 3, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0096 : BasePool := (.node gPool8p101_pool101_part_0094
    gPool8p101_pool101_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0097 : BasePool := (.leaf ⟨((4525, -3700, -8120),
    (5452,
    -6061, 5800), (-7064,
    -7048, -725)), 3, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0098 : BasePool := (.leaf ⟨((6917, -356, 7220), (-3244,
    -9083, 2660), (6460, -4180,
    -6395)), 3, 4, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0099 : BasePool := (.node gPool8p101_pool101_part_0097
    gPool8p101_pool101_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0100 : BasePool := (.node gPool8p101_pool101_part_0096
    gPool8p101_pool101_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0101 : BasePool := (.leaf ⟨((4045, -4288, -8084),
    (1760,
    -8309, 5288),
    (-8980, -3560, -2605)), 3, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0102 : BasePool := (.leaf ⟨((2605, 9428, 2104), (2540,
    -2771, 9272), (9320,
    -1880, -3115)), 3, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0103 : BasePool := (.node gPool8p101_pool101_part_0101
    gPool8p101_pool101_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0104 : BasePool := (.leaf ⟨((-3725, 3392, 8644),
    (-4000,
    7819, -4792),
    (-8380, -5240, -1555)), 3, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0105 : BasePool := (.leaf ⟨((4885, -5536, -6752),
    (8480,
    1165, 5180),
    (-2080, -8252, 5261)), 3, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0106 : BasePool := (.node gPool8p101_pool101_part_0104
    gPool8p101_pool101_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0107 : BasePool := (.node gPool8p101_pool101_part_0103
    gPool8p101_pool101_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0108 : BasePool := (.node gPool8p101_pool101_part_0100
    gPool8p101_pool101_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0109 : BasePool := (.leaf ⟨((-9395, -2320, -2540),
    (-3440, 6293, 6976), (-20, 7424, -6707)), 3, 6, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0110 : BasePool := (.leaf ⟨((2059, -7888, -5800),
    (8240,
    -1805, 5380), (-5288, -5884, 6125)), 4, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0111 : BasePool := (.node gPool8p101_pool101_part_0109
    gPool8p101_pool101_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0112 : BasePool := (.leaf ⟨((6379, -4480, 6272),
    (-6272, 1715, 7604), (-4480, -8780, -1715)), 4, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0113 : BasePool := (.leaf ⟨((827, 2020, -9764),
    (-9580, -2555, -1340), (-2764, 9460, 1723)), 4, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0114 : BasePool := (.node gPool8p101_pool101_part_0112
    gPool8p101_pool101_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0115 : BasePool := (.node gPool8p101_pool101_part_0111
    gPool8p101_pool101_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0116 : BasePool := (.leaf ⟨((6523,
    836, -7540), (7564, -1477, 6380), (-580, -9860, -1595)), 4, 4, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0117 : BasePool := (.leaf ⟨((389, -1652,
    -9860), (8380, 5435, -580), (5452, -8236, 1595)), 4, 4, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0118 : BasePool := (.node gPool8p101_pool101_part_0116
    gPool8p101_pool101_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0119 : BasePool := (.leaf ⟨((3829, 1928,
    -9040), (-6920, 7085, -1420), (6128, 6796, 4045)), 4, 4, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0120 : BasePool := (.leaf ⟨((-5995, 6160,
    -5120), (-400, 6157, 7876), (8000, 4924, -3443)), 4, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0121 : BasePool := (.node gPool8p101_pool101_part_0119
    gPool8p101_pool101_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0122 : BasePool := (.node gPool8p101_pool101_part_0118
    gPool8p101_pool101_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0123 : BasePool := (.node gPool8p101_pool101_part_0115
    gPool8p101_pool101_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0124 : BasePool := (.node gPool8p101_pool101_part_0108
    gPool8p101_pool101_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0125 : BasePool := (.node gPool8p101_pool101_part_0093
    gPool8p101_pool101_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0126 : BasePool := (.node gPool8p101_pool101_part_0062
    gPool8p101_pool101_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0127 : BasePool := (.leaf ⟨((-4045, -8240, -3980),
    (-9040,
    2923, 3136), (-1420, 4864,
    -8627)), 4, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0128 : BasePool := (.leaf ⟨((-1363, 1484, 9800),
    (-5684,
    7987, -2000), (-8120, -5840,
    -245)), 1, 4, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0129 : BasePool := (.node gPool8p101_pool101_part_0127
    gPool8p101_pool101_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0130 : BasePool := (.leaf ⟨((-3973, -8236, -4060),
    (7036,
    -5573, 4420), (-5900,
    -1100, 8005)), 1, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0131 : BasePool := (.leaf ⟨((5837, -3916, -7120),
    (3916,
    9037, -1760), (7120,
    -1760, 6805)), 1, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0132 : BasePool := (.node gPool8p101_pool101_part_0130
    gPool8p101_pool101_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0133 : BasePool := (.node gPool8p101_pool101_part_0129
    gPool8p101_pool101_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0134 : BasePool := (.leaf ⟨((4147, 1504, -8980), (6496,
    -7403,
    1760), (-6380, -6560, -4045)), 2, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0135 : BasePool := (.leaf ⟨((-7819, 3392, -5240),
    (-4000,
    3725,
    8380), (4792, 8644, -1555)), 2, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0136 : BasePool := (.node gPool8p101_pool101_part_0134
    gPool8p101_pool101_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0137 : BasePool := (.leaf ⟨((-7099, 6332, 3100),
    (-6740,
    -4805, -5620), (-2068, -6076, 7675)), 2, 4, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0138 : BasePool := (.leaf ⟨((4795, 7108, 5156), (7340,
    -6469, 2092), (4820, 2780, -8315)), 2, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0139 : BasePool := (.node gPool8p101_pool101_part_0137
    gPool8p101_pool101_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0140 : BasePool := (.node gPool8p101_pool101_part_0136
    gPool8p101_pool101_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0141 : BasePool := (.node gPool8p101_pool101_part_0133
    gPool8p101_pool101_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0142 : BasePool := (.leaf ⟨((-5387,
    8240, -1784), (-6800, -2995, 6700), (4984, 4820, 7213)), 3, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0143 : BasePool := (.leaf ⟨((5893, 7676,
    -2540), (3476, -5243, -7780), (-7300, 3700, -5755)), 3, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0144 : BasePool := (.node gPool8p101_pool101_part_0142
    gPool8p101_pool101_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0145 : BasePool := (.leaf ⟨((6931,
    4292, 5800), (-4540, 8845, -1120), (-5608, -1856, 8075)), 3, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0146 : BasePool := (.leaf ⟨((2299, 3668,
    9020), (-2780, -8635, 4220), (9332, -3476, -965)), 4, 4, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0147 : BasePool := (.node gPool8p101_pool101_part_0145
    gPool8p101_pool101_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0148 : BasePool := (.node gPool8p101_pool101_part_0144
    gPool8p101_pool101_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0149 : BasePool := (.leaf ⟨((1675, 9352, 3136), (-9800,
    1939, -548), (-1120, -2980, 9485)), 1, 5, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0150 : BasePool := (.leaf ⟨((-3949, 5800, -7132),
    (-8968,
    -725, 4376), (2020, 8120, 5485)), 3, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0151 : BasePool := (.node gPool8p101_pool101_part_0149
    gPool8p101_pool101_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0152 : BasePool := (.leaf ⟨((-3595, -8680, -3440),
    (5144,
    1235, -8492), (7792, -4820, 4019)), 2, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0153 : BasePool := (.leaf ⟨((9205, -40, -3920), (-40,
    10003, -196), (3920, 196, 9203)), 3, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0154 : BasePool := (.node gPool8p101_pool101_part_0152
    gPool8p101_pool101_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0155 : BasePool := (.node gPool8p101_pool101_part_0151
    gPool8p101_pool101_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0156 : BasePool := (.node gPool8p101_pool101_part_0148
    gPool8p101_pool101_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0157 : BasePool := (.node gPool8p101_pool101_part_0141
    gPool8p101_pool101_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0158 : BasePool := (.leaf ⟨((4595, -2960, -8380),
    (-3280,
    8203, -4696), (8260, 4904, 2797)), 3, 5,
    21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0159 : BasePool := (.leaf ⟨((-6101, -1240, 7832),
    (-2632,
    -9005, -3476), (7480, -4180, 5165)), 4, 2, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0160 : BasePool := (.node gPool8p101_pool101_part_0158
    gPool8p101_pool101_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0161 : BasePool := (.leaf ⟨((4743, -4410, 7626),
    (-7074,
    3255, 6282), (-5250, -8370, -1575)), 0, 3,
    18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0162 : BasePool := (.leaf ⟨((-6469, 5300, 5492), (-892,
    -7675, 6356), (7580, 3620, 5435)), 1, 3, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0163 : BasePool := (.node gPool8p101_pool101_part_0161
    gPool8p101_pool101_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0164 : BasePool := (.node gPool8p101_pool101_part_0160
    gPool8p101_pool101_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0165 : BasePool := (.leaf ⟨((6149, 3380, -7132), (7868,
    -1915, 5876), (620, -9220, -3835)),
    1, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0166 : BasePool := (.leaf ⟨((3323, 3500, -8764),
    (-9380,
    2245, -2660), (1036, 9100, 4027)), 1, 3,
    8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0167 : BasePool := (.node gPool8p101_pool101_part_0165
    gPool8p101_pool101_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0168 : BasePool := (.leaf ⟨((365, -6520, 7580), (8984,
    -3115, -3112), (4388, 6920, 5741)), 1, 3,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0169 : BasePool := (.leaf ⟨((-3307, 4640, -8224),
    (-1120,
    -8845, -4540), (-9376, -580, 3443)), 1, 3, 23,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0170 : BasePool := (.node gPool8p101_pool101_part_0168
    gPool8p101_pool101_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0171 : BasePool := (.node gPool8p101_pool101_part_0167
    gPool8p101_pool101_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0172 : BasePool := (.node gPool8p101_pool101_part_0164
    gPool8p101_pool101_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0173 : BasePool := (.leaf ⟨((-7405, 1880, -6460),
    (5240,
    7637, -3784), (4220, -6184,
    -6637)), 1, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0174 : BasePool := (.leaf ⟨((6157, -7424, 2660),
    (-2176,
    -4843, -8480), (7580, 4640,
    -4595)), 2, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0175 : BasePool := (.node gPool8p101_pool101_part_0173
    gPool8p101_pool101_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0176 : BasePool := (.leaf ⟨((-6317, -4556, -6280),
    (7756,
    -3917, -4960), (-200,
    -8000, 6005)), 2, 1, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0177 : BasePool := (.leaf ⟨((3445, -6080, 7160), (1504,
    7885, 5972), (-9272, -980,
    3629)), 2, 2, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0178 : BasePool := (.node gPool8p101_pool101_part_0176
    gPool8p101_pool101_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0179 : BasePool := (.node gPool8p101_pool101_part_0175
    gPool8p101_pool101_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0180 : BasePool := (.leaf ⟨((-365, 6280, -7780),
    (-2696,
    7435, 6128), (9628,
    2320, 1421)), 2, 3, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0181 : BasePool := (.leaf ⟨((6443, -3560, 6776),
    (-6280,
    2605, 7340), (-4376, -8980,
    -557)), 3, 3, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0182 : BasePool := (.node gPool8p101_pool101_part_0180
    gPool8p101_pool101_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0183 : BasePool := (.leaf ⟨((5755, 3620, -7340),
    (-6700,
    7237, -1684), (4700,
    5884, 6587)), 3, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0184 : BasePool := (.leaf ⟨((395, -9920, -1240), (4960,
    -883, 8644), (-8680, -956,
    4883)), 3, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0185 : BasePool := (.node gPool8p101_pool101_part_0183
    gPool8p101_pool101_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0186 : BasePool := (.node gPool8p101_pool101_part_0182
    gPool8p101_pool101_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0187 : BasePool := (.node gPool8p101_pool101_part_0179
    gPool8p101_pool101_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0188 : BasePool := (.node gPool8p101_pool101_part_0172
    gPool8p101_pool101_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0189 : BasePool := (.node gPool8p101_pool101_part_0157
    gPool8p101_pool101_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0190 : BasePool := (.leaf ⟨((-5365, 7624, -3632),
    (8120, 3475, -4700), (-2320, -5468, -8051)), 4, 6, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0191 : BasePool := (.leaf ⟨((1235, 5144, 8492),
    (-8680, -3595, 3440), (4820, -7792, 4019)), 1, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0192 : BasePool := (.node gPool8p101_pool101_part_0190
    gPool8p101_pool101_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0193 : BasePool := (.leaf ⟨((3653, 1004,
    -9260), (7004, -6853, 2020), (-6140, -7220, -3205)), 2, 1, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0194 : BasePool := (.leaf ⟨((6835, -7220,
    -1120), (-6196, -4915, -6128), (3872, 4880, -7829)), 2, 2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0195 : BasePool := (.node gPool8p101_pool101_part_0193
    gPool8p101_pool101_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0196 : BasePool := (.node gPool8p101_pool101_part_0192
    gPool8p101_pool101_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0197 : BasePool := (.leaf ⟨((-5683, 1760, 8044), (3520,
    9355, 440), (-7444, 3080, -5933)), 2, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0198 : BasePool := (.leaf ⟨((6293,
    -6976, 3440), (7424, 6707, 20), (-2320, 2540, 9395)), 1, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0199 : BasePool := (.node gPool8p101_pool101_part_0197
    gPool8p101_pool101_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0200 : BasePool := (.leaf ⟨((-9275,
    2380, -2900), (1724, -4165, -8932), (-3332, -8780, 3451)), 1, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0201 : BasePool := (.leaf ⟨((5365, 3016,
    7888), (7480, -6035, -2780), (3920, 7388, -5491)), 1, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0202 : BasePool := (.node gPool8p101_pool101_part_0200
    gPool8p101_pool101_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0203 : BasePool := (.node gPool8p101_pool101_part_0199
    gPool8p101_pool101_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0204 : BasePool := (.node gPool8p101_pool101_part_0196
    gPool8p101_pool101_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0205 : BasePool := (.leaf ⟨((-9205, 2768, -2776),
    (3440,
    9101, -2332), (1880, -3100, -9325)), 1, 5, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0206 : BasePool := (.leaf ⟨((-6085, -1708, -7756),
    (-6020,
    -5381, 5908), (-5180, 8260, 2245)), 1, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0207 : BasePool := (.node gPool8p101_pool101_part_0205
    gPool8p101_pool101_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0208 : BasePool := (.leaf ⟨((-133, -5644, 8260),
    (-4156,
    -7483, -5180), (9100, -3500, -2245)), 2, 1, 14,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0209 : BasePool := (.leaf ⟨((-6667, 944, -7400), (5744,
    -5683, -5900), (-4760, -8180, 3245)), 2, 1, 23,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0210 : BasePool := (.node gPool8p101_pool101_part_0208
    gPool8p101_pool101_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0211 : BasePool := (.node gPool8p101_pool101_part_0207
    gPool8p101_pool101_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0212 : BasePool := (.leaf ⟨((5845, -4088, 7016), (-40,
    -8659, -5012), (8120, 2900, -5075)),
    2, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0213 : BasePool := (.leaf ⟨((-2555, -6356, 7292),
    (-6820,
    -4165, -6020), (6860, -6508, -3269)), 2,
    5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0214 : BasePool := (.node gPool8p101_pool101_part_0212
    gPool8p101_pool101_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0215 : BasePool := (.leaf ⟨((-3725, -3392, -8644),
    (4000,
    7819, -4792), (8380, -5240,
    -1555)), 2, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0216 : BasePool := (.leaf ⟨((4885, 5536, 6752), (-8480,
    1165, 5180), (2080, -8252,
    5261)), 2, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0217 : BasePool := (.node gPool8p101_pool101_part_0215
    gPool8p101_pool101_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0218 : BasePool := (.node gPool8p101_pool101_part_0214
    gPool8p101_pool101_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0219 : BasePool := (.node gPool8p101_pool101_part_0211
    gPool8p101_pool101_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0220 : BasePool := (.node gPool8p101_pool101_part_0204
    gPool8p101_pool101_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0221 : BasePool := (.leaf ⟨((5125, -596, -8572),
    (-5380,
    -8005, -2660), (-6700, 5972, -4421)), 2, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0222 : BasePool := (.leaf ⟨((5845, 4840, -6520),
    (-7480,
    83,
    -6644), (-3160, 8756, 3667)), 2, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0223 : BasePool := (.node gPool8p101_pool101_part_0221
    gPool8p101_pool101_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0224 : BasePool := (.leaf ⟨((5125, -1900, -8380),
    (-8348,
    1211, -5380), (2036, 9748, -965)), 4, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0225 : BasePool := (.leaf ⟨((-1453, 1396, -9800),
    (6196,
    7853,
    200), (7720, -6040, -2005)), 4, 1, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0226 : BasePool := (.node gPool8p101_pool101_part_0224
    gPool8p101_pool101_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0227 : BasePool := (.node gPool8p101_pool101_part_0223
    gPool8p101_pool101_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0228 : BasePool := (.leaf ⟨((9797, 196, 2020), (596,
    -9797, -1940), (1940, 2020, -9605)), 4, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0229 : BasePool := (.leaf ⟨((307, -6700, 7424), (-9260,
    -2995, -2320), (3776, -6800, -6293)), 4, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0230 : BasePool := (.node gPool8p101_pool101_part_0228
    gPool8p101_pool101_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0231 : BasePool := (.leaf ⟨((-5683, -1760, 8044),
    (-3520, 9355, -440), (-7444, -3080, -5933)), 4, 3, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0232 : BasePool := (.leaf ⟨((-725, 4808, 8744),
    (-5800, 6931, -4292), (-8120, -5380, 2285)), 4, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0233 : BasePool := (.node gPool8p101_pool101_part_0231
    gPool8p101_pool101_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0234 : BasePool := (.node gPool8p101_pool101_part_0230
    gPool8p101_pool101_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0235 : BasePool := (.node gPool8p101_pool101_part_0227
    gPool8p101_pool101_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0236 : BasePool := (.leaf ⟨((-2605, 1492, 9544), (8660,
    -4019, 2992), (4280, 9040, -245)), 4, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0237 : BasePool := (.leaf ⟨((7685, 1324, 6268), (-580,
    -9605, 2740), (6380, -2468, -7301)), 4, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0238 : BasePool := (.node gPool8p101_pool101_part_0236
    gPool8p101_pool101_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0239 : BasePool := (.leaf ⟨((5555, 3520, 7540), (-8320,
    2197, 5104), (140, -9104, 4147)), 4, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0240 : BasePool := (.leaf ⟨((8645, -2980, -4060),
    (2324,
    -4795, 8468), (-4468, -8260, -3451)), 1, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0241 : BasePool := (.node gPool8p101_pool101_part_0239
    gPool8p101_pool101_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0242 : BasePool := (.node gPool8p101_pool101_part_0238
    gPool8p101_pool101_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0243 : BasePool := (.leaf ⟨((5125, 7444, 4292), (8380,
    -5435, -580), (1900, 3892, -9019)), 2, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0244 : BasePool := (.leaf ⟨((-9205, 3440, -1880),
    (3440,
    4787, -8084), (-1880, -8084, -5587)), 2, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0245 : BasePool := (.node gPool8p101_pool101_part_0243
    gPool8p101_pool101_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0246 : BasePool := (.leaf ⟨((-5075, -1928, -8404),
    (-5800,
    7979, 1672), (6380, 5720, -5165)), 2, 5, 14,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0247 : BasePool := (.leaf ⟨((5075, 812, 8584), (7700,
    -4909, -4088), (3880, 8680, -3115)), 2, 6, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0248 : BasePool := (.node gPool8p101_pool101_part_0246
    gPool8p101_pool101_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0249 : BasePool := (.node gPool8p101_pool101_part_0245
    gPool8p101_pool101_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0250 : BasePool := (.node gPool8p101_pool101_part_0242
    gPool8p101_pool101_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0251 : BasePool := (.node gPool8p101_pool101_part_0235
    gPool8p101_pool101_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0252 : BasePool := (.node gPool8p101_pool101_part_0220
    gPool8p101_pool101_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0253 : BasePool := (.node gPool8p101_pool101_part_0189
    gPool8p101_pool101_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0254 : BasePool := (.node gPool8p101_pool101_part_0126
    gPool8p101_pool101_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0255 : BasePool := (.leaf ⟨((-5365, 1352, -8336),
    (-8120, -3539, 4652), (-2320, 9260, 2995)), 2, 6, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0256 : BasePool := (.leaf ⟨((-5995, 5120, 6160),
    (-8000, -3443, -4924), (-400, -7876, 6157)), 2, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0257 : BasePool := (.node gPool8p101_pool101_part_0255
    gPool8p101_pool101_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0258 : BasePool := (.leaf ⟨((5845, 4840,
    6520), (-7480, 83, 6644), (3160, -8756, 3667)), 1, 5, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0259 : BasePool := (.leaf ⟨((3725, -7900, 4880),
    (8380, 5125, 1900), (-4000, 3380, 8525)), 1, 0, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0260 : BasePool := (.node gPool8p101_pool101_part_0258
    gPool8p101_pool101_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0261 : BasePool := (.node gPool8p101_pool101_part_0257
    gPool8p101_pool101_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0262 : BasePool := (.leaf ⟨((6469, 892,
    -7580), (5300, -7675, 3620), (-5492, -6356, -5435)), 1, 1, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0263 : BasePool := (.leaf ⟨((-3947, -2960,
    -8704), (2320, 8845, -4060), (8896, -3620, -2803)), 2, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0264 : BasePool := (.node gPool8p101_pool101_part_0262
    gPool8p101_pool101_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0265 : BasePool := (.leaf ⟨((-8645,
    -4820, 1460), (-4540, 6203, -6404), (2180, -6196, -7547)), 2, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0266 : BasePool := (.leaf ⟨((-7435,
    -6280, -2320), (-2696, -365, 9628), (-6128, 7780, -1421)), 1, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0267 : BasePool := (.node gPool8p101_pool101_part_0265
    gPool8p101_pool101_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0268 : BasePool := (.node gPool8p101_pool101_part_0264
    gPool8p101_pool101_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0269 : BasePool := (.node gPool8p101_pool101_part_0261
    gPool8p101_pool101_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0270 : BasePool := (.leaf ⟨((6635, -5680, -4880),
    (-2416,
    -7795, 5788), (-7088, -2660, -6541)), 2, 3, 22,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0271 : BasePool := (.leaf ⟨((-9293, -224, 3700), (3424,
    3307, 8800), (-1420, 9440, -2995)), 1, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0272 : BasePool := (.node gPool8p101_pool101_part_0270
    gPool8p101_pool101_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0273 : BasePool := (.leaf ⟨((-9461, -3248, -200),
    (-2960,
    8845, -3620), (1352, -3364, -9325)), 1, 1, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0274 : BasePool := (.leaf ⟨((5069, -3700, -7792),
    (8308,
    4525, 3256), (2320, -8120, 5365)), 1, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0275 : BasePool := (.node gPool8p101_pool101_part_0273
    gPool8p101_pool101_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0276 : BasePool := (.node gPool8p101_pool101_part_0272
    gPool8p101_pool101_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0277 : BasePool := (.leaf ⟨((-1235, 8680, -4820),
    (-5144,
    3595, 7792), (8492, 3440, 4019)), 1, 3,
    22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0278 : BasePool := (.leaf ⟨((-2803, 3620, -8896),
    (-4060,
    -8845, -2320), (-8704, 2960, 3947)), 1, 3, 24,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0279 : BasePool := (.node gPool8p101_pool101_part_0277
    gPool8p101_pool101_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0280 : BasePool := (.leaf ⟨((-1291, 4088, -9040),
    (-4360,
    7955, 4220), (8912, 4484, 755)), 1, 4, 5,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0281 : BasePool := (.leaf ⟨((-7283, -4256, 5380),
    (-6656,
    6283, -4040), (-1660, -6520, -7405)), 1, 4, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0282 : BasePool := (.node gPool8p101_pool101_part_0280
    gPool8p101_pool101_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0283 : BasePool := (.node gPool8p101_pool101_part_0279
    gPool8p101_pool101_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0284 : BasePool := (.node gPool8p101_pool101_part_0276
    gPool8p101_pool101_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0285 : BasePool := (.node gPool8p101_pool101_part_0269
    gPool8p101_pool101_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0286 : BasePool := (.leaf ⟨((-245, -2000, -9800),
    (-6160,
    -7693, 1724),
    (-7880, 6076, -1043)), 1, 6, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0287 : BasePool := (.leaf ⟨((245, -6640, 7480), (2608,
    -7181, -6460),
    (9656, 2108, 1555)), 2, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0288 : BasePool := (.node gPool8p101_pool101_part_0286
    gPool8p101_pool101_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0289 : BasePool := (.leaf ⟨((2059, -5288, 8240), (5800,
    -6125, -5380),
    (7888, 5884, 1805)), 2, 1, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0290 : BasePool := (.leaf ⟨((2699, -8968, 3520),
    (-5320,
    -4435, -7220),
    (8032, 76, -5965)), 2, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0291 : BasePool := (.node gPool8p101_pool101_part_0289
    gPool8p101_pool101_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0292 : BasePool := (.node gPool8p101_pool101_part_0288
    gPool8p101_pool101_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0293 : BasePool := (.leaf ⟨((3451, 4060, 8468), (8468,
    2555,
    -4676), (-4060, 8780, -2555)), 2, 2, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0294 : BasePool := (.leaf ⟨((-5587, 1880, -8084),
    (1880,
    -9205,
    -3440), (-8084, -3440, 4787)), 2, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0295 : BasePool := (.node gPool8p101_pool101_part_0293
    gPool8p101_pool101_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0296 : BasePool := (.leaf ⟨((2797, 3304, 9020), (2696,
    8747, -4040), (-9220, 3560, 1555)), 2, 4, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0297 : BasePool := (.leaf ⟨((2885, -5764, -7652),
    (-8620,
    1925,
    -4700), (4180, 7948, -4411)), 2, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0298 : BasePool := (.node gPool8p101_pool101_part_0296
    gPool8p101_pool101_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0299 : BasePool := (.node gPool8p101_pool101_part_0295
    gPool8p101_pool101_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0300 : BasePool := (.node gPool8p101_pool101_part_0292
    gPool8p101_pool101_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0301 : BasePool := (.leaf ⟨((-3445, -1504,
    -9272), (-6080, 7885, 980), (7160, 5972, -3629)), 2, 5, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0302 : BasePool := (.leaf ⟨((-2605, -8620,
    4360), (6740, 1613, 7216), (-6920, 4816, 5387)), 2, 6, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0303 : BasePool := (.node gPool8p101_pool101_part_0301
    gPool8p101_pool101_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0304 : BasePool := (.leaf ⟨((7163, 4060,
    -5684), (-980, 8645, 4940), (6916, -2980, 6587)), 4, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0305 : BasePool := (.leaf ⟨((1901, -668, -9800),
    (9820, 365, 1880), (232, -9976, 725)), 4, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0306 : BasePool := (.node gPool8p101_pool101_part_0304
    gPool8p101_pool101_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0307 : BasePool := (.node gPool8p101_pool101_part_0303
    gPool8p101_pool101_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0308 : BasePool := (.leaf ⟨((-3445, 4360,
    8320), (568, -8749, 4820), (9376, 2132, 2765)), 4, 4, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0309 : BasePool := (.leaf ⟨((-4435, 2584, -8588),
    (5320, -6955, -4840), (-7220, -6712, 1709)), 4, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0310 : BasePool := (.node gPool8p101_pool101_part_0308
    gPool8p101_pool101_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0311 : BasePool := (.leaf ⟨((-5965, -4880,
    -6380), (-3664, 8725, -3248), (7148, 400, -6989)), 4, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0312 : BasePool := (.leaf ⟨((-6283, -4256,
    6520), (6656, -7283, 1660), (4040, 5380, 7405)), 4, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0313 : BasePool := (.node gPool8p101_pool101_part_0311
    gPool8p101_pool101_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0314 : BasePool := (.node gPool8p101_pool101_part_0310
    gPool8p101_pool101_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0315 : BasePool := (.node gPool8p101_pool101_part_0307
    gPool8p101_pool101_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0316 : BasePool := (.node gPool8p101_pool101_part_0300
    gPool8p101_pool101_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0317 : BasePool := (.node gPool8p101_pool101_part_0285
    gPool8p101_pool101_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0318 : BasePool := (.leaf ⟨((2605, -5932, -7624),
    (7340,
    6349, -2432), (6280, -4960, 6005)), 4, 6,
    23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0319 : BasePool := (.leaf ⟨((-6635, -1616, 7312),
    (-2320,
    -8845, -4060), (7120, -4388, 5491)), 1, 5, 9,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0320 : BasePool := (.node gPool8p101_pool101_part_0318
    gPool8p101_pool101_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0321 : BasePool := (.leaf ⟨((-9225, 3258, 2094), (3870,
    7545, 5310), (150, 5706, -8217)), 0, 5, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0322 : BasePool := (.leaf ⟨((5555, 140, -8320), (1268,
    -9901, 680), (-8224, -1432, -5515)), 1, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0323 : BasePool := (.node gPool8p101_pool101_part_0321
    gPool8p101_pool101_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0324 : BasePool := (.node gPool8p101_pool101_part_0320
    gPool8p101_pool101_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0325 : BasePool := (.leaf ⟨((7163, -4060, 5684), (980,
    8645, 4940), (-6916, -2980, 6587)), 1, 2, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0326 : BasePool := (.leaf ⟨((-1459, 2912, -9460),
    (-6560,
    -7445, -1280), (-7412, 6016, 2995)), 1, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0327 : BasePool := (.node gPool8p101_pool101_part_0325
    gPool8p101_pool101_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0328 : BasePool := (.leaf ⟨((6131, -1408, -7780),
    (1760,
    -9355, 3080), (-7708, -3256, -5485)), 1, 4, 14,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0329 : BasePool := (.leaf ⟨((-8845, -3760, 2780),
    (2320,
    -8693, -4376), (4060, -3224, 8557)), 1, 6, 8,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0330 : BasePool := (.node gPool8p101_pool101_part_0328
    gPool8p101_pool101_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0331 : BasePool := (.node gPool8p101_pool101_part_0327
    gPool8p101_pool101_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0332 : BasePool := (.node gPool8p101_pool101_part_0324
    gPool8p101_pool101_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0333 : BasePool := (.leaf ⟨((-9845, -1760, 280),
    (-1280,
    8077, 5764), (-1240, 5636,
    -8173)), 1, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0334 : BasePool := (.leaf ⟨((2675, -7120, -6500),
    (9104,
    4085, -728), (3172, -5720,
    7571)), 2, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0335 : BasePool := (.node gPool8p101_pool101_part_0333
    gPool8p101_pool101_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0336 : BasePool := (.leaf ⟨((139, -4040, 9152), (-9848,
    1555, 836), (-1760, -9020,
    -3955)), 2, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0337 : BasePool := (.leaf ⟨((-3731, 2980, 8792),
    (-3292,
    8435, -4256), (-8680, -4480,
    -2165)), 2, 2, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0338 : BasePool := (.node gPool8p101_pool101_part_0336
    gPool8p101_pool101_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0339 : BasePool := (.node gPool8p101_pool101_part_0335
    gPool8p101_pool101_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0340 : BasePool := (.leaf ⟨((-5387, -8240, 1784),
    (6800,
    -2995, 6700),
    (-4984, 4820, 7213)), 2, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0341 : BasePool := (.leaf ⟨((4309, 8680, -2488), (6712,
    -1235, 7316), (6040,
    -4820, -6355)), 2, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0342 : BasePool := (.node gPool8p101_pool101_part_0340
    gPool8p101_pool101_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0343 : BasePool := (.leaf ⟨((-83, -1100, 9944), (-9460,
    3245, 280),
    (-3256, -9400, -1067)), 2, 3, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0344 : BasePool := (.leaf ⟨((-3947, -6080, 6896),
    (-1280,
    7795, 6140),
    (-9104, 1540, -3853)), 2, 3, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0345 : BasePool := (.node gPool8p101_pool101_part_0343
    gPool8p101_pool101_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0346 : BasePool := (.node gPool8p101_pool101_part_0342
    gPool8p101_pool101_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0347 : BasePool := (.node gPool8p101_pool101_part_0339
    gPool8p101_pool101_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0348 : BasePool := (.node gPool8p101_pool101_part_0332
    gPool8p101_pool101_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0349 : BasePool := (.leaf ⟨((-5509, -2188,
    -8060), (-5380, 8315, 1420), (6388, 5116, -5755)), 2, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0350 : BasePool := (.leaf ⟨((-5779, 2072, 7900),
    (-7960, -3595, -4880), (1828, -9104, 3725)), 2, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0351 : BasePool := (.node gPool8p101_pool101_part_0349
    gPool8p101_pool101_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0352 : BasePool := (.leaf ⟨((-245, -5840,
    8120), (8848, 3661, 2900), (-4664, 7252, 5075)), 2, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0353 : BasePool := (.leaf ⟨((3115, 3112, 8984),
    (6920, 5741, -4388), (-6520, 7580, -365)), 2, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0354 : BasePool := (.node gPool8p101_pool101_part_0352
    gPool8p101_pool101_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0355 : BasePool := (.node gPool8p101_pool101_part_0351
    gPool8p101_pool101_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0356 : BasePool := (.leaf ⟨((1715, -4336,
    -8852), (-2320, 8555, -4640), (9580, 2848, 461)), 2, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0357 : BasePool := (.leaf ⟨((7027, 6236, -3440),
    (-164, 4973, 8680), (7120, -6040, 3595)), 3, 1, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0358 : BasePool := (.node gPool8p101_pool101_part_0356
    gPool8p101_pool101_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0359 : BasePool := (.leaf ⟨((-1459, -2912,
    -9460), (6560, -7445, 1280), (-7412, -6016, 2995)), 3, 1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0360 : BasePool := (.leaf ⟨((1939, -2980,
    9352), (548, -9485, -3136), (9800, 1120, -1675)), 3, 2, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0361 : BasePool := (.node gPool8p101_pool101_part_0359
    gPool8p101_pool101_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0362 : BasePool := (.node gPool8p101_pool101_part_0358
    gPool8p101_pool101_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0363 : BasePool := (.node gPool8p101_pool101_part_0355
    gPool8p101_pool101_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0364 : BasePool := (.leaf ⟨((-1613, 1760, -9716),
    (4640,
    -8555, -2320), (-8716, -4880, 563)), 3, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0365 : BasePool := (.leaf ⟨((5837, 7120, -3916),
    (-7120,
    6805, 1760), (3916, 1760, 9037)), 3, 3, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0366 : BasePool := (.node gPool8p101_pool101_part_0364
    gPool8p101_pool101_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0367 : BasePool := (.leaf ⟨((-4907, 3176, -8120),
    (-824,
    9107, 4060), (8680, 2660, -4205)), 3, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0368 : BasePool := (.leaf ⟨((1715, 4336, 8852), (2320,
    8555, -4640), (-9580, 2848, 461)), 3, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0369 : BasePool := (.node gPool8p101_pool101_part_0367
    gPool8p101_pool101_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0370 : BasePool := (.node gPool8p101_pool101_part_0366
    gPool8p101_pool101_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0371 : BasePool := (.leaf ⟨((5947, -6460, 4796), (6860,
    955, -7220), (4204, 7580, 4997)), 4, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0372 : BasePool := (.leaf ⟨((2827, -5680, 7736), (4880,
    7795, 3940), (-8264, 2660, 4973)), 4, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0373 : BasePool := (.node gPool8p101_pool101_part_0371
    gPool8p101_pool101_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0374 : BasePool := (.leaf ⟨((6899, 1280, -7132),
    (-7168,
    -235, -6976), (-1060, 9920, 755)), 1, 3, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0375 : BasePool := (.leaf ⟨((-5125, 6548, 5564), (7900,
    6139, 52), (-3380, 4420, -8315)), 1, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0376 : BasePool := (.node gPool8p101_pool101_part_0374
    gPool8p101_pool101_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0377 : BasePool := (.node gPool8p101_pool101_part_0373
    gPool8p101_pool101_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0378 : BasePool := (.node gPool8p101_pool101_part_0370
    gPool8p101_pool101_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0379 : BasePool := (.node gPool8p101_pool101_part_0363
    gPool8p101_pool101_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0380 : BasePool := (.node gPool8p101_pool101_part_0348
    gPool8p101_pool101_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0381 : BasePool := (.node gPool8p101_pool101_part_0317
    gPool8p101_pool101_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0382 : BasePool := (.leaf ⟨((-7979, 1672, 5800),
    (-5720,
    -5165, -6380), (1928,
    -8404, 5075)), 1, 4, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0383 : BasePool := (.leaf ⟨((-2995, -1420, 9440),
    (-9484,
    -685, -3112), (1088,
    -9880, -1141)), 1, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0384 : BasePool := (.node gPool8p101_pool101_part_0382
    gPool8p101_pool101_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0385 : BasePool := (.leaf ⟨((-6667, -944, -7400),
    (-5744,
    -5683, 5900),
    (-4760, 8180, 3245)), 4, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0386 : BasePool := (.leaf ⟨((3451, 4060, -8468), (8468,
    2555, 4676), (4060,
    -8780, -2555)), 1, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0387 : BasePool := (.node gPool8p101_pool101_part_0385
    gPool8p101_pool101_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0388 : BasePool := (.node gPool8p101_pool101_part_0384
    gPool8p101_pool101_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0389 : BasePool := (.leaf ⟨((1267, -9056, 4060), (5056,
    -2933,
    -8120), (8540, 3080, 4205)), 1, 4, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0390 : BasePool := (.leaf ⟨((5515, -4448, -7064),
    (6080,
    -3661, 7052),
    (-5720, -8180, 685)), 1, 5, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0391 : BasePool := (.node gPool8p101_pool101_part_0389
    gPool8p101_pool101_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0392 : BasePool := (.leaf ⟨((-3955, -6820, -6160),
    (-6820,
    -2317,
    6944), (-6160, 6944, -3733)), 1, 5, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0393 : BasePool := (.leaf ⟨((1715, -4336, 8852),
    (-2320,
    8555,
    4640), (-9580, -2848, 461)), 1, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0394 : BasePool := (.node gPool8p101_pool101_part_0392
    gPool8p101_pool101_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0395 : BasePool := (.node gPool8p101_pool101_part_0391
    gPool8p101_pool101_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0396 : BasePool := (.node gPool8p101_pool101_part_0388
    gPool8p101_pool101_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0397 : BasePool := (.leaf ⟨((-4525, -3700,
    -8120), (-8308, 5069, 2320), (3256, 7792, -5365)), 2, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0398 : BasePool := (.leaf ⟨((365, 2696, 9628),
    (6280, 7435, -2320), (-7780, 6128, -1421)), 2, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0399 : BasePool := (.node gPool8p101_pool101_part_0397
    gPool8p101_pool101_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0400 : BasePool := (.leaf ⟨((2699, 3520,
    -8968), (-8032, 5965, -76), (5320, 7220, 4435)), 3, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0401 : BasePool := (.leaf ⟨((-2939, 3620, -8852),
    (-7052, 5435, 4564), (6460, 7580, 955)), 3, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0402 : BasePool := (.node gPool8p101_pool101_part_0400
    gPool8p101_pool101_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0403 : BasePool := (.node gPool8p101_pool101_part_0399
    gPool8p101_pool101_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0404 : BasePool := (.leaf ⟨((5741, -6920,
    4388), (-3112, 3115, 8984), (-7580, -6520, -365)), 3, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0405 : BasePool := (.leaf ⟨((3323, -8764,
    -3500), (1036, 4027, -9100), (9380, 2660, 2245)), 2, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0406 : BasePool := (.node gPool8p101_pool101_part_0404
    gPool8p101_pool101_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0407 : BasePool := (.leaf ⟨((-8051, 4700,
    -3632), (-5468, -3475, 7624), (2320, 8120, 5365)), 3, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0408 : BasePool := (.leaf ⟨((-1595, -1060,
    9820), (6380, 7483, 1844), (-7540, 6556, -517)), 3, 5, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0409 : BasePool := (.node gPool8p101_pool101_part_0407
    gPool8p101_pool101_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0410 : BasePool := (.node gPool8p101_pool101_part_0406
    gPool8p101_pool101_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0411 : BasePool := (.node gPool8p101_pool101_part_0403
    gPool8p101_pool101_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0412 : BasePool := (.node gPool8p101_pool101_part_0396
    gPool8p101_pool101_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0413 : BasePool := (.leaf ⟨((8821, -4640, -872), (4672,
    8845, 196), (680, -580, 9965)), 1, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0414 : BasePool := (.leaf ⟨((5837, -400, -8116), (6640,
    5995, 4480), (4684, -8000, 3763)), 1, 3, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0415 : BasePool := (.node gPool8p101_pool101_part_0413
    gPool8p101_pool101_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0416 : BasePool := (.leaf ⟨((-2125, -5620, 8000),
    (1676,
    -8275, -5368), (9632, 200, 2699)), 1, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0417 : BasePool := (.leaf ⟨((-7531, -3760, 5408), (592,
    7795, 6244), (-6560, 5020, -5645)), 1, 3, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0418 : BasePool := (.node gPool8p101_pool101_part_0416
    gPool8p101_pool101_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0419 : BasePool := (.node gPool8p101_pool101_part_0415
    gPool8p101_pool101_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0420 : BasePool := (.leaf ⟨((-6101, 1240, 7832), (2632,
    -9005, 3476), (7480, 4180, 5165)), 2, 2, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0421 : BasePool := (.leaf ⟨((-4205, 8680, 2660), (1624,
    -2165, 9632), (8932, 4480, -499)), 2, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0422 : BasePool := (.node gPool8p101_pool101_part_0420
    gPool8p101_pool101_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0423 : BasePool := (.leaf ⟨((4987, -8660, -484),
    (-8540,
    -4805, -2020), (1516, 1420, -9787)), 2, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0424 : BasePool := (.leaf ⟨((4147, 7540, -5104), (-140,
    -5555, -8320), (-9104, 3520, -2197)), 2, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0425 : BasePool := (.node gPool8p101_pool101_part_0423
    gPool8p101_pool101_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0426 : BasePool := (.node gPool8p101_pool101_part_0422
    gPool8p101_pool101_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0427 : BasePool := (.node gPool8p101_pool101_part_0419
    gPool8p101_pool101_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0428 : BasePool := (.leaf ⟨((-629, -8480, -5272),
    (-9472,
    -1165, 3004), (-3160, 5180,
    -7955)), 2, 2, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0429 : BasePool := (.leaf ⟨((4411, -4700, 7652), (7948,
    -1925, -5764), (4180, 8620,
    2885)), 2, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0430 : BasePool := (.node gPool8p101_pool101_part_0428
    gPool8p101_pool101_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0431 : BasePool := (.leaf ⟨((-9139, 4052, 400), (-980,
    -1235, -9880), (-3952,
    -9064, 1525)), 2, 4, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0432 : BasePool := (.leaf ⟨((3115, 3880, -8680), (6328,
    5971, 4940), (7096, -7028,
    -595)), 2, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0433 : BasePool := (.node gPool8p101_pool101_part_0431
    gPool8p101_pool101_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0434 : BasePool := (.node gPool8p101_pool101_part_0430
    gPool8p101_pool101_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0435 : BasePool := (.leaf ⟨((-5243, -7676, -3700),
    (-3476,
    5893, -7300),
    (7780, -2540, -5755)), 2, 4, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0436 : BasePool := (.leaf ⟨((3205, 5212, 7916), (9260,
    59,
    -3788), (-2020,
    8540, -4805)), 2, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0437 : BasePool := (.node gPool8p101_pool101_part_0435
    gPool8p101_pool101_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0438 : BasePool := (.leaf ⟨((-1805, -3440, -9220),
    (-8240,
    5653, -496),
    (5380, 7504, -3853)), 2, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0439 : BasePool := (.leaf ⟨((-3091, 9412, 1400), (-260,
    -1555, 9880), (9512,
    3016, 725)), 3, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0440 : BasePool := (.node gPool8p101_pool101_part_0438
    gPool8p101_pool101_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0441 : BasePool := (.node gPool8p101_pool101_part_0437
    gPool8p101_pool101_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0442 : BasePool := (.node gPool8p101_pool101_part_0434
    gPool8p101_pool101_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0443 : BasePool := (.node gPool8p101_pool101_part_0427
    gPool8p101_pool101_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0444 : BasePool := (.node gPool8p101_pool101_part_0412
    gPool8p101_pool101_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0445 : BasePool := (.leaf ⟨((-1069, 1708,
    9800), (9940, -205, 1120), (392, 9856, -1675)), 3, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0446 : BasePool := (.leaf ⟨((8683, 3056, -3920),
    (-944, -6733, -7340), (-4880, 6740, -5555)), 3, 4, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0447 : BasePool := (.node gPool8p101_pool101_part_0445
    gPool8p101_pool101_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0448 : BasePool := (.leaf ⟨((517, 1844, 9820),
    (-6556, 7483, -1060), (-7540, -6380, 1595)), 3, 4, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0449 : BasePool := (.leaf ⟨((4805, 3508, -8044),
    (-4060, 9019, 1508), (7780, 2540, 5755)), 3, 6, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0450 : BasePool := (.node gPool8p101_pool101_part_0448
    gPool8p101_pool101_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0451 : BasePool := (.node gPool8p101_pool101_part_0447
    gPool8p101_pool101_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0452 : BasePool := (.leaf ⟨((-3917,
    -7756, -4960), (4556, -6317, 6280), (-8000, 200, 6005)), 4, 1, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0453 : BasePool := (.leaf ⟨((-7405,
    -1880, 6460), (-5240, 7637, -3784), (-4220, -6184, -6637)), 4, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0454 : BasePool := (.node gPool8p101_pool101_part_0452
    gPool8p101_pool101_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0455 : BasePool := (.leaf ⟨((9205, -2320, -3160),
    (-2320,
    3277, -9164), (3160, 9164, 2477)), 4, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0456 : BasePool := (.leaf ⟨((-325, 9724, 2332), (-6380,
    1595, -7540), (-7700, -1732, 6149)), 4, 5, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0457 : BasePool := (.node gPool8p101_pool101_part_0455
    gPool8p101_pool101_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0458 : BasePool := (.node gPool8p101_pool101_part_0454
    gPool8p101_pool101_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0459 : BasePool := (.node gPool8p101_pool101_part_0451
    gPool8p101_pool101_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0460 : BasePool := (.leaf ⟨((7435, 6280, -2320),
    (-5128,
    7571, 4060), (4304, -1828, 8845)), 2, 1,
    13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0461 : BasePool := (.leaf ⟨((9019, 4060, 1508), (-3508,
    4805, 8044), (2540, -7780, 5755)), 2, 3, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0462 : BasePool := (.node gPool8p101_pool101_part_0460
    gPool8p101_pool101_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0463 : BasePool := (.leaf ⟨((5755, 260, -8180), (3700,
    8837, 2884), (7300, -4684, 4987)), 3, 6, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0464 : BasePool := (.leaf ⟨((2549, 8600, -4432),
    (-7832,
    4525, 4276), (5680, 2380, 7885)), 1, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0465 : BasePool := (.node gPool8p101_pool101_part_0463
    gPool8p101_pool101_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0466 : BasePool := (.node gPool8p101_pool101_part_0462
    gPool8p101_pool101_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0467 : BasePool := (.leaf ⟨((883, 956, -9920), (8644,
    4883, 1240), (4960, -8680, -395)), 3, 4, 13,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0468 : BasePool := (.leaf ⟨((7885, -2380, 5680),
    (-5452,
    -6989, 4640), (2864, -6752, -6805)), 3, 4, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0469 : BasePool := (.node gPool8p101_pool101_part_0467
    gPool8p101_pool101_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0470 : BasePool := (.leaf ⟨((595, 4940, 8680), (-8780,
    4403, -1904), (-4760, -7504, 4597)), 3, 6,
    21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0471 : BasePool := (.leaf ⟨((8429, -4840, -2372),
    (-5128,
    -5845, -6296), (1660, 6520, -7405)), 2, 3, 17,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0472 : BasePool := (.node gPool8p101_pool101_part_0470
    gPool8p101_pool101_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0473 : BasePool := (.node gPool8p101_pool101_part_0469
    gPool8p101_pool101_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0474 : BasePool := (.node gPool8p101_pool101_part_0466
    gPool8p101_pool101_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0475 : BasePool := (.node gPool8p101_pool101_part_0459
    gPool8p101_pool101_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0476 : BasePool := (.leaf ⟨((-6635, -1616, -7312),
    (-2320,
    -8845, 4060),
    (-7120, 4388, 5491)), 2, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0477 : BasePool := (.leaf ⟨((-1669, 7900, -5908),
    (-3508,
    5125, 7844),
    (9220, 3380, 1915)), 3, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0478 : BasePool := (.node gPool8p101_pool101_part_0476
    gPool8p101_pool101_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0479 : BasePool := (.leaf ⟨((-8891, 20, 4588), (4388,
    -2885, 8516),
    (1340, 9580, 2555)), 3, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0480 : BasePool := (.leaf ⟨((-5509, -8060, -2188),
    (6388,
    -5755, 5116),
    (-5380, 1420, 8315)), 3, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0481 : BasePool := (.node gPool8p101_pool101_part_0479
    gPool8p101_pool101_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0482 : BasePool := (.node gPool8p101_pool101_part_0478
    gPool8p101_pool101_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0483 : BasePool := (.leaf ⟨((8683, -3056, -3920), (944,
    -6733, 7340), (-4880, -6740, -5555)), 1, 1, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0484 : BasePool := (.leaf ⟨((-3091, -1400, -9412),
    (-9512,
    725, 3016), (260, 9880, -1555)), 3, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0485 : BasePool := (.node gPool8p101_pool101_part_0483
    gPool8p101_pool101_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0486 : BasePool := (.leaf ⟨((8429, 4840, 2372), (5128,
    -5845, -6296), (-1660, 6520, -7405)), 3, 2, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0487 : BasePool := (.leaf ⟨((4309, 3080, 8488), (-6488,
    -5485, 5284), (6280, -7780, -365)), 3, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0488 : BasePool := (.node gPool8p101_pool101_part_0486
    gPool8p101_pool101_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0489 : BasePool := (.node gPool8p101_pool101_part_0485
    gPool8p101_pool101_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0490 : BasePool := (.node gPool8p101_pool101_part_0482
    gPool8p101_pool101_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0491 : BasePool := (.leaf ⟨((1235, 6712,
    7316), (8680, -4309, 2488), (4820, 6040, -6355)), 3, 5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0492 : BasePool := (.leaf ⟨((6805, -1760, 7120),
    (-7328, -1229, 6700), (-304, -9772, -2125)), 1, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0493 : BasePool := (.node gPool8p101_pool101_part_0491
    gPool8p101_pool101_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0494 : BasePool := (.leaf ⟨((3347, 9404,
    680), (6404, -2797, 7160), (6920, -1960, -6955)), 1, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0495 : BasePool := (.leaf ⟨((8683, -3920, 3056),
    (4880, 5555, -6740), (944, 7340, 6733)), 2, 3, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0496 : BasePool := (.node gPool8p101_pool101_part_0494
    gPool8p101_pool101_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0497 : BasePool := (.node gPool8p101_pool101_part_0493
    gPool8p101_pool101_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0498 : BasePool := (.leaf ⟨((1675, 1120,
    -9800), (-3136, 9485, 548), (9352, 2980, 1939)), 1, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0499 : BasePool := (.leaf ⟨((-6667, -944, 7400),
    (-5744, -5683, -5900), (4760, -8180, 3245)), 3, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0500 : BasePool := (.node gPool8p101_pool101_part_0498
    gPool8p101_pool101_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0501 : BasePool := (.leaf ⟨((-6125, 5380,
    5800), (-5884, 1805, -7888), (-5288, -8240, 2059)), 1, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0502 : BasePool := (.leaf ⟨((-7213, 1784,
    -6700), (4984, -5387, -6800), (-4820, -8240, 2995)), 1, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0503 : BasePool := (.node gPool8p101_pool101_part_0501
    gPool8p101_pool101_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0504 : BasePool := (.node gPool8p101_pool101_part_0500
    gPool8p101_pool101_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0505 : BasePool := (.node gPool8p101_pool101_part_0497
    gPool8p101_pool101_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0506 : BasePool := (.node gPool8p101_pool101_part_0490
    gPool8p101_pool101_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0507 : BasePool := (.node gPool8p101_pool101_part_0475
    gPool8p101_pool101_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0508 : BasePool := (.node gPool8p101_pool101_part_0444
    gPool8p101_pool101_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0509 : BasePool := (.node gPool8p101_pool101_part_0381
    gPool8p101_pool101_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p101_pool101_part_0510 : BasePool := (.node gPool8p101_pool101_part_0254
    gPool8p101_pool101_part_0509)

/-- Generated certificate root. -/
noncomputable def pool101 : BasePool := gPool8p101_pool101_part_0510

theorem pool101_ok : poolValid 23 29 dirs23 dirs29 pool101 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
