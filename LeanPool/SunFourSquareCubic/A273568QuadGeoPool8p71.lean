/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p71 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool71` for the quad geo pool8p71 case. -/
noncomputable abbrev gPool8p71_pool71_part_0000 : BasePool := (.leaf ⟨((-5415, -3870, 7470), (-7974,
    5193, -3090), (-2682, -7626, -5895)), 0, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0001 : BasePool := (.leaf ⟨((-1065, 4122, -9054), (-7470,
    -6345, -2010), (-6570, 6546, 3753)), 0, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0002 : BasePool := (.node gPool8p71_pool71_part_0000
    gPool8p71_pool71_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0003 : BasePool := (.leaf ⟨((1495, -8050, -5750),
    (-9890, -1081, -1058), (230, 5842, -8119)), 3, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0004 : BasePool := (.leaf ⟨((2995, -2320, -9260),
    (-1280, -9715, 2020), (-9460, 580, -3205)), 3, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0005 : BasePool := (.node gPool8p71_pool71_part_0003
    gPool8p71_pool71_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0006 : BasePool := (.node gPool8p71_pool71_part_0002
    gPool8p71_pool71_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0007 : BasePool := (.leaf ⟨((5655,
    -2610, -7830), (-8154, -297, -5790), (1278, 9654, -2295)), 0, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0008 : BasePool := (.leaf ⟨((6615,
    6570, 3630), (7506, -5817, -3150), (42, 4806, -8775)), 0, 1, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0009 : BasePool := (.node gPool8p71_pool71_part_0007
    gPool8p71_pool71_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0010 : BasePool := (.leaf ⟨((8679,
    -4878, -990), (-522, -2871, 9570), (-4950, -8250, -2745)), 0, 1, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0011 : BasePool := (.leaf ⟨((5365,
    2320, -8120), (-3632, -8051, -4700), (-7624, 5468, -3475)), 1, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0012 : BasePool := (.node gPool8p71_pool71_part_0010
    gPool8p71_pool71_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0013 : BasePool := (.node gPool8p71_pool71_part_0009
    gPool8p71_pool71_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0014 : BasePool := (.node gPool8p71_pool71_part_0006
    gPool8p71_pool71_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0015 : BasePool := (.leaf ⟨((-3259, 4388, -8380), (-3500,
    7675, 5380), (8788, 4684, -965)), 1, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0016 : BasePool := (.leaf ⟨((-4085, 7720, -4880), (-9128,
    -3629, 1900), (-304, 5228, 8525)), 1, 1, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0017 : BasePool := (.node gPool8p71_pool71_part_0015
    gPool8p71_pool71_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0018 : BasePool := (.leaf ⟨((-5145, -7830, 3510), (3510,
    -5655, -7470), (7830, -2610, 5655)), 0, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0019 : BasePool := (.leaf ⟨((3277, 4640, 8236), (2320,
    -8845, 4060), (9164, 580, -3973)), 3, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0020 : BasePool := (.node gPool8p71_pool71_part_0018
    gPool8p71_pool71_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0021 : BasePool := (.node gPool8p71_pool71_part_0017
    gPool8p71_pool71_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0022 : BasePool := (.leaf ⟨((825, 8550, -5130), (9234,
    1287,
    3630), (3762, -5034, -7785)), 0, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0023 : BasePool := (.leaf ⟨((-6873, 2610, -6786), (3114,
    9495, 498), (6570, -1770, -7335)), 0, 3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0024 : BasePool := (.node gPool8p71_pool71_part_0022
    gPool8p71_pool71_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0025 : BasePool := (.leaf ⟨((-773, -9836, 1660), (-836,
    1723, 9820), (-9940, 620, -955)), 1, 4, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0026 : BasePool := (.leaf ⟨((1915, 9220, 3380), (-5908,
    -1669, 7900), (7844, -3508, 5125)), 2, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0027 : BasePool := (.node gPool8p71_pool71_part_0025
    gPool8p71_pool71_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0028 : BasePool := (.node gPool8p71_pool71_part_0024
    gPool8p71_pool71_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0029 : BasePool := (.node gPool8p71_pool71_part_0021
    gPool8p71_pool71_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0030 : BasePool := (.node gPool8p71_pool71_part_0014
    gPool8p71_pool71_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0031 : BasePool := (.leaf ⟨((3445, 9160, -2080), (9208,
    -3731, -1180), (-1856, -1508,
    -9715)), 2, 1, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0032 : BasePool := (.leaf ⟨((4595, 7580, -4640), (-7396,
    365, -6728), (-4928, 6520,
    5771)), 2, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0033 : BasePool := (.node gPool8p71_pool71_part_0031
    gPool8p71_pool71_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0034 : BasePool := (.leaf ⟨((6125, -700, -7880), (7868,
    -499, 6160), (-824, -9968,
    245)), 2, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0035 : BasePool := (.leaf ⟨((-1709, 6712, 7220), (-4840,
    -6955, 5320), (8588, -2584,
    4435)), 2, 4, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0036 : BasePool := (.node gPool8p71_pool71_part_0034
    gPool8p71_pool71_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0037 : BasePool := (.node gPool8p71_pool71_part_0033
    gPool8p71_pool71_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0038 : BasePool := (.leaf ⟨((-8845, 4060, -2320), (1828,
    7571, 6280),
    (4304, 5128, -7435)), 3, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0039 : BasePool := (.leaf ⟨((1915, -8236, -5348), (-9820,
    -1595, -1060),
    (20, 5452, -8389)), 3, 5, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0040 : BasePool := (.node gPool8p71_pool71_part_0038
    gPool8p71_pool71_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0041 : BasePool := (.leaf ⟨((3731, 9160, -1508), (-9208,
    3445, -1856),
    (-1180, 2080, 9715)), 4, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0042 : BasePool := (.leaf ⟨((3851, 3280, 8632), (-9232,
    1165, 3676), (200,
    -9380, 3475)), 4, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0043 : BasePool := (.node gPool8p71_pool71_part_0041
    gPool8p71_pool71_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0044 : BasePool := (.node gPool8p71_pool71_part_0040
    gPool8p71_pool71_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0045 : BasePool := (.node gPool8p71_pool71_part_0037
    gPool8p71_pool71_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0046 : BasePool := (.leaf ⟨((965, -9020, -4220), (-9332,
    -2299, 2780), (-3476, 3668, -8635)), 4, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0047 : BasePool := (.leaf ⟨((-9485, -2320, 2180), (1712,
    2059, 9640), (-2684, 9512, -1555)), 4, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0048 : BasePool := (.node gPool8p71_pool71_part_0046
    gPool8p71_pool71_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0049 : BasePool := (.leaf ⟨((955, -9940, 620), (-9892,
    -1019, -1100), (1156, -508, -9925)), 4, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0050 : BasePool := (.leaf ⟨((-7085, -52, 7064), (-1420,
    9811,
    -1352), (-6920, -1960, -6955)), 4, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0051 : BasePool := (.node gPool8p71_pool71_part_0049
    gPool8p71_pool71_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0052 : BasePool := (.node gPool8p71_pool71_part_0048
    gPool8p71_pool71_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0053 : BasePool := (.leaf ⟨((9605, 2428, -1396),
    (1940, -2171, 9572), (2020, -9460, -2555)), 3, 5, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0054 : BasePool := (.leaf ⟨((-1421, -9628, -2320),
    (-6500, 2675, -7120), (7472, 496, -6635)), 4, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0055 : BasePool := (.node gPool8p71_pool71_part_0053
    gPool8p71_pool71_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0056 : BasePool := (.leaf ⟨((9611, -2048,
    -1880), (1760, -755, 9820), (-2152, -9764, -365)), 4, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0057 : BasePool := (.leaf ⟨((1817, -9430, 2806),
    (-9706, -2185, -1058), (1610, -2530, -9545)), 2, 2, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0058 : BasePool := (.node gPool8p71_pool71_part_0056
    gPool8p71_pool71_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0059 : BasePool := (.node gPool8p71_pool71_part_0055
    gPool8p71_pool71_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0060 : BasePool := (.node gPool8p71_pool71_part_0052
    gPool8p71_pool71_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0061 : BasePool := (.node gPool8p71_pool71_part_0045
    gPool8p71_pool71_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0062 : BasePool := (.node gPool8p71_pool71_part_0030
    gPool8p71_pool71_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0063 : BasePool := (.leaf ⟨((3725, -4880, -7900), (4000,
    8525, -3380), (8380, -1900, 5125)), 3, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0064 : BasePool := (.leaf ⟨((-2885, -9580, 20), (-8620,
    2605, 4360), (-4180, 1240, -9005)), 4, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0065 : BasePool := (.node gPool8p71_pool71_part_0063
    gPool8p71_pool71_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0066 : BasePool := (.leaf ⟨((6777, 2850, 6786), (-1014,
    -8775, 4698), (7290, -3870, -5655)), 0, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0067 : BasePool := (.leaf ⟨((-2803, 9596, -400), (-9604,
    -2797, 200), (80, 440, 9995)), 1, 1, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0068 : BasePool := (.node gPool8p71_pool71_part_0066
    gPool8p71_pool71_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0069 : BasePool := (.node gPool8p71_pool71_part_0065
    gPool8p71_pool71_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0070 : BasePool := (.leaf ⟨((5051, -532, -8620), (6460,
    -6395, 4180), (-5732, -7676, -2885)), 1, 1, 23,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0071 : BasePool := (.leaf ⟨((2285, 8120, 5380), (-8744,
    -725, 4808), (4292, -5800, 6931)), 2, 2, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0072 : BasePool := (.node gPool8p71_pool71_part_0070
    gPool8p71_pool71_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0073 : BasePool := (.leaf ⟨((-6005, -2048, 7736), (4640,
    6989, 5452), (-6520, 6860, -3245)), 2, 5, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0074 : BasePool := (.leaf ⟨((5125, 3380, -7900), (5564,
    -8315, 52), (-6548, -4420, -6139)), 4, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0075 : BasePool := (.node gPool8p71_pool71_part_0073
    gPool8p71_pool71_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0076 : BasePool := (.node gPool8p71_pool71_part_0072
    gPool8p71_pool71_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0077 : BasePool := (.node gPool8p71_pool71_part_0069
    gPool8p71_pool71_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0078 : BasePool := (.leaf ⟨((6125, 5884, -5288), (5380,
    1805, 8240), (5800, -7888, -2059)),
    4, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0079 : BasePool := (.leaf ⟨((1817, 9430, -2806), (9706,
    -2185, -1058), (-1610, -2530, -9545)), 3, 3,
    0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0080 : BasePool := (.node gPool8p71_pool71_part_0078
    gPool8p71_pool71_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0081 : BasePool := (.leaf ⟨((5365, -8120, -2320), (6728,
    5771, -4640), (5104, 928, 8555)), 2, 4,
    10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0082 : BasePool := (.leaf ⟨((-8505, 3930, -3510), (-2790,
    2295, 9330), (4470, 8910, -855)), 0, 0, 11,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0083 : BasePool := (.node gPool8p71_pool71_part_0081
    gPool8p71_pool71_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0084 : BasePool := (.node gPool8p71_pool71_part_0080
    gPool8p71_pool71_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0085 : BasePool := (.leaf ⟨((-7685, 4820, -4220), (-6380,
    -6355, 4360), (-580, 6040, 7955)),
    3, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0086 : BasePool := (.leaf ⟨((-7675, 5620, -3100), (-5300,
    -8275, -1880), (-3620, 200, 9325)), 3, 0,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0087 : BasePool := (.node gPool8p71_pool71_part_0085
    gPool8p71_pool71_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0088 : BasePool := (.leaf ⟨((-8525, 1100, -5120), (-620,
    -9925, -1100), (-5200, -620, 8525)), 3,
    0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0089 : BasePool := (.leaf ⟨((-365, -6520, 7580), (1880,
    7405, 6460), (-9820, 1660, 955)), 4, 0, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0090 : BasePool := (.node gPool8p71_pool71_part_0088
    gPool8p71_pool71_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0091 : BasePool := (.node gPool8p71_pool71_part_0087
    gPool8p71_pool71_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0092 : BasePool := (.node gPool8p71_pool71_part_0084
    gPool8p71_pool71_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0093 : BasePool := (.node gPool8p71_pool71_part_0077
    gPool8p71_pool71_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0094 : BasePool := (.leaf ⟨((-595, 9160, -3980), (-4760,
    3245, 8180), (8780,
    2380, 4165)), 4, 0, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0095 : BasePool := (.leaf ⟨((-8793, -4710, 774), (-174,
    -1305, -9918), (4770, -8730,
    1065)), 0, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0096 : BasePool := (.node gPool8p71_pool71_part_0094
    gPool8p71_pool71_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0097 : BasePool := (.leaf ⟨((5895, -2430, 7710), (-7830,
    -4089, 4698), (2010,
    -8802, -4311)), 0, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0098 : BasePool := (.leaf ⟨((2995, 8800, -3700), (6800,
    755,
    7300), (6700, -4700,
    -5755)), 2, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0099 : BasePool := (.node gPool8p71_pool71_part_0097
    gPool8p71_pool71_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0100 : BasePool := (.node gPool8p71_pool71_part_0096
    gPool8p71_pool71_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0101 : BasePool := (.leaf ⟨((3417, 9306, -1350), (8910,
    -2745, 3630),
    (3006, -2442, -9225)), 0, 1, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0102 : BasePool := (.leaf ⟨((-4551, 8730, -1782), (-8910,
    -4455, 930), (18,
    2010, 9801)), 0, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0103 : BasePool := (.node gPool8p71_pool71_part_0101
    gPool8p71_pool71_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0104 : BasePool := (.leaf ⟨((8679, -1422, 4770), (4122,
    -3321, -8490), (2790,
    9330, -2295)), 0, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0105 : BasePool := (.leaf ⟨((2439, -7302, -6390), (-8898,
    -4311, 1530), (-3870,
    5310, -7545)), 0, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0106 : BasePool := (.node gPool8p71_pool71_part_0104
    gPool8p71_pool71_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0107 : BasePool := (.node gPool8p71_pool71_part_0103
    gPool8p71_pool71_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0108 : BasePool := (.node gPool8p71_pool71_part_0100
    gPool8p71_pool71_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0109 : BasePool := (.leaf ⟨((9495, -3150, 150), (2790,
    8169, -5058), (1470, 4842, 8631)), 0, 5, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0110 : BasePool := (.leaf ⟨((8747, 2696, -4040), (3304,
    2797,
    9020), (3560, -9220, 1555)), 2, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0111 : BasePool := (.node gPool8p71_pool71_part_0109
    gPool8p71_pool71_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0112 : BasePool := (.leaf ⟨((-8725, -400, -4880), (-3248,
    -6989, 6380), (-3664, 7148, 5965)), 2, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0113 : BasePool := (.leaf ⟨((-5365, 7280, -4280), (7888,
    2509,
    -5620), (-3016, -6388, -7085)), 2, 1, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0114 : BasePool := (.node gPool8p71_pool71_part_0112
    gPool8p71_pool71_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0115 : BasePool := (.node gPool8p71_pool71_part_0111
    gPool8p71_pool71_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0116 : BasePool := (.leaf ⟨((-3269, -7292, 6020),
    (-6860, -2555, -6820), (6508, -6356, -4165)), 2, 1, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0117 : BasePool := (.leaf ⟨((5237, -6040, 6016),
    (-7720, -6355, 340), (3616, -4820, -7987)), 2, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0118 : BasePool := (.node gPool8p71_pool71_part_0116
    gPool8p71_pool71_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0119 : BasePool := (.leaf ⟨((8491, -4280,
    -3112), (-5288, -7085, -4684), (-200, 5620, -8275)), 2, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0120 : BasePool := (.leaf ⟨((1019, 8708,
    -4820), (-8980, -1285, -4220), (-4292, 4756, 7685)), 2, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0121 : BasePool := (.node gPool8p71_pool71_part_0119
    gPool8p71_pool71_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0122 : BasePool := (.node gPool8p71_pool71_part_0118
    gPool8p71_pool71_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0123 : BasePool := (.node gPool8p71_pool71_part_0115
    gPool8p71_pool71_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0124 : BasePool := (.node gPool8p71_pool71_part_0108
    gPool8p71_pool71_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0125 : BasePool := (.node gPool8p71_pool71_part_0093
    gPool8p71_pool71_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0126 : BasePool := (.node gPool8p71_pool71_part_0062
    gPool8p71_pool71_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0127 : BasePool := (.leaf ⟨((5755, -7340, 3620), (-7748,
    -3461, 5300), (-2636, -5852,
    -7675)), 2, 4, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0128 : BasePool := (.leaf ⟨((9811, 52, -1960), (-1420,
    7085,
    -6920), (1352, 7064, 6955)),
    2, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0129 : BasePool := (.node gPool8p71_pool71_part_0127
    gPool8p71_pool71_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0130 : BasePool := (.leaf ⟨((6149, -1732, -7700), (-7540,
    1595, -6380), (2332, 9724,
    -325)), 2, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0131 : BasePool := (.leaf ⟨((-1595, 8236, -5452), (-580,
    5435, 8380), (9860, 1652, -389)),
    2, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0132 : BasePool := (.node gPool8p71_pool71_part_0130
    gPool8p71_pool71_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0133 : BasePool := (.node gPool8p71_pool71_part_0129
    gPool8p71_pool71_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0134 : BasePool := (.leaf ⟨((-7405, 4220, -5240), (6460,
    6637, -3784), (1880,
    -6184, -7637)), 2, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0135 : BasePool := (.leaf ⟨((-8147, 200, -5804), (-5720,
    -2005, 7960), (-1004,
    9800, 1747)), 3, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0136 : BasePool := (.node gPool8p71_pool71_part_0134
    gPool8p71_pool71_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0137 : BasePool := (.leaf ⟨((2797, -9220, -2696), (-9020,
    -1555, -4040),
    (3304, 3560, -8747)), 3, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0138 : BasePool := (.leaf ⟨((3973, -8764, 2740), (-9164,
    -3973, 580), (580,
    -2740, -9605)), 3, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0139 : BasePool := (.node gPool8p71_pool71_part_0137
    gPool8p71_pool71_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0140 : BasePool := (.node gPool8p71_pool71_part_0136
    gPool8p71_pool71_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0141 : BasePool := (.node gPool8p71_pool71_part_0133
    gPool8p71_pool71_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0142 : BasePool := (.leaf ⟨((1915, -9220, -3380), (5908,
    -1669, 7900), (-7844, -3508, 5125)), 3, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0143 : BasePool := (.leaf ⟨((1915, -5908, -7844), (9220,
    -1669, 3508), (-3380, -7900, 5125)), 3, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0144 : BasePool := (.node gPool8p71_pool71_part_0142
    gPool8p71_pool71_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0145 : BasePool := (.leaf ⟨((6707, 6976, -2540),
    (7424, -6293, 2320), (20, -3440, -9395)), 4, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0146 : BasePool := (.leaf ⟨((-9901, -680, -1268), (1432,
    -5515, -8224), (-140, -8320, 5555)), 4, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0147 : BasePool := (.node gPool8p71_pool71_part_0145
    gPool8p71_pool71_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0148 : BasePool := (.node gPool8p71_pool71_part_0144
    gPool8p71_pool71_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0149 : BasePool := (.leaf ⟨((-4613, 8780,
    1316), (-6820, -2555, -6860), (-5684, -4060, 7163)), 4, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0150 : BasePool := (.leaf ⟨((-6931, 5380,
    -4808), (4292, -2285, -8744), (-5800, -8120, -725)), 4, 2, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0151 : BasePool := (.node gPool8p71_pool71_part_0149
    gPool8p71_pool71_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0152 : BasePool := (.leaf ⟨((-9989,
    140, 548), (-548, -4795, -8764), (140, -8780, 4795)), 4, 2, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0153 : BasePool := (.leaf ⟨((8389, -1060,
    5348), (-5452, -1595, 8236), (-20, -9820, -1915)), 4, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0154 : BasePool := (.node gPool8p71_pool71_part_0152
    gPool8p71_pool71_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0155 : BasePool := (.node gPool8p71_pool71_part_0151
    gPool8p71_pool71_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0156 : BasePool := (.node gPool8p71_pool71_part_0148
    gPool8p71_pool71_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0157 : BasePool := (.node gPool8p71_pool71_part_0141
    gPool8p71_pool71_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0158 : BasePool := (.leaf ⟨((4795, 4820, 7340), (-5156,
    8315, -2092), (-7108, -2780, 6469)), 4, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0159 : BasePool := (.leaf ⟨((-8747, 3560, -3304), (4040,
    1555, -9020), (-2696, -9220, -2797)), 4, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0160 : BasePool := (.node gPool8p71_pool71_part_0158
    gPool8p71_pool71_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0161 : BasePool := (.leaf ⟨((-3629, 7160, 5972), (-9272,
    -3445, -1504), (980, -6080, 7885)), 4, 3, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0162 : BasePool := (.leaf ⟨((8045, -1064, -5852), (5320,
    -3115, 7880), (-2660, -9448, -1939)), 4, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0163 : BasePool := (.node gPool8p71_pool71_part_0161
    gPool8p71_pool71_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0164 : BasePool := (.node gPool8p71_pool71_part_0160
    gPool8p71_pool71_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0165 : BasePool := (.leaf ⟨((9325, 1352, -3364), (200,
    -9461, -3248), (-3620, 2960, -8845)), 4, 5,
    15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0166 : BasePool := (.leaf ⟨((-395, 4960, -8680), (4960,
    -7445, -4480), (-8680, -4480, -2165)), 2, 0, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0167 : BasePool := (.node gPool8p71_pool71_part_0165
    gPool8p71_pool71_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0168 : BasePool := (.leaf ⟨((5165, -7480, 4180), (-7832,
    -6101, -1240), (3476, -2632, -9005)), 2, 1,
    14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0169 : BasePool := (.leaf ⟨((-6293, -7424, -2320),
    (-3776,
    307, 9260), (-6800, 6700, -2995)), 2, 1, 22,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0170 : BasePool := (.node gPool8p71_pool71_part_0168
    gPool8p71_pool71_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0171 : BasePool := (.node gPool8p71_pool71_part_0167
    gPool8p71_pool71_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0172 : BasePool := (.node gPool8p71_pool71_part_0164
    gPool8p71_pool71_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0173 : BasePool := (.leaf ⟨((8339, 5348, -1400), (4060,
    -4205, 8120), (3752, -7336,
    -5675)), 2, 4, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0174 : BasePool := (.leaf ⟨((-4987, -8540, -1516), (8660,
    -4805, -1420), (484, -2020,
    9787)), 3, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0175 : BasePool := (.node gPool8p71_pool71_part_0173
    gPool8p71_pool71_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0176 : BasePool := (.leaf ⟨((3629, -9272, 980), (7160,
    3445,
    6080), (-5972, -1504,
    7885)), 3, 4, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0177 : BasePool := (.leaf ⟨((-1805, -9220, 3440), (5380,
    -3853, -7504), (8240, 496,
    5653)), 4, 5, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0178 : BasePool := (.node gPool8p71_pool71_part_0176
    gPool8p71_pool71_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0179 : BasePool := (.node gPool8p71_pool71_part_0175
    gPool8p71_pool71_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0180 : BasePool := (.leaf ⟨((6005, 4640, 6520), (4960,
    -8555, 1520), (6280,
    2320, -7435)), 2, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0181 : BasePool := (.leaf ⟨((-5995, 6640, 4480), (6160,
    245,
    7880), (5120, 7480,
    -4235)), 4, 0, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0182 : BasePool := (.node gPool8p71_pool71_part_0180
    gPool8p71_pool71_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0183 : BasePool := (.leaf ⟨((5655, 3870, 7290), (4698,
    -8775, 1014), (6786, 2850,
    -6777)), 0, 2, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0184 : BasePool := (.leaf ⟨((7445, 2912, 6016), (-6560,
    1459, 7412), (1280, -9460,
    2995)), 2, 5, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0185 : BasePool := (.node gPool8p71_pool71_part_0183
    gPool8p71_pool71_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0186 : BasePool := (.node gPool8p71_pool71_part_0182
    gPool8p71_pool71_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0187 : BasePool := (.node gPool8p71_pool71_part_0179
    gPool8p71_pool71_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0188 : BasePool := (.node gPool8p71_pool71_part_0172
    gPool8p71_pool71_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0189 : BasePool := (.node gPool8p71_pool71_part_0157
    gPool8p71_pool71_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0190 : BasePool := (.leaf ⟨((-9491, -3160, -188),
    (3112, -9205, -2384), (580, -2320, 9715)), 3, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0191 : BasePool := (.leaf ⟨((-3595, 7120, -6040),
    (-4880, 4085, 7720), (7960, 5720, 2005)), 3, 0, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0192 : BasePool := (.node gPool8p71_pool71_part_0190
    gPool8p71_pool71_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0193 : BasePool := (.leaf ⟨((-1525, -400, 9880),
    (4880, -8725, 400), (8600, 4880, 1525)), 2, 0, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0194 : BasePool := (.leaf ⟨((6989, 3248, 6380), (4640,
    -8845, -580), (5452, 3364, -7685)), 1, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0195 : BasePool := (.node gPool8p71_pool71_part_0193
    gPool8p71_pool71_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0196 : BasePool := (.node gPool8p71_pool71_part_0192
    gPool8p71_pool71_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0197 : BasePool := (.leaf ⟨((-9355, -3520, 440),
    (-3520, 9365, 80), (-440, -80, -9995)), 1, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0198 : BasePool := (.leaf ⟨((245, -9800, 2000), (-200,
    -2005, -9800), (10000, 200, -245)), 3, 0, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0199 : BasePool := (.node gPool8p71_pool71_part_0197
    gPool8p71_pool71_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0200 : BasePool := (.leaf ⟨((-5555, 8320, -140),
    (3920, 2765, 8780), (7340, 4820, -4795)), 1, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0201 : BasePool := (.leaf ⟨((7405, -6460, 1880), (-1660,
    955, 9820), (-6520, -7580, -365)), 4, 0, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0202 : BasePool := (.node gPool8p71_pool71_part_0200
    gPool8p71_pool71_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0203 : BasePool := (.node gPool8p71_pool71_part_0199
    gPool8p71_pool71_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0204 : BasePool := (.node gPool8p71_pool71_part_0196
    gPool8p71_pool71_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0205 : BasePool := (.leaf ⟨((1065,
    6570, 7470), (9054, -3753, 2010), (4122, 6546, -6345)), 0, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0206 : BasePool := (.leaf ⟨((4205, 4060,
    -8120), (-2660, -8005, -5380), (-8680, 4420, -2285)), 4, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0207 : BasePool := (.node gPool8p71_pool71_part_0205
    gPool8p71_pool71_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0208 : BasePool := (.leaf ⟨((-2439,
    9198, 3090), (9702, 2361, 630), (-150, 3150, -9495)), 0, 1, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0209 : BasePool := (.leaf ⟨((-1133, -1544,
    9820), (-9544, 2933, -640), (-2780, -9440, -1805)), 1, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0210 : BasePool := (.node gPool8p71_pool71_part_0208
    gPool8p71_pool71_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0211 : BasePool := (.node gPool8p71_pool71_part_0207
    gPool8p71_pool71_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0212 : BasePool := (.leaf ⟨((4757, 176, -8800), (8624,
    1907,
    4700), (1760, -9820, 755)), 1, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0213 : BasePool := (.leaf ⟨((8429,
    -5128, -1660), (4840, 5845, 6520), (-2372, -6296, 7405)), 1, 1, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0214 : BasePool := (.node gPool8p71_pool71_part_0212
    gPool8p71_pool71_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0215 : BasePool := (.leaf ⟨((8555, -2320, 4640), (-3056,
    -9485, 892), (4192, -2180, -8819)), 1, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0216 : BasePool := (.leaf ⟨((6917, 7220, 356), (-6460,
    6395,
    -4180), (-3244, 2660, 9083)), 1, 2, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0217 : BasePool := (.node gPool8p71_pool71_part_0215
    gPool8p71_pool71_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0218 : BasePool := (.node gPool8p71_pool71_part_0214
    gPool8p71_pool71_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0219 : BasePool := (.node gPool8p71_pool71_part_0211
    gPool8p71_pool71_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0220 : BasePool := (.node gPool8p71_pool71_part_0204
    gPool8p71_pool71_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0221 : BasePool := (.leaf ⟨((-5491, 7388, 3920), (2780,
    6035, -7480), (-7888, -3016,
    -5365)), 1, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0222 : BasePool := (.leaf ⟨((-6931, 4808, -5380), (5800,
    -725, -8120), (-4292, -8744,
    -2285)), 1, 4, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0223 : BasePool := (.node gPool8p71_pool71_part_0221
    gPool8p71_pool71_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0224 : BasePool := (.leaf ⟨((-4795, 8396, -2572), (5380,
    5125, 6700), (6940, 1828,
    -6971)), 1, 5, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0225 : BasePool := (.leaf ⟨((5203, -5096, 6860), (5096,
    -4597, -7280), (6860, 7280, 205)),
    2, 1, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0226 : BasePool := (.node gPool8p71_pool71_part_0224
    gPool8p71_pool71_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0227 : BasePool := (.node gPool8p71_pool71_part_0223
    gPool8p71_pool71_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0228 : BasePool := (.leaf ⟨((5515, -7064, 4448), (-5720,
    685, 8180), (-6080,
    -7052, -3661)), 2, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0229 : BasePool := (.leaf ⟨((6805, -6560, -3280), (6560,
    3443, 6724), (-3280,
    -6724, 6643)), 2, 5, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0230 : BasePool := (.node gPool8p71_pool71_part_0228
    gPool8p71_pool71_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0231 : BasePool := (.leaf ⟨((-6035, -2020, 7720), (-4316,
    -7315, -5288),
    (6712, -6520, 3541)), 3, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0232 : BasePool := (.leaf ⟨((-7237, 580, 6884), (6740,
    -1595, 7220), (1516,
    9860, 763)), 3, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0233 : BasePool := (.node gPool8p71_pool71_part_0231
    gPool8p71_pool71_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0234 : BasePool := (.node gPool8p71_pool71_part_0230
    gPool8p71_pool71_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0235 : BasePool := (.node gPool8p71_pool71_part_0227
    gPool8p71_pool71_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0236 : BasePool := (.leaf ⟨((-7987, -5840, 1484), (2000,
    -245,
    9800), (-5684, 8120, 1363)), 3, 2, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0237 : BasePool := (.leaf ⟨((-6085, -6020, 5180), (7924,
    -4165,
    4468), (-532, 6820, 7301)), 3, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0238 : BasePool := (.node gPool8p71_pool71_part_0236
    gPool8p71_pool71_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0239 : BasePool := (.leaf ⟨((1555, -8380, 5240), (8644,
    3725,
    3392), (-4792, 4000, 7819)), 4, 2, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0240 : BasePool := (.leaf ⟨((7085, 5620, -4280), (6388,
    -2509, 7280),
    (3016, -7888, -5365)), 4, 4, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0241 : BasePool := (.node gPool8p71_pool71_part_0239
    gPool8p71_pool71_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0242 : BasePool := (.node gPool8p71_pool71_part_0238
    gPool8p71_pool71_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0243 : BasePool := (.leaf ⟨((205, -9856, -1708), (-1120,
    1675, -9800), (9940, 392, -1069)), 4, 5, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0244 : BasePool := (.leaf ⟨((-8627, 4864, 1420), (-3136,
    -2923,
    -9040), (-3980, -8240, 4045)), 1, 1, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0245 : BasePool := (.node gPool8p71_pool71_part_0243
    gPool8p71_pool71_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0246 : BasePool := (.leaf ⟨((2245, 9380, -2660), (-9716,
    1925, -1412), (-812, 2900, 9541)), 3, 3, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0247 : BasePool := (.leaf ⟨((-9485, -3136, -548), (1120,
    -1675,
    -9800), (2980, -9352, 1939)), 3, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0248 : BasePool := (.node gPool8p71_pool71_part_0246
    gPool8p71_pool71_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0249 : BasePool := (.node gPool8p71_pool71_part_0245
    gPool8p71_pool71_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0250 : BasePool := (.node gPool8p71_pool71_part_0242
    gPool8p71_pool71_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0251 : BasePool := (.node gPool8p71_pool71_part_0235
    gPool8p71_pool71_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0252 : BasePool := (.node gPool8p71_pool71_part_0220
    gPool8p71_pool71_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0253 : BasePool := (.node gPool8p71_pool71_part_0189
    gPool8p71_pool71_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0254 : BasePool := (.node gPool8p71_pool71_part_0126
    gPool8p71_pool71_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0255 : BasePool := (.leaf ⟨((-9595, -980, 2660), (2660,
    133,
    9644), (-980, 9956, 133)), 3, 5, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0256 : BasePool := (.leaf ⟨((-1165, 9820, 1520), (580,
    1595,
    -9860), (-9920, -1060, -755)), 3, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0257 : BasePool := (.node gPool8p71_pool71_part_0255
    gPool8p71_pool71_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0258 : BasePool := (.leaf ⟨((-307, 10000, -76), (-9040,
    -245, 4280), (4276, 200, 9043)), 3, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0259 : BasePool := (.leaf ⟨((-2387, -40, -9716), (-7880,
    -5845, 1960), (-5684, 8120, 1363)), 3, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0260 : BasePool := (.node gPool8p71_pool71_part_0258
    gPool8p71_pool71_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0261 : BasePool := (.node gPool8p71_pool71_part_0257
    gPool8p71_pool71_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0262 : BasePool := (.leaf ⟨((2605, 9320, 2540), (-2104,
    3115, -9272), (-9428, 1880, 2771)), 4, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0263 : BasePool := (.leaf ⟨((3465, -6330, -6930), (6738,
    -3465, 6534), (-6534, -6930, 3063)), 0, 2, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0264 : BasePool := (.node gPool8p71_pool71_part_0262
    gPool8p71_pool71_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0265 : BasePool := (.leaf ⟨((4595, 7580, 4640), (-2660,
    6157, -7424), (-8480, 2176, 4843)), 1, 5, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0266 : BasePool := (.leaf ⟨((-8429, -5372, 440), (-5380,
    8435, -80), (-328, -304, -9995)), 2, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0267 : BasePool := (.node gPool8p71_pool71_part_0265
    gPool8p71_pool71_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0268 : BasePool := (.node gPool8p71_pool71_part_0264
    gPool8p71_pool71_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0269 : BasePool := (.node gPool8p71_pool71_part_0261
    gPool8p71_pool71_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0270 : BasePool := (.leaf ⟨((5165, 3476, -7832), (-4180,
    9005, 1240), (7480, 2632, 6101)),
    2, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0271 : BasePool := (.leaf ⟨((-5995, -6640, 4480), (400,
    -5837, -8116), (8000, -4684, 3763)), 2, 5,
    22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0272 : BasePool := (.node gPool8p71_pool71_part_0270
    gPool8p71_pool71_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0273 : BasePool := (.leaf ⟨((1065, 6570, -7470), (8730,
    2985, 3870), (4770, -6930, -5415)), 0,
    0, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0274 : BasePool := (.leaf ⟨((-8203, -304, 5720), (5104,
    4147, 7540), (-2600, 9100, -3245)), 1, 1, 23,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0275 : BasePool := (.node gPool8p71_pool71_part_0273
    gPool8p71_pool71_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0276 : BasePool := (.node gPool8p71_pool71_part_0272
    gPool8p71_pool71_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0277 : BasePool := (.leaf ⟨((-1043, -9800, -1724), (7880,
    245, -6160), (6076, -2000, 7693)),
    1, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0278 : BasePool := (.leaf ⟨((-6157, -6160, -4924), (-400,
    -5995, 8000), (-7876, 5120, 3443)), 1, 3,
    3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0279 : BasePool := (.node gPool8p71_pool71_part_0277
    gPool8p71_pool71_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0280 : BasePool := (.leaf ⟨((-3475, 8120, 4700), (7624,
    5365, -3632), (-5468, 2320, -8051)), 1,
    3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0281 : BasePool := (.leaf ⟨((8491, -4280, 3112), (-5288,
    -7085, 4684), (200, -5620, -8275)), 1, 3, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0282 : BasePool := (.node gPool8p71_pool71_part_0280
    gPool8p71_pool71_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0283 : BasePool := (.node gPool8p71_pool71_part_0279
    gPool8p71_pool71_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0284 : BasePool := (.node gPool8p71_pool71_part_0276
    gPool8p71_pool71_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0285 : BasePool := (.node gPool8p71_pool71_part_0269
    gPool8p71_pool71_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0286 : BasePool := (.leaf ⟨((-5125, 7844, -3508), (-3380,
    1915, 9220),
    (7900, 5908, 1669)), 1, 5, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0287 : BasePool := (.leaf ⟨((-2555, -4676, -8468),
    (-8780,
    -2555, 4060),
    (-4060, 8468, -3451)), 1, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0288 : BasePool := (.node gPool8p71_pool71_part_0286
    gPool8p71_pool71_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0289 : BasePool := (.leaf ⟨((-9205, -40, -3920), (3752,
    -2989,
    -8780), (-1136, -9548, 2765)), 2, 1, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0290 : BasePool := (.leaf ⟨((-4147, -7540, 5104), (-6380,
    -1595,
    -7540), (6496, -6380, -4147)), 2, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0291 : BasePool := (.node gPool8p71_pool71_part_0289
    gPool8p71_pool71_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0292 : BasePool := (.node gPool8p71_pool71_part_0288
    gPool8p71_pool71_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0293 : BasePool := (.leaf ⟨((-9019, -4060, 1508),
    (-4292, 8845, -1856), (-580, -2320, -9715)), 1, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0294 : BasePool := (.leaf ⟨((245, 7880, -6160), (7480,
    -4235, -5120), (-6640, -4480, -5995)), 1, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0295 : BasePool := (.node gPool8p71_pool71_part_0293
    gPool8p71_pool71_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0296 : BasePool := (.leaf ⟨((-2605, -6280, 7340),
    (-9320, -365, -3620), (2540, -7780, -5755)), 1, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0297 : BasePool := (.leaf ⟨((3245, -4760, 8180),
    (9160, -595, -3980), (2380, 8780, 4165)), 3, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0298 : BasePool := (.node gPool8p71_pool71_part_0296
    gPool8p71_pool71_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0299 : BasePool := (.node gPool8p71_pool71_part_0295
    gPool8p71_pool71_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0300 : BasePool := (.node gPool8p71_pool71_part_0292
    gPool8p71_pool71_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0301 : BasePool := (.leaf ⟨((7955, 4360, 4220), (-6040,
    6355, 4820), (-580, -6380, 7685)), 3, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0302 : BasePool := (.leaf ⟨((2871, 9570, -522), (4470,
    -855,
    8910), (8478, -2790, -4521)), 0, 2, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0303 : BasePool := (.node gPool8p71_pool71_part_0301
    gPool8p71_pool71_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0304 : BasePool := (.leaf ⟨((-2605, 3560, -8980), (5288,
    8309, 1760), (8084, -4288, -4045)), 1, 1, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0305 : BasePool := (.leaf ⟨((-8725, -400, 4880), (-3248,
    -6989, -6380), (3664, -7148, 5965)), 1, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0306 : BasePool := (.node gPool8p71_pool71_part_0304
    gPool8p71_pool71_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0307 : BasePool := (.node gPool8p71_pool71_part_0303
    gPool8p71_pool71_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0308 : BasePool := (.leaf ⟨((8275, -1880, -5300), (4376,
    8075, 3968), (3532, -5600, 7501)), 1, 2, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0309 : BasePool := (.leaf ⟨((-1595, -7220, 6740), (-2204,
    -6395, -7372), (9628, -2660, -571)), 2, 2, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0310 : BasePool := (.node gPool8p71_pool71_part_0308
    gPool8p71_pool71_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0311 : BasePool := (.leaf ⟨((-7493, -1180, -6524), (2540,
    -9605, -1180), (-6124, -2540, 7493)), 3, 2, 21,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0312 : BasePool := (.leaf ⟨((7163, -6860, 1316), (4060,
    2555, -8780), (5684, 6820, 4613)), 3, 3, 13,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0313 : BasePool := (.node gPool8p71_pool71_part_0311
    gPool8p71_pool71_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0314 : BasePool := (.node gPool8p71_pool71_part_0310
    gPool8p71_pool71_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0315 : BasePool := (.node gPool8p71_pool71_part_0307
    gPool8p71_pool71_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0316 : BasePool := (.node gPool8p71_pool71_part_0300
    gPool8p71_pool71_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0317 : BasePool := (.node gPool8p71_pool71_part_0285
    gPool8p71_pool71_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0318 : BasePool := (.leaf ⟨((-4915, -4880, 7220), (-7664,
    -1525,
    -6248), (4148, -8600, -2989)), 3, 3, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0319 : BasePool := (.leaf ⟨((-9485, -2980, -1120), (548,
    1939,
    -9800), (3136, -9352, -1675)), 4, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0320 : BasePool := (.node gPool8p71_pool71_part_0318
    gPool8p71_pool71_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0321 : BasePool := (.leaf ⟨((8491, 4760, 2312), (2312,
    595,
    -9716), (-4760, 8780, -595)), 4, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0322 : BasePool := (.leaf ⟨((-2821, -6380, -7172), (1628,
    -7685,
    6196), (-9460, 580, 3205)), 4, 3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0323 : BasePool := (.node gPool8p71_pool71_part_0321
    gPool8p71_pool71_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0324 : BasePool := (.node gPool8p71_pool71_part_0320
    gPool8p71_pool71_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0325 : BasePool := (.leaf ⟨((365, 2152, -9764), (-1880,
    9611, 2048), (9820, 1760, 755)), 4, 5, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0326 : BasePool := (.leaf ⟨((-493, -1624, 9860), (9976,
    493,
    580), (-580, 9860, 1595)), 1, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0327 : BasePool := (.node gPool8p71_pool71_part_0325
    gPool8p71_pool71_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0328 : BasePool := (.leaf ⟨((-153, -6654, 7470), (-1770,
    -7335,
    -6570), (9846, -1422, -1065)), 0, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0329 : BasePool := (.leaf ⟨((-1555, 2180, 9640), (9220,
    3835, 620),
    (-3560, 8980, -2605)), 2, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0330 : BasePool := (.node gPool8p71_pool71_part_0328
    gPool8p71_pool71_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0331 : BasePool := (.node gPool8p71_pool71_part_0327
    gPool8p71_pool71_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0332 : BasePool := (.node gPool8p71_pool71_part_0324
    gPool8p71_pool71_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0333 : BasePool := (.leaf ⟨((2995, -8800, 3700),
    (-6800, 755, 7300), (-6700, -4700, -5755)), 3, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0334 : BasePool := (.leaf ⟨((-1065, -4122, 9054),
    (7470, -6345, -2010), (6570, 6546, 3753)), 0, 5, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0335 : BasePool := (.node gPool8p71_pool71_part_0333
    gPool8p71_pool71_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0336 : BasePool := (.leaf ⟨((585, -9786, -1998),
    (-9870, -873, 1386), (-1530, 1890, -9705)), 0, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0337 : BasePool := (.leaf ⟨((2675, -5380, -8000),
    (1796, 8435, -5072), (9472, -80, 3221)), 2, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0338 : BasePool := (.node gPool8p71_pool71_part_0336
    gPool8p71_pool71_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0339 : BasePool := (.node gPool8p71_pool71_part_0335
    gPool8p71_pool71_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0340 : BasePool := (.leaf ⟨((8005, 4060,
    -4420), (5900, -3973, 7036), (1100, -8236, -5573)), 2, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0341 : BasePool := (.leaf ⟨((-3923, 5900,
    -7064), (6860, -3245, -6520), (-6136, -7400, -2773)), 3, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0342 : BasePool := (.node gPool8p71_pool71_part_0340
    gPool8p71_pool71_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0343 : BasePool := (.leaf ⟨((-3605,
    -5840, 7280), (-9040, 245, -4280), (2320, -8120, -5365)), 2, 0, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0344 : BasePool := (.leaf ⟨((-2005,
    -9800, 200), (-7720, 1453, -6196), (6040, -1396, -7853)), 3, 5, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0345 : BasePool := (.node gPool8p71_pool71_part_0343
    gPool8p71_pool71_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0346 : BasePool := (.node gPool8p71_pool71_part_0342
    gPool8p71_pool71_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0347 : BasePool := (.node gPool8p71_pool71_part_0339
    gPool8p71_pool71_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0348 : BasePool := (.node gPool8p71_pool71_part_0332
    gPool8p71_pool71_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0349 : BasePool := (.leaf ⟨((10005, 0, 0), (0, -1173,
    9936),
    (0, -9936, -1173)), 0, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0350 : BasePool := (.leaf ⟨((-7315, -2020, 6520), (6820,
    -2555, 6860), (280, 9460, 3245)), 2, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0351 : BasePool := (.node gPool8p71_pool71_part_0349
    gPool8p71_pool71_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0352 : BasePool := (.leaf ⟨((-393, -7974, -6030), (9810,
    855, -1770), (1926, -5982, 7785)), 0, 1, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0353 : BasePool := (.leaf ⟨((-7335, -498, 6786), (1770,
    9495, 2610), (-6570, 3114, -6873)), 0, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0354 : BasePool := (.node gPool8p71_pool71_part_0352
    gPool8p71_pool71_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0355 : BasePool := (.node gPool8p71_pool71_part_0351
    gPool8p71_pool71_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0356 : BasePool := (.leaf ⟨((-7685, -4820, 4220), (-3364,
    8645, 3748), (-5452, 1460, -8261)), 2, 2, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0357 : BasePool := (.leaf ⟨((1555, -9220, 3560), (6404,
    -1805, -7472), (7528, 3440, 5621)), 4, 3, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0358 : BasePool := (.node gPool8p71_pool71_part_0356
    gPool8p71_pool71_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0359 : BasePool := (.leaf ⟨((-9545, -2990, -230), (-230,
    1495, -9890), (2990, -9430, -1495)), 1, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0360 : BasePool := (.leaf ⟨((2871, -9222, 2610), (522,
    2871,
    9570), (-9570, -2610, 1305)), 0, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0361 : BasePool := (.node gPool8p71_pool71_part_0359
    gPool8p71_pool71_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0362 : BasePool := (.node gPool8p71_pool71_part_0358
    gPool8p71_pool71_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0363 : BasePool := (.node gPool8p71_pool71_part_0355
    gPool8p71_pool71_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0364 : BasePool := (.leaf ⟨((8855, -1610, 4370), (2530,
    9545, -1610), (-3910, 2530, 8855)), 3, 0,
    0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0365 : BasePool := (.leaf ⟨((-7659, -5520, 3312), (-3312,
    -1035, -9384), (5520, -8280, -1035)), 0, 3, 0,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0366 : BasePool := (.node gPool8p71_pool71_part_0364
    gPool8p71_pool71_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0367 : BasePool := (.leaf ⟨((-9541, 2900, -812), (-812,
    -5075, -8584), (-2900, -8120, 5075)), 2, 3,
    12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0368 : BasePool := (.leaf ⟨((8845, 4292, -1856), (4060,
    -9019, -1508), (-2320, 580, -9715)), 3, 6, 21,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0369 : BasePool := (.node gPool8p71_pool71_part_0367
    gPool8p71_pool71_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0370 : BasePool := (.node gPool8p71_pool71_part_0366
    gPool8p71_pool71_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0371 : BasePool := (.leaf ⟨((9019, 4292, -580), (-4060,
    8845, 2320), (1508, -1856, 9715)), 4,
    1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0372 : BasePool := (.leaf ⟨((5771, -4640, -6728), (-928,
    -8555, 5104), (-8120, -2320, -5365)), 4, 3,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0373 : BasePool := (.node gPool8p71_pool71_part_0371
    gPool8p71_pool71_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0374 : BasePool := (.leaf ⟨((-5365, 7888, -3016), (-2320,
    2059, 9512), (8120, 5800, 725)), 3, 5,
    13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0375 : BasePool := (.leaf ⟨((-4455, 8190, 3630), (930,
    4455,
    -8910), (-8910, -3630, -2745)), 0, 0, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0376 : BasePool := (.node gPool8p71_pool71_part_0374
    gPool8p71_pool71_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0377 : BasePool := (.node gPool8p71_pool71_part_0373
    gPool8p71_pool71_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0378 : BasePool := (.node gPool8p71_pool71_part_0370
    gPool8p71_pool71_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0379 : BasePool := (.node gPool8p71_pool71_part_0363
    gPool8p71_pool71_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0380 : BasePool := (.node gPool8p71_pool71_part_0348
    gPool8p71_pool71_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0381 : BasePool := (.node gPool8p71_pool71_part_0317
    gPool8p71_pool71_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0382 : BasePool := (.leaf ⟨((-3255, 1890, 9270), (8370,
    5145, 1890), (-4410, 8370, -3255)), 0, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0383 : BasePool := (.leaf ⟨((9495, 150, -3150), (-1350,
    9225,
    -3630), (2850, 3870, 8775)), 0, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0384 : BasePool := (.node gPool8p71_pool71_part_0382
    gPool8p71_pool71_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0385 : BasePool := (.leaf ⟨((7337, -6670, 1334), (-5566,
    -7015, -4462), (3910, 2530, -8855)), 1, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0386 : BasePool := (.leaf ⟨((-9495, -2610, -1770),
    (-1470,
    -1305, 9810), (-2790, 9570, 855)), 0, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0387 : BasePool := (.node gPool8p71_pool71_part_0385
    gPool8p71_pool71_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0388 : BasePool := (.node gPool8p71_pool71_part_0384
    gPool8p71_pool71_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0389 : BasePool := (.leaf ⟨((-2185, 9062, -3634),
    (7130, 4025, 5750), (6670, -1334, -7337)), 1, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0390 : BasePool := (.leaf ⟨((-7015, 7130, -230), (-3818,
    -4025, -8326), (-6026, -5750, 5543)), 2, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0391 : BasePool := (.node gPool8p71_pool71_part_0389
    gPool8p71_pool71_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0392 : BasePool := (.leaf ⟨((-7015, -230, 7130),
    (6026, -5543, 5750), (3818, 8326, 4025)), 3, 4, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0393 : BasePool := (.leaf ⟨((7305, -1890, 6570), (2430,
    9705, 90), (-6390, 1530, 7545)), 0, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0394 : BasePool := (.node gPool8p71_pool71_part_0392
    gPool8p71_pool71_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0395 : BasePool := (.node gPool8p71_pool71_part_0391
    gPool8p71_pool71_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0396 : BasePool := (.node gPool8p71_pool71_part_0388
    gPool8p71_pool71_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0397 : BasePool := (.leaf ⟨((7545, 90,
    6570), (1530, 9705, -1890), (-6390, 2430, 7305)), 0, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0398 : BasePool := (.leaf ⟨((9705, 1890, -1530),
    (-2430, 7305, -6390), (-90, 6570, 7545)), 0, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0399 : BasePool := (.node gPool8p71_pool71_part_0397
    gPool8p71_pool71_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0400 : BasePool := (.leaf ⟨((7955, 4220, -4360),
    (-580, 7685, 6380), (6040, -4820, 6355)), 1, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0401 : BasePool := (.leaf ⟨((4235, -7880, 4480), (7480,
    245, -6640), (5120, 6160, 5995)), 4, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0402 : BasePool := (.node gPool8p71_pool71_part_0400
    gPool8p71_pool71_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0403 : BasePool := (.node gPool8p71_pool71_part_0399
    gPool8p71_pool71_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0404 : BasePool := (.leaf ⟨((-5075, 6380, -5800),
    (7700, 325, -6380), (-3880, -7700, -5075)), 4, 0, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0405 : BasePool := (.leaf ⟨((-4805, -2020, 8540),
    (7780, -5485, 3080), (4060, 8120, 4205)), 4, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0406 : BasePool := (.node gPool8p71_pool71_part_0404
    gPool8p71_pool71_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0407 : BasePool := (.leaf ⟨((-1165, -3280, 9380),
    (-8480, -4595, -2660), (5180, -8260, -2245)), 1, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0408 : BasePool := (.leaf ⟨((-5755, 7340, 3620),
    (2540, -2605, 9320), (7780, 6280, -365)), 1, 0, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0409 : BasePool := (.node gPool8p71_pool71_part_0407
    gPool8p71_pool71_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0410 : BasePool := (.node gPool8p71_pool71_part_0406
    gPool8p71_pool71_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0411 : BasePool := (.node gPool8p71_pool71_part_0403
    gPool8p71_pool71_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0412 : BasePool := (.node gPool8p71_pool71_part_0396
    gPool8p71_pool71_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0413 : BasePool := (.leaf ⟨((-8635, -580, -5020), (2780,
    -8845, -3760), (-4220, -4640, 7795)), 1, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0414 : BasePool := (.leaf ⟨((-1165, 9380, -3280), (5180,
    -2245, -8260), (-8480, -2660, -4595)), 1, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0415 : BasePool := (.node gPool8p71_pool71_part_0413
    gPool8p71_pool71_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0416 : BasePool := (.leaf ⟨((3205, -9260, -2020), (-9460,
    -2995, -1280), (580, 2320, -9715)), 2, 0, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0417 : BasePool := (.leaf ⟨((9515, 3080, 280), (3080,
    -9355,
    -1760), (-280, 1760, -9845)), 2, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0418 : BasePool := (.node gPool8p71_pool71_part_0416
    gPool8p71_pool71_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0419 : BasePool := (.node gPool8p71_pool71_part_0415
    gPool8p71_pool71_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0420 : BasePool := (.leaf ⟨((-8555, -4640, -2320),
    (-4960,
    6005, 6280), (-1520, 6520, -7435)), 2,
    0, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0421 : BasePool := (.leaf ⟨((-2555, 6820, 6860), (-2020,
    -7315, 6520), (9460, 280, 3245)), 2, 0, 21,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0422 : BasePool := (.node gPool8p71_pool71_part_0420
    gPool8p71_pool71_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0423 : BasePool := (.leaf ⟨((9515, 280, 3080), (-280,
    -9845,
    1760), (3080, -1760, -9355)), 3, 0, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0424 : BasePool := (.leaf ⟨((-2555, 6860, 6820), (9460,
    3245, 280), (-2020, 6520, -7315)), 3, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0425 : BasePool := (.node gPool8p71_pool71_part_0423
    gPool8p71_pool71_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0426 : BasePool := (.node gPool8p71_pool71_part_0422
    gPool8p71_pool71_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0427 : BasePool := (.node gPool8p71_pool71_part_0419
    gPool8p71_pool71_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0428 : BasePool := (.leaf ⟨((-3115, 7880, -5320), (-6520,
    -5845, -4840), (-6920, 1960,
    6955)), 1, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0429 : BasePool := (.leaf ⟨((7405, -1880, -6460), (6520,
    -365, 7580), (-1660, -9820, 955)),
    2, 0, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0430 : BasePool := (.node gPool8p71_pool71_part_0428
    gPool8p71_pool71_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0431 : BasePool := (.leaf ⟨((1555, -8380, -5240), (9020,
    -965, 4220), (-4040, -5380,
    7405)), 3, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0432 : BasePool := (.leaf ⟨((-8679, -522, -4950), (-4878,
    2871, 8250), (990, 9570, -2745)),
    0, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0433 : BasePool := (.node gPool8p71_pool71_part_0431
    gPool8p71_pool71_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0434 : BasePool := (.node gPool8p71_pool71_part_0430
    gPool8p71_pool71_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0435 : BasePool := (.leaf ⟨((-2583, 6090, 7506), (-9006,
    1305, -4158), (-3510,
    -7830, 5145)), 0, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0436 : BasePool := (.leaf ⟨((-5895, 2010, 7830), (7710,
    4311, 4698), (-2430, 8802,
    -4089)), 0, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0437 : BasePool := (.node gPool8p71_pool71_part_0435
    gPool8p71_pool71_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0438 : BasePool := (.leaf ⟨((-855, -9330, -3510), (1770,
    -3609, 9162), (-9810,
    162, 1959)), 0, 6, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0439 : BasePool := (.leaf ⟨((-5895, 7830, 2010), (2430,
    4089, -8802), (-7710, -4698,
    -4311)), 0, 6, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0440 : BasePool := (.node gPool8p71_pool71_part_0438
    gPool8p71_pool71_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0441 : BasePool := (.node gPool8p71_pool71_part_0437
    gPool8p71_pool71_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0442 : BasePool := (.node gPool8p71_pool71_part_0434
    gPool8p71_pool71_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0443 : BasePool := (.node gPool8p71_pool71_part_0427
    gPool8p71_pool71_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0444 : BasePool := (.node gPool8p71_pool71_part_0412
    gPool8p71_pool71_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0445 : BasePool := (.leaf ⟨((-9225, 3258, -2094),
    (3870, 7545, -5310), (-150, -5706, -8217)), 0, 6, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0446 : BasePool := (.leaf ⟨((-6125, 5380, -5800),
    (-700, -7675, -6380), (-7880, -3500, 5075)), 2, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0447 : BasePool := (.node gPool8p71_pool71_part_0445
    gPool8p71_pool71_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0448 : BasePool := (.leaf ⟨((1555, -4420,
    -8840), (-4420, -8315, 3380), (-8840, 3380, -3245)), 3, 0, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0449 : BasePool := (.leaf ⟨((-8275, -1880,
    5300), (200, 9325, 3620), (-5620, 3100, -7675)), 3, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0450 : BasePool := (.node gPool8p71_pool71_part_0448
    gPool8p71_pool71_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0451 : BasePool := (.node gPool8p71_pool71_part_0447
    gPool8p71_pool71_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0452 : BasePool := (.leaf ⟨((-9845, -280, -1760), (280,
    9515, -3080), (1760, -3080, -9355)), 3, 0, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0453 : BasePool := (.leaf ⟨((-6125, -5800, 5380), (-7880,
    5075, -3500), (-700, -6380, -7675)), 3, 0, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0454 : BasePool := (.node gPool8p71_pool71_part_0452
    gPool8p71_pool71_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0455 : BasePool := (.leaf ⟨((2727, -9414, 2010), (-3870,
    -2985, -8730), (8814, 1602, -4455)), 0, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0456 : BasePool := (.leaf ⟨((-6345, 5790, -5130), (-7734,
    -4887, 4050), (-162, 6534, 7575)), 0, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0457 : BasePool := (.node gPool8p71_pool71_part_0455
    gPool8p71_pool71_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0458 : BasePool := (.node gPool8p71_pool71_part_0454
    gPool8p71_pool71_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0459 : BasePool := (.node gPool8p71_pool71_part_0451
    gPool8p71_pool71_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0460 : BasePool := (.leaf ⟨((9657, -174, 2610), (-1770,
    -7785, 6030), (1926, -6282, -7545)),
    0, 1, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0461 : BasePool := (.leaf ⟨((4311, -7302, -5310), (-8898,
    -2439, -3870), (1530, 6390, -7545)), 0,
    1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0462 : BasePool := (.node gPool8p71_pool71_part_0460
    gPool8p71_pool71_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0463 : BasePool := (.leaf ⟨((6009, 2862, -7470), (6138,
    -7641, 2010), (-5130, -5790, -6345)),
    0, 1, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0464 : BasePool := (.leaf ⟨((8439, 2610, -4698), (5130,
    -1305, 8490), (1602, -9570, -2439)), 0, 2,
    20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0465 : BasePool := (.node gPool8p71_pool71_part_0463
    gPool8p71_pool71_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0466 : BasePool := (.node gPool8p71_pool71_part_0462
    gPool8p71_pool71_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0467 : BasePool := (.leaf ⟨((-7305, 6570, -1890), (5778,
    4455, -6846), (-3654, -6090,
    -7047)), 0, 2, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0468 : BasePool := (.leaf ⟨((9783, -1890, 906), (1494,
    3255,
    -9342), (1470, 9270, 3465)),
    0, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0469 : BasePool := (.node gPool8p71_pool71_part_0467
    gPool8p71_pool71_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0470 : BasePool := (.leaf ⟨((7335, -6630, -1530), (-4386,
    -6327, 6390), (-5202, -4014,
    -7545)), 0, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0471 : BasePool := (.leaf ⟨((-9495, 2430, -2010), (-1350,
    2631, 9558), (2850, 9342,
    -2169)), 0, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0472 : BasePool := (.node gPool8p71_pool71_part_0470
    gPool8p71_pool71_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0473 : BasePool := (.node gPool8p71_pool71_part_0469
    gPool8p71_pool71_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0474 : BasePool := (.node gPool8p71_pool71_part_0466
    gPool8p71_pool71_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0475 : BasePool := (.node gPool8p71_pool71_part_0459
    gPool8p71_pool71_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0476 : BasePool := (.leaf ⟨((-7545, -6030, 2610), (90,
    3879, 9222), (-6570, 6978, -2871)), 0, 5, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0477 : BasePool := (.leaf ⟨((-5655, 7830, -2610), (7470,
    6201,
    2418), (3510, -582, -9351)), 0, 5, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0478 : BasePool := (.node gPool8p71_pool71_part_0476
    gPool8p71_pool71_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0479 : BasePool := (.leaf ⟨((-5145, 6534, 5562), (-1890,
    5463, -8166), (-8370, -5250, -1575)), 0, 5, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0480 : BasePool := (.leaf ⟨((-3465, 6738, 6534), (-6330,
    3465, -6930), (-6930, -6534, 3063)), 0, 5, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0481 : BasePool := (.node gPool8p71_pool71_part_0479
    gPool8p71_pool71_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0482 : BasePool := (.node gPool8p71_pool71_part_0478
    gPool8p71_pool71_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0483 : BasePool := (.leaf ⟨((9495, 3114,
    -498), (2610, -6873, 6786), (1770, -6570, -7335)), 0, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0484 : BasePool := (.leaf ⟨((7785, -1926,
    -5982), (6030, -393, 7974), (-1770, -9810, 855)), 0, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0485 : BasePool := (.node gPool8p71_pool71_part_0483
    gPool8p71_pool71_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0486 : BasePool := (.leaf ⟨((-2631, 9342,
    -2430), (-9558, -2169, 2010), (1350, 2850, 9495)), 0, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0487 : BasePool := (.leaf ⟨((9705, -2430, 90),
    (2358, 9495, 2094), (-594, -2010, 9783)), 0, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0488 : BasePool := (.node gPool8p71_pool71_part_0486
    gPool8p71_pool71_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0489 : BasePool := (.node gPool8p71_pool71_part_0485
    gPool8p71_pool71_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0490 : BasePool := (.node gPool8p71_pool71_part_0482
    gPool8p71_pool71_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0491 : BasePool := (.leaf ⟨((-7335, 6630, 1530), (6222,
    5625, 5454), (2754, 4950, -8247)), 0, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0492 : BasePool := (.leaf ⟨((7047,
    -6090, 3654), (-6846, -4455, 5778), (-1890, -6570, -7305)), 0, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0493 : BasePool := (.node gPool8p71_pool71_part_0491
    gPool8p71_pool71_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0494 : BasePool := (.leaf ⟨((-1959, 9810, 162), (-3510,
    -855, 9330), (9162, 1770, 3609)), 0, 3, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0495 : BasePool := (.leaf ⟨((-4521,
    -2790, 8478), (-8910, 855, -4470), (522, -9570, -2871)), 0, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0496 : BasePool := (.node gPool8p71_pool71_part_0494
    gPool8p71_pool71_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0497 : BasePool := (.node gPool8p71_pool71_part_0493
    gPool8p71_pool71_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0498 : BasePool := (.leaf ⟨((2871, 522, -9570), (4878,
    -8679, 990), (-8250, -4950, -2745)), 0, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0499 : BasePool := (.leaf ⟨((-7335, 5130, 4470), (-4194,
    1767, -8910), (-5358, -8406, 855)), 0, 4, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0500 : BasePool := (.node gPool8p71_pool71_part_0498
    gPool8p71_pool71_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0501 : BasePool := (.leaf ⟨((6951, 7182, 450), (-6282,
    5751,
    5250), (3510, -3930, 8505)), 0, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0502 : BasePool := (.leaf ⟨((-7335, 1530, 6630), (2754,
    -8247, 4950), (6222, 5454, 5625)), 0, 4, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0503 : BasePool := (.node gPool8p71_pool71_part_0501
    gPool8p71_pool71_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0504 : BasePool := (.node gPool8p71_pool71_part_0500
    gPool8p71_pool71_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0505 : BasePool := (.node gPool8p71_pool71_part_0497
    gPool8p71_pool71_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0506 : BasePool := (.node gPool8p71_pool71_part_0490
    gPool8p71_pool71_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0507 : BasePool := (.node gPool8p71_pool71_part_0475
    gPool8p71_pool71_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0508 : BasePool := (.node gPool8p71_pool71_part_0444
    gPool8p71_pool71_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0509 : BasePool := (.node gPool8p71_pool71_part_0381
    gPool8p71_pool71_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p71_pool71_part_0510 : BasePool := (.node gPool8p71_pool71_part_0254
    gPool8p71_pool71_part_0509)

/-- Generated certificate root. -/
noncomputable def pool71 : BasePool := gPool8p71_pool71_part_0510

theorem pool71_ok : poolValid 23 29 dirs23 dirs29 pool71 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
