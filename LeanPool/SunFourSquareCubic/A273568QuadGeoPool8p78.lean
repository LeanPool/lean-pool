/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p78 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool78` for the quad geo pool8p78 case. -/
noncomputable abbrev gPool8p78_pool78_part_0000 : BasePool := (.leaf ⟨((3303, -6954, -6390), (-7710,
    -5895, 2430), (-5454, 4122, -7305)), 0, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0001 : BasePool := (.leaf ⟨((4455, 8730, -2010), (8910,
    -4551,
    -18), (-930, -1782, -9801)), 0, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0002 : BasePool := (.node gPool8p78_pool78_part_0000
    gPool8p78_pool78_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0003 : BasePool := (.leaf ⟨((-7305, 5454, 4122), (6390,
    3303,
    6954), (2430, 7710, -5895)), 0, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0004 : BasePool := (.leaf ⟨((-307, -4276, -9040), (-76,
    -9043, 4280),
    (-10000, 200, 245)), 1, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0005 : BasePool := (.node gPool8p78_pool78_part_0003
    gPool8p78_pool78_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0006 : BasePool := (.node gPool8p78_pool78_part_0002
    gPool8p78_pool78_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0007 : BasePool := (.leaf ⟨((685, -5720, -8180), (-4792,
    -7381, 4760), (-8756, 3592, -3245)), 1, 1, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0008 : BasePool := (.leaf ⟨((1595, -7540, 6380), (-1732,
    6149,
    7700), (-9724, -2332, -325)), 1, 1, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0009 : BasePool := (.node gPool8p78_pool78_part_0007
    gPool8p78_pool78_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0010 : BasePool := (.leaf ⟨((4147, 6496, -6380), (1504,
    -7403, -6560), (-8980, 1760, -4045)), 1, 1, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0011 : BasePool := (.leaf ⟨((-1915, 20, -9820), (9404,
    2885,
    -1828), (2828, -9580, -571)), 1, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0012 : BasePool := (.node gPool8p78_pool78_part_0010
    gPool8p78_pool78_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0013 : BasePool := (.node gPool8p78_pool78_part_0009
    gPool8p78_pool78_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0014 : BasePool := (.node gPool8p78_pool78_part_0006
    gPool8p78_pool78_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0015 : BasePool := (.leaf ⟨((-8147, -5720,
    -1004), (200, -2005, 9800), (-5804, 7960, 1747)), 1, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0016 : BasePool := (.leaf ⟨((2005, -5720, 7960),
    (-9464, -3245, 52), (2552, -7540, -6061)), 1, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0017 : BasePool := (.node gPool8p78_pool78_part_0015
    gPool8p78_pool78_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0018 : BasePool := (.leaf ⟨((-5299, 332, 8480),
    (-2740, 9395, -2080), (-8032, -3424, -4885)), 1, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0019 : BasePool := (.leaf ⟨((7237, 5884, -3620),
    (1684, -6587, -7340), (-6700, 4700, -5755)), 1, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0020 : BasePool := (.node gPool8p78_pool78_part_0018
    gPool8p78_pool78_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0021 : BasePool := (.node gPool8p78_pool78_part_0017
    gPool8p78_pool78_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0022 : BasePool := (.leaf ⟨((-2923,
    -3136, -9040), (4864, -8627, 1420), (-8240, -3980, 4045)), 1, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0023 : BasePool := (.leaf ⟨((-955,
    -6460, 7580), (-8852, -2939, -3620), (4564, -7052, -5435)), 1, 4, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0024 : BasePool := (.node gPool8p78_pool78_part_0022
    gPool8p78_pool78_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0025 : BasePool := (.leaf ⟨((-245, -9968, -824), (-6160,
    -499, 7868), (-7880, 700, -6125)), 1, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0026 : BasePool := (.leaf ⟨((5645, 80, -8260), (-8240,
    757,
    -5624), (580, 9976, 493)), 1, 5, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0027 : BasePool := (.node gPool8p78_pool78_part_0025
    gPool8p78_pool78_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0028 : BasePool := (.node gPool8p78_pool78_part_0024
    gPool8p78_pool78_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0029 : BasePool := (.node gPool8p78_pool78_part_0021
    gPool8p78_pool78_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0030 : BasePool := (.node gPool8p78_pool78_part_0014
    gPool8p78_pool78_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0031 : BasePool := (.leaf ⟨((-9595, -1540, 2380), (-2380,
    -187, -9716), (1540, -9884, -187)), 2, 5,
    3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0032 : BasePool := (.leaf ⟨((1165, -8768, 4676), (9920,
    1301, -32), (-580, 4640, 8845)), 2, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0033 : BasePool := (.node gPool8p78_pool78_part_0031
    gPool8p78_pool78_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0034 : BasePool := (.leaf ⟨((1555, -260, -9880), (-260,
    9997, -304), (9880, 304, 1547)), 2, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0035 : BasePool := (.leaf ⟨((1709, -8588, -4840), (7220,
    4435, -5320), (6712, -2584, 6955)), 3, 1, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0036 : BasePool := (.node gPool8p78_pool78_part_0034
    gPool8p78_pool78_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0037 : BasePool := (.node gPool8p78_pool78_part_0033
    gPool8p78_pool78_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0038 : BasePool := (.leaf ⟨((-7405, -4040, -5380), (232,
    -8149, 5800), (-6724, 4168, 6125)), 3, 1,
    23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0039 : BasePool := (.leaf ⟨((3475, 4700, -8120), (-5788,
    -5741, -5800), (-7384, 6712, 725)), 3, 4, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0040 : BasePool := (.node gPool8p78_pool78_part_0038
    gPool8p78_pool78_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0041 : BasePool := (.leaf ⟨((4805, -8540, -2020), (-8660,
    -4987, 484), (-1420, 1516, -9787)), 3, 5,
    18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0042 : BasePool := (.leaf ⟨((2005, -7720, 6040), (9800,
    1453, -1396), (200, 6196, 7853)), 3, 5, 19,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0043 : BasePool := (.node gPool8p78_pool78_part_0041
    gPool8p78_pool78_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0044 : BasePool := (.node gPool8p78_pool78_part_0040
    gPool8p78_pool78_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0045 : BasePool := (.node gPool8p78_pool78_part_0037
    gPool8p78_pool78_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0046 : BasePool := (.leaf ⟨((-3541, -5288, 7720), (-6520,
    7315, 2020), (-6712,
    -4316, -6035)), 4, 1, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0047 : BasePool := (.leaf ⟨((4883, 1240, 8644), (-8680,
    -395, 4960), (956, -9920,
    883)), 4, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0048 : BasePool := (.node gPool8p78_pool78_part_0046
    gPool8p78_pool78_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0049 : BasePool := (.leaf ⟨((-6637, 6460, 3784), (4220,
    7405, -5240), (-6184, -1880,
    -7637)), 4, 2, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0050 : BasePool := (.leaf ⟨((-1669, 7900, 5908), (-3508,
    5125, -7844), (-9220, -3380,
    1915)), 4, 2, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0051 : BasePool := (.node gPool8p78_pool78_part_0049
    gPool8p78_pool78_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0052 : BasePool := (.node gPool8p78_pool78_part_0048
    gPool8p78_pool78_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0053 : BasePool := (.leaf ⟨((-557, 7340, 6776), (-8980,
    2605, -3560),
    (-4376, -6280, 6443)), 4, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0054 : BasePool := (.leaf ⟨((6157, 7580, -2176), (-2660,
    4595, 8480),
    (7424, -4640, 4843)), 4, 3, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0055 : BasePool := (.node gPool8p78_pool78_part_0053
    gPool8p78_pool78_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0056 : BasePool := (.leaf ⟨((-8005, -2660, 5380), (-5972,
    4421,
    -6700), (-596, -8572, -5125)), 4, 4, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0057 : BasePool := (.leaf ⟨((-3605, 5840, 7280), (3568,
    -6349,
    6860), (8624, 5068, 205)), 4, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0058 : BasePool := (.node gPool8p78_pool78_part_0056
    gPool8p78_pool78_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0059 : BasePool := (.node gPool8p78_pool78_part_0055
    gPool8p78_pool78_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0060 : BasePool := (.node gPool8p78_pool78_part_0052
    gPool8p78_pool78_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0061 : BasePool := (.node gPool8p78_pool78_part_0045
    gPool8p78_pool78_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0062 : BasePool := (.node gPool8p78_pool78_part_0030
    gPool8p78_pool78_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0063 : BasePool := (.leaf ⟨((9365, 3280, -1280), (2992,
    -9331, -2020), (-1856, 1508, -9715)), 4, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0064 : BasePool := (.leaf ⟨((-757, -5624, -8240), (9976,
    -493, -580), (-80, -8260, 5645)), 4, 4, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0065 : BasePool := (.node gPool8p78_pool78_part_0063
    gPool8p78_pool78_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0066 : BasePool := (.leaf ⟨((-595, 9880, -1460), (-8680,
    -1235, -4820), (-4940, 980, 8645)), 4, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0067 : BasePool := (.leaf ⟨((1495, 8050, 5750), (9890,
    -1081, -1058), (-230, 5842, -8119)), 2, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0068 : BasePool := (.node gPool8p78_pool78_part_0066
    gPool8p78_pool78_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0069 : BasePool := (.node gPool8p78_pool78_part_0065
    gPool8p78_pool78_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0070 : BasePool := (.leaf ⟨((2995, 2320, 9260), (1280,
    -9715, 2020), (9460, 580, -3205)), 2, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0071 : BasePool := (.leaf ⟨((5655, 2610, 7830), (8154,
    -297,
    -5790), (-1278, 9654, -2295)), 0, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0072 : BasePool := (.node gPool8p78_pool78_part_0070
    gPool8p78_pool78_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0073 : BasePool := (.leaf ⟨((8679, 4878, 990), (522,
    -2871,
    9570), (4950, -8250, -2745)), 0, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0074 : BasePool := (.leaf ⟨((6615, -6570, -3630), (-7506,
    -5817, -3150), (-42, 4806, -8775)), 0, 4, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0075 : BasePool := (.node gPool8p78_pool78_part_0073
    gPool8p78_pool78_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0076 : BasePool := (.node gPool8p78_pool78_part_0072
    gPool8p78_pool78_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0077 : BasePool := (.node gPool8p78_pool78_part_0069
    gPool8p78_pool78_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0078 : BasePool := (.leaf ⟨((-4085, -7720, 4880), (9128,
    -3629, 1900), (304, 5228, 8525)),
    4, 4, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0079 : BasePool := (.leaf ⟨((3277, -4640, -8236), (-2320,
    -8845, 4060), (-9164, 580, -3973)), 2,
    3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0080 : BasePool := (.node gPool8p78_pool78_part_0078
    gPool8p78_pool78_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0081 : BasePool := (.leaf ⟨((-6873, -2610, 6786), (-3114,
    9495, 498), (-6570, -1770, -7335)),
    0, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0082 : BasePool := (.leaf ⟨((825, -8550, 5130), (-9234,
    1287, 3630), (-3762, -5034, -7785)), 0, 4,
    4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0083 : BasePool := (.node gPool8p78_pool78_part_0081
    gPool8p78_pool78_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0084 : BasePool := (.node gPool8p78_pool78_part_0080
    gPool8p78_pool78_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0085 : BasePool := (.leaf ⟨((965, 9020, 4220), (9332,
    -2299,
    2780), (3476, 3668, -8635)),
    1, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0086 : BasePool := (.leaf ⟨((-9485, 2320, -2180), (-1712,
    2059, 9640), (2684, 9512, -1555)), 1, 1,
    23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0087 : BasePool := (.node gPool8p78_pool78_part_0085
    gPool8p78_pool78_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0088 : BasePool := (.leaf ⟨((955, 9940, -620), (9892,
    -1019,
    -1100), (-1156, -508, -9925)), 1, 1,
    23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0089 : BasePool := (.leaf ⟨((3731, -9160, 1508), (9208,
    3445, -1856), (1180, 2080, 9715)), 1, 2, 1,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0090 : BasePool := (.node gPool8p78_pool78_part_0088
    gPool8p78_pool78_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0091 : BasePool := (.node gPool8p78_pool78_part_0087
    gPool8p78_pool78_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0092 : BasePool := (.node gPool8p78_pool78_part_0084
    gPool8p78_pool78_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0093 : BasePool := (.node gPool8p78_pool78_part_0077
    gPool8p78_pool78_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0094 : BasePool := (.leaf ⟨((3851, -3280, -8632), (9232,
    1165, 3676), (-200,
    -9380, 3475)), 1, 2, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0095 : BasePool := (.leaf ⟨((-7085, 52, -7064), (1420,
    9811,
    -1352), (6920, -1960,
    -6955)), 1, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0096 : BasePool := (.node gPool8p78_pool78_part_0094
    gPool8p78_pool78_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0097 : BasePool := (.leaf ⟨((-8845, -4060, 2320), (-1828,
    7571, 6280), (-4304,
    5128, -7435)), 2, 1, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0098 : BasePool := (.leaf ⟨((1915, 8236, 5348), (9820,
    -1595, -1060), (-20, 5452,
    -8389)), 2, 5, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0099 : BasePool := (.node gPool8p78_pool78_part_0097
    gPool8p78_pool78_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0100 : BasePool := (.node gPool8p78_pool78_part_0096
    gPool8p78_pool78_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0101 : BasePool := (.leaf ⟨((-1709, -6712, -7220), (4840,
    -6955, 5320),
    (-8588, -2584, 4435)), 3, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0102 : BasePool := (.leaf ⟨((6125, 700, 7880), (-7868,
    -499,
    6160), (824,
    -9968, 245)), 3, 1, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0103 : BasePool := (.node gPool8p78_pool78_part_0101
    gPool8p78_pool78_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0104 : BasePool := (.leaf ⟨((4595, -7580, 4640), (7396,
    365,
    -6728), (4928,
    6520, 5771)), 3, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0105 : BasePool := (.leaf ⟨((3445, -9160, 2080), (-9208,
    -3731, -1180), (1856, -1508,
    -9715)), 3, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0106 : BasePool := (.node gPool8p78_pool78_part_0104
    gPool8p78_pool78_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0107 : BasePool := (.node gPool8p78_pool78_part_0103
    gPool8p78_pool78_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0108 : BasePool := (.node gPool8p78_pool78_part_0100
    gPool8p78_pool78_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0109 : BasePool := (.leaf ⟨((-773, 9836, -1660), (836,
    1723,
    9820), (9940, 620, -955)), 4, 1, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0110 : BasePool := (.leaf ⟨((9611, 2048, 1880), (-1760,
    -755, 9820),
    (2152, -9764, -365)), 1, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0111 : BasePool := (.node gPool8p78_pool78_part_0109
    gPool8p78_pool78_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0112 : BasePool := (.leaf ⟨((-1421, 9628, 2320), (6500,
    2675, -7120),
    (-7472, 496, -6635)), 1, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0113 : BasePool := (.leaf ⟨((9605, -2428, 1396), (-1940,
    -2171, 9572),
    (-2020, -9460, -2555)), 2, 5, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0114 : BasePool := (.node gPool8p78_pool78_part_0112
    gPool8p78_pool78_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0115 : BasePool := (.node gPool8p78_pool78_part_0111
    gPool8p78_pool78_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0116 : BasePool := (.leaf ⟨((-2885, 9580, -20), (8620,
    2605, 4360), (4180, 1240, -9005)), 1, 0, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0117 : BasePool := (.leaf ⟨((3725, 4880, 7900), (-4000,
    8525,
    -3380), (-8380, -1900, 5125)), 2, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0118 : BasePool := (.node gPool8p78_pool78_part_0116
    gPool8p78_pool78_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0119 : BasePool := (.leaf ⟨((5125, -3380, 7900), (-5564,
    -8315, 52), (6548, -4420, -6139)), 1, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0120 : BasePool := (.leaf ⟨((6125, -5884, 5288), (-5380,
    1805,
    8240), (-5800, -7888, -2059)), 1, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0121 : BasePool := (.node gPool8p78_pool78_part_0119
    gPool8p78_pool78_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0122 : BasePool := (.node gPool8p78_pool78_part_0118
    gPool8p78_pool78_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0123 : BasePool := (.node gPool8p78_pool78_part_0115
    gPool8p78_pool78_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0124 : BasePool := (.node gPool8p78_pool78_part_0108
    gPool8p78_pool78_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0125 : BasePool := (.node gPool8p78_pool78_part_0093
    gPool8p78_pool78_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0126 : BasePool := (.node gPool8p78_pool78_part_0062
    gPool8p78_pool78_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0127 : BasePool := (.leaf ⟨((2285, -8120, -5380), (8744,
    -725, 4808), (-4292, -5800, 6931)), 3, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0128 : BasePool := (.leaf ⟨((-6005, 2048, -7736), (-4640,
    6989, 5452), (6520, 6860, -3245)), 3, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0129 : BasePool := (.node gPool8p78_pool78_part_0127
    gPool8p78_pool78_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0130 : BasePool := (.leaf ⟨((-2803, -9596, 400), (9604,
    -2797, 200), (-80, 440, 9995)), 4, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0131 : BasePool := (.leaf ⟨((5365, 8120, 2320), (-6728,
    5771, -4640), (-5104, 928, 8555)), 3, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0132 : BasePool := (.node gPool8p78_pool78_part_0130
    gPool8p78_pool78_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0133 : BasePool := (.node gPool8p78_pool78_part_0129
    gPool8p78_pool78_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0134 : BasePool := (.leaf ⟨((-8505, -3930, 3510), (2790,
    2295, 9330), (-4470, 8910, -855)), 0, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0135 : BasePool := (.leaf ⟨((-595, -9160, 3980), (4760,
    3245, 8180), (-8780, 2380, 4165)), 1, 0, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0136 : BasePool := (.node gPool8p78_pool78_part_0134
    gPool8p78_pool78_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0137 : BasePool := (.leaf ⟨((-7685, -4820, 4220), (6380,
    -6355, 4360), (580, 6040, 7955)), 2, 0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0138 : BasePool := (.leaf ⟨((-7675, -5620, 3100), (5300,
    -8275, -1880), (3620, 200, 9325)), 2, 0, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0139 : BasePool := (.node gPool8p78_pool78_part_0137
    gPool8p78_pool78_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0140 : BasePool := (.node gPool8p78_pool78_part_0136
    gPool8p78_pool78_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0141 : BasePool := (.node gPool8p78_pool78_part_0133
    gPool8p78_pool78_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0142 : BasePool := (.leaf ⟨((-8525, -1100, 5120), (620,
    -9925, -1100), (5200, -620, 8525)), 2, 0,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0143 : BasePool := (.leaf ⟨((-8793, 4710, -774), (174,
    -1305, -9918), (-4770, -8730, 1065)), 0, 2, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0144 : BasePool := (.node gPool8p78_pool78_part_0142
    gPool8p78_pool78_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0145 : BasePool := (.leaf ⟨((5895, 2430, -7710), (7830,
    -4089, 4698), (-2010, -8802, -4311)), 0, 5,
    14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0146 : BasePool := (.leaf ⟨((2439, 7302, 6390), (8898,
    -4311, 1530), (3870, 5310, -7545)), 0, 1, 9,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0147 : BasePool := (.node gPool8p78_pool78_part_0145
    gPool8p78_pool78_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0148 : BasePool := (.node gPool8p78_pool78_part_0144
    gPool8p78_pool78_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0149 : BasePool := (.leaf ⟨((3417, -9306, 1350), (-8910,
    -2745, 3630), (-3006, -2442,
    -9225)), 0, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0150 : BasePool := (.leaf ⟨((9495, 3150, -150), (-2790,
    8169, -5058), (-1470, 4842,
    8631)), 0, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0151 : BasePool := (.node gPool8p78_pool78_part_0149
    gPool8p78_pool78_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0152 : BasePool := (.leaf ⟨((4795, -4820, -7340), (5156,
    8315, -2092), (7108,
    -2780, 6469)), 1, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0153 : BasePool := (.leaf ⟨((8389, 1060, -5348), (5452,
    -1595, 8236), (20, -9820,
    -1915)), 1, 2, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0154 : BasePool := (.node gPool8p78_pool78_part_0152
    gPool8p78_pool78_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0155 : BasePool := (.node gPool8p78_pool78_part_0151
    gPool8p78_pool78_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0156 : BasePool := (.node gPool8p78_pool78_part_0148
    gPool8p78_pool78_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0157 : BasePool := (.node gPool8p78_pool78_part_0141
    gPool8p78_pool78_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0158 : BasePool := (.leaf ⟨((-8747, -3560, 3304), (-4040,
    1555, -9020), (2696, -9220, -2797)), 1, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0159 : BasePool := (.leaf ⟨((-3629, -7160, -5972), (9272,
    -3445, -1504), (-980, -6080, 7885)), 1, 2, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0160 : BasePool := (.node gPool8p78_pool78_part_0158
    gPool8p78_pool78_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0161 : BasePool := (.leaf ⟨((-9901, 680, 1268),
    (-1432, -5515, -8224), (140, -8320, 5555)), 1, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0162 : BasePool := (.leaf ⟨((-4613, -8780, -1316),
    (6820, -2555, -6860), (5684, -4060, 7163)), 1, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0163 : BasePool := (.node gPool8p78_pool78_part_0161
    gPool8p78_pool78_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0164 : BasePool := (.node gPool8p78_pool78_part_0160
    gPool8p78_pool78_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0165 : BasePool := (.leaf ⟨((-9989,
    -140, -548), (548, -4795, -8764), (-140, -8780, 4795)), 1, 3, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0166 : BasePool := (.leaf ⟨((6707, -6976,
    2540), (-7424, -6293, 2320), (-20, -3440, -9395)), 1, 4, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0167 : BasePool := (.node gPool8p78_pool78_part_0165
    gPool8p78_pool78_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0168 : BasePool := (.leaf ⟨((8045,
    1064, 5852), (-5320, -3115, 7880), (2660, -9448, -1939)), 1, 5, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0169 : BasePool := (.leaf ⟨((9325, -1352,
    3364), (-200, -9461, -3248), (3620, 2960, -8845)), 1, 5, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0170 : BasePool := (.node gPool8p78_pool78_part_0168
    gPool8p78_pool78_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0171 : BasePool := (.node gPool8p78_pool78_part_0167
    gPool8p78_pool78_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0172 : BasePool := (.node gPool8p78_pool78_part_0164
    gPool8p78_pool78_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0173 : BasePool := (.leaf ⟨((3973, 8764, -2740), (9164,
    -3973, 580), (-580, -2740, -9605)), 2, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0174 : BasePool := (.leaf ⟨((-8147, -200, 5804), (5720,
    -2005, 7960), (1004, 9800, 1747)), 2, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0175 : BasePool := (.node gPool8p78_pool78_part_0173
    gPool8p78_pool78_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0176 : BasePool := (.leaf ⟨((2797, 9220, 2696), (9020,
    -1555, -4040), (-3304, 3560, -8747)), 2, 2, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0177 : BasePool := (.leaf ⟨((1915, 5908, 7844), (-9220,
    -1669, 3508), (3380, -7900, 5125)), 2, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0178 : BasePool := (.node gPool8p78_pool78_part_0176
    gPool8p78_pool78_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0179 : BasePool := (.node gPool8p78_pool78_part_0175
    gPool8p78_pool78_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0180 : BasePool := (.leaf ⟨((1019, -8708, 4820), (8980,
    -1285, -4220), (4292, 4756, 7685)), 3, 1, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0181 : BasePool := (.leaf ⟨((5755, 7340, -3620), (7748,
    -3461, 5300), (2636, -5852, -7675)), 3, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0182 : BasePool := (.node gPool8p78_pool78_part_0180
    gPool8p78_pool78_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0183 : BasePool := (.leaf ⟨((9811, -52, 1960), (1420,
    7085,
    -6920), (-1352, 7064, 6955)), 3, 1, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0184 : BasePool := (.leaf ⟨((6149, 1732, 7700), (7540,
    1595,
    -6380), (-2332, 9724, -325)), 3, 1, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0185 : BasePool := (.node gPool8p78_pool78_part_0183
    gPool8p78_pool78_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0186 : BasePool := (.node gPool8p78_pool78_part_0182
    gPool8p78_pool78_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0187 : BasePool := (.node gPool8p78_pool78_part_0179
    gPool8p78_pool78_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0188 : BasePool := (.node gPool8p78_pool78_part_0172
    gPool8p78_pool78_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0189 : BasePool := (.node gPool8p78_pool78_part_0157
    gPool8p78_pool78_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0190 : BasePool := (.leaf ⟨((5237, 6040, -6016), (7720,
    -6355, 340), (-3616,
    -4820, -7987)), 3, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0191 : BasePool := (.leaf ⟨((8491, 4280, 3112), (5288,
    -7085, -4684), (200, 5620,
    -8275)), 3, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0192 : BasePool := (.node gPool8p78_pool78_part_0190
    gPool8p78_pool78_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0193 : BasePool := (.leaf ⟨((8747, -2696, 4040), (-3304,
    2797, 9020), (-3560,
    -9220, 1555)), 3, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0194 : BasePool := (.leaf ⟨((-8725, 400, 4880), (3248,
    -6989, 6380), (3664, 7148,
    5965)), 3, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0195 : BasePool := (.node gPool8p78_pool78_part_0193
    gPool8p78_pool78_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0196 : BasePool := (.node gPool8p78_pool78_part_0192
    gPool8p78_pool78_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0197 : BasePool := (.leaf ⟨((-3269, 7292, -6020), (6860,
    -2555, -6820),
    (-6508, -6356, -4165)), 3, 4, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0198 : BasePool := (.leaf ⟨((-5365, -7280, 4280), (-7888,
    2509, -5620),
    (3016, -6388, -7085)), 3, 4, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0199 : BasePool := (.node gPool8p78_pool78_part_0197
    gPool8p78_pool78_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0200 : BasePool := (.leaf ⟨((-1595, -8236, 5452), (580,
    5435,
    8380), (-9860, 1652, -389)), 3, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0201 : BasePool := (.leaf ⟨((-7405, -4220, 5240), (-6460,
    6637,
    -3784), (-1880, -6184, -7637)), 3, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0202 : BasePool := (.node gPool8p78_pool78_part_0200
    gPool8p78_pool78_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0203 : BasePool := (.node gPool8p78_pool78_part_0199
    gPool8p78_pool78_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0204 : BasePool := (.node gPool8p78_pool78_part_0196
    gPool8p78_pool78_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0205 : BasePool := (.leaf ⟨((-395, -4960,
    8680), (-4960, -7445, -4480), (8680, -4480, -2165)), 3, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0206 : BasePool := (.leaf ⟨((-1805, 9220,
    -3440), (-5380, -3853, -7504), (-8240, 496, 5653)), 1, 5, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0207 : BasePool := (.node gPool8p78_pool78_part_0205
    gPool8p78_pool78_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0208 : BasePool := (.leaf ⟨((3629,
    9272, -980), (-7160, 3445, 6080), (5972, -1504, 7885)), 2, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0209 : BasePool := (.leaf ⟨((-4987, 8540,
    1516), (-8660, -4805, -1420), (-484, -2020, 9787)), 2, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0210 : BasePool := (.node gPool8p78_pool78_part_0208
    gPool8p78_pool78_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0211 : BasePool := (.node gPool8p78_pool78_part_0207
    gPool8p78_pool78_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0212 : BasePool := (.leaf ⟨((8339, -5348, 1400), (-4060,
    -4205, 8120), (-3752, -7336, -5675)), 3, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0213 : BasePool := (.leaf ⟨((5165, 7480, -4180), (7832,
    -6101, -1240), (-3476, -2632, -9005)), 3, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0214 : BasePool := (.node gPool8p78_pool78_part_0212
    gPool8p78_pool78_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0215 : BasePool := (.leaf ⟨((-6293, 7424, 2320), (3776,
    307,
    9260), (6800, 6700, -2995)), 3, 4, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0216 : BasePool := (.leaf ⟨((-5995, -6640, -4480),
    (-6160,
    245, 7880), (-5120, 7480, -4235)), 1, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0217 : BasePool := (.node gPool8p78_pool78_part_0215
    gPool8p78_pool78_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0218 : BasePool := (.node gPool8p78_pool78_part_0214
    gPool8p78_pool78_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0219 : BasePool := (.node gPool8p78_pool78_part_0211
    gPool8p78_pool78_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0220 : BasePool := (.node gPool8p78_pool78_part_0204
    gPool8p78_pool78_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0221 : BasePool := (.leaf ⟨((6005, -4640, -6520), (-4960,
    -8555, 1520), (-6280, 2320,
    -7435)), 3, 0, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0222 : BasePool := (.leaf ⟨((5655, -3870, -7290), (-4698,
    -8775, 1014), (-6786, 2850,
    -6777)), 0, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0223 : BasePool := (.node gPool8p78_pool78_part_0221
    gPool8p78_pool78_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0224 : BasePool := (.leaf ⟨((-9491, 3160, 188), (-3112,
    -9205, -2384), (-580,
    -2320, 9715)), 2, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0225 : BasePool := (.leaf ⟨((7445, -2912, -6016), (6560,
    1459, 7412), (-1280,
    -9460, 2995)), 3, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0226 : BasePool := (.node gPool8p78_pool78_part_0224
    gPool8p78_pool78_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0227 : BasePool := (.node gPool8p78_pool78_part_0223
    gPool8p78_pool78_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0228 : BasePool := (.leaf ⟨((-3595, -7120, 6040), (4880,
    4085,
    7720), (-7960, 5720, 2005)), 2, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0229 : BasePool := (.leaf ⟨((-1525, 400, -9880), (-4880,
    -8725, 400),
    (-8600, 4880, 1525)), 3, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0230 : BasePool := (.node gPool8p78_pool78_part_0228
    gPool8p78_pool78_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0231 : BasePool := (.leaf ⟨((6989, -3248, -6380), (-4640,
    -8845,
    -580), (-5452, 3364, -7685)), 4, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0232 : BasePool := (.leaf ⟨((245, 9800, -2000), (200,
    -2005,
    -9800),
    (-10000, 200, -245)), 2, 0, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0233 : BasePool := (.node gPool8p78_pool78_part_0231
    gPool8p78_pool78_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0234 : BasePool := (.node gPool8p78_pool78_part_0230
    gPool8p78_pool78_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0235 : BasePool := (.node gPool8p78_pool78_part_0227
    gPool8p78_pool78_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0236 : BasePool := (.leaf ⟨((1065, -6570, -7470),
    (-9054, -3753, 2010), (-4122, 6546, -6345)), 0, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0237 : BasePool := (.leaf ⟨((4205, -4060, 8120),
    (2660, -8005, -5380), (8680, 4420, -2285)), 1, 0, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0238 : BasePool := (.node gPool8p78_pool78_part_0236
    gPool8p78_pool78_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0239 : BasePool := (.leaf ⟨((-2439, -9198,
    -3090), (-9702, 2361, 630), (150, 3150, -9495)), 0, 4, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0240 : BasePool := (.leaf ⟨((7085, -5620, 4280),
    (-6388, -2509, 7280), (-3016, -7888, -5365)), 1, 1, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0241 : BasePool := (.node gPool8p78_pool78_part_0239
    gPool8p78_pool78_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0242 : BasePool := (.node gPool8p78_pool78_part_0238
    gPool8p78_pool78_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0243 : BasePool := (.leaf ⟨((205,
    9856, 1708), (1120, 1675, -9800), (-9940, 392, -1069)), 1, 5, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0244 : BasePool := (.leaf ⟨((-6085, 6020,
    -5180), (-7924, -4165, 4468), (532, 6820, 7301)), 2, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0245 : BasePool := (.node gPool8p78_pool78_part_0243
    gPool8p78_pool78_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0246 : BasePool := (.leaf ⟨((-7237, -580,
    -6884), (-6740, -1595, 7220), (-1516, 9860, 763)), 2, 3, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0247 : BasePool := (.leaf ⟨((-7987, 5840,
    -1484), (-2000, -245, 9800), (5684, 8120, 1363)), 2, 3, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0248 : BasePool := (.node gPool8p78_pool78_part_0246
    gPool8p78_pool78_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0249 : BasePool := (.node gPool8p78_pool78_part_0245
    gPool8p78_pool78_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0250 : BasePool := (.node gPool8p78_pool78_part_0242
    gPool8p78_pool78_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0251 : BasePool := (.node gPool8p78_pool78_part_0235
    gPool8p78_pool78_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0252 : BasePool := (.node gPool8p78_pool78_part_0220
    gPool8p78_pool78_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0253 : BasePool := (.node gPool8p78_pool78_part_0189
    gPool8p78_pool78_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0254 : BasePool := (.node gPool8p78_pool78_part_0126
    gPool8p78_pool78_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0255 : BasePool := (.leaf ⟨((-6035, 2020, -7720), (4316,
    -7315, -5288), (-6712,
    -6520, 3541)), 2, 3, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0256 : BasePool := (.leaf ⟨((5515, 7064, -4448), (5720,
    685,
    8180), (6080, -7052,
    -3661)), 3, 5, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0257 : BasePool := (.node gPool8p78_pool78_part_0255
    gPool8p78_pool78_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0258 : BasePool := (.leaf ⟨((6805, 6560, 3280), (-6560,
    3443, 6724), (3280, -6724,
    6643)), 3, 5, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0259 : BasePool := (.leaf ⟨((-5491, -7388, -3920),
    (-2780,
    6035, -7480), (7888, -3016,
    -5365)), 4, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0260 : BasePool := (.node gPool8p78_pool78_part_0258
    gPool8p78_pool78_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0261 : BasePool := (.node gPool8p78_pool78_part_0257
    gPool8p78_pool78_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0262 : BasePool := (.leaf ⟨((6917, -7220, -356), (6460,
    6395, -4180),
    (3244, 2660, 9083)), 4, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0263 : BasePool := (.leaf ⟨((8555, 2320, -4640), (3056,
    -9485, 892), (-4192,
    -2180, -8819)), 4, 3, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0264 : BasePool := (.node gPool8p78_pool78_part_0262
    gPool8p78_pool78_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0265 : BasePool := (.leaf ⟨((-1133, 1544, -9820), (9544,
    2933, -640),
    (2780, -9440, -1805)), 4, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0266 : BasePool := (.leaf ⟨((8429, 5128, 1660), (-4840,
    5845, 6520), (2372,
    -6296, 7405)), 4, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0267 : BasePool := (.node gPool8p78_pool78_part_0265
    gPool8p78_pool78_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0268 : BasePool := (.node gPool8p78_pool78_part_0264
    gPool8p78_pool78_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0269 : BasePool := (.node gPool8p78_pool78_part_0261
    gPool8p78_pool78_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0270 : BasePool := (.leaf ⟨((4757, -176, 8800), (-8624,
    1907, 4700), (-1760, -9820, 755)), 4, 4, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0271 : BasePool := (.leaf ⟨((-4795, -8396, 2572), (-5380,
    5125,
    6700), (-6940, 1828, -6971)), 4, 5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0272 : BasePool := (.node gPool8p78_pool78_part_0270
    gPool8p78_pool78_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0273 : BasePool := (.leaf ⟨((2245, -9380, 2660), (9716,
    1925,
    -1412), (812, 2900, 9541)), 2, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0274 : BasePool := (.leaf ⟨((-9595, 980, -2660), (-2660,
    133, 9644),
    (980, 9956, 133)), 2, 5, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0275 : BasePool := (.node gPool8p78_pool78_part_0273
    gPool8p78_pool78_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0276 : BasePool := (.node gPool8p78_pool78_part_0272
    gPool8p78_pool78_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0277 : BasePool := (.leaf ⟨((-9485, 3136, 548), (-1120,
    -1675,
    -9800), (-2980, -9352, 1939)), 2, 5, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0278 : BasePool := (.leaf ⟨((-8627, -4864, -1420), (3136,
    -2923,
    -9040), (3980, -8240, 4045)), 4, 4, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0279 : BasePool := (.node gPool8p78_pool78_part_0277
    gPool8p78_pool78_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0280 : BasePool := (.leaf ⟨((2605, -9320, -2540), (2104,
    3115, -9272), (9428, 1880, 2771)), 1, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0281 : BasePool := (.leaf ⟨((-2387, 40, 9716), (7880,
    -5845,
    1960), (5684, 8120, 1363)), 2, 3, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0282 : BasePool := (.node gPool8p78_pool78_part_0280
    gPool8p78_pool78_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0283 : BasePool := (.node gPool8p78_pool78_part_0279
    gPool8p78_pool78_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0284 : BasePool := (.node gPool8p78_pool78_part_0276
    gPool8p78_pool78_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0285 : BasePool := (.node gPool8p78_pool78_part_0269
    gPool8p78_pool78_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0286 : BasePool := (.leaf ⟨((-307,
    -10000, 76), (9040, -245, 4280), (-4276, 200, 9043)), 2, 3, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0287 : BasePool := (.leaf ⟨((-8429, 5372,
    -440), (5380, 8435, -80), (328, -304, -9995)), 3, 4, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0288 : BasePool := (.node gPool8p78_pool78_part_0286
    gPool8p78_pool78_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0289 : BasePool := (.leaf ⟨((-5995, 6640,
    -4480), (-400, -5837, -8116), (-8000, -4684, 3763)), 3, 5, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0290 : BasePool := (.leaf ⟨((5165, -3476,
    7832), (4180, 9005, 1240), (-7480, 2632, 6101)), 3, 5, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0291 : BasePool := (.node gPool8p78_pool78_part_0289
    gPool8p78_pool78_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0292 : BasePool := (.node gPool8p78_pool78_part_0288
    gPool8p78_pool78_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0293 : BasePool := (.leaf ⟨((4595, -7580, -4640), (2660,
    6157, -7424), (8480, 2176, 4843)), 4, 5, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0294 : BasePool := (.leaf ⟨((1065, -6570, 7470), (-8730,
    2985, 3870), (-4770, -6930, -5415)), 0, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0295 : BasePool := (.node gPool8p78_pool78_part_0293
    gPool8p78_pool78_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0296 : BasePool := (.leaf ⟨((-9205, 40, 3920), (-3752,
    -2989, -8780), (1136, -9548, 2765)), 3, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0297 : BasePool := (.leaf ⟨((-3475, -8120, -4700),
    (-7624,
    5365, -3632), (5468, 2320, -8051)), 4, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0298 : BasePool := (.node gPool8p78_pool78_part_0296
    gPool8p78_pool78_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0299 : BasePool := (.node gPool8p78_pool78_part_0295
    gPool8p78_pool78_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0300 : BasePool := (.node gPool8p78_pool78_part_0292
    gPool8p78_pool78_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0301 : BasePool := (.leaf ⟨((8491, 4280, -3112), (5288,
    -7085, 4684), (-200, -5620, -8275)), 4, 2,
    12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0302 : BasePool := (.leaf ⟨((-8203, 304, -5720), (-5104,
    4147, 7540), (2600, 9100, -3245)), 4, 4, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0303 : BasePool := (.node gPool8p78_pool78_part_0301
    gPool8p78_pool78_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0304 : BasePool := (.leaf ⟨((-2555, 4676, 8468), (8780,
    -2555, 4060), (4060, 8468, -3451)), 4, 5, 1,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0305 : BasePool := (.leaf ⟨((-5125, -7844, 3508), (3380,
    1915, 9220), (-7900, 5908, 1669)), 4, 5, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0306 : BasePool := (.node gPool8p78_pool78_part_0304
    gPool8p78_pool78_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0307 : BasePool := (.node gPool8p78_pool78_part_0303
    gPool8p78_pool78_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0308 : BasePool := (.leaf ⟨((3245, 4760, -8180), (-9160,
    -595, -3980), (-2380, 8780, 4165)), 2, 0,
    15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0309 : BasePool := (.leaf ⟨((245, -7880, 6160), (-7480,
    -4235, -5120), (6640, -4480, -5995)), 4, 0, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0310 : BasePool := (.node gPool8p78_pool78_part_0308
    gPool8p78_pool78_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0311 : BasePool := (.leaf ⟨((2871, -9570, 522), (-4470,
    -855, 8910), (-8478, -2790, -4521)), 0, 3,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0312 : BasePool := (.leaf ⟨((8491, -4760, -2312), (-2312,
    595, -9716), (4760, 8780, -595)), 1, 2, 6,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0313 : BasePool := (.node gPool8p78_pool78_part_0311
    gPool8p78_pool78_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0314 : BasePool := (.node gPool8p78_pool78_part_0310
    gPool8p78_pool78_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0315 : BasePool := (.node gPool8p78_pool78_part_0307
    gPool8p78_pool78_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0316 : BasePool := (.node gPool8p78_pool78_part_0300
    gPool8p78_pool78_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0317 : BasePool := (.node gPool8p78_pool78_part_0285
    gPool8p78_pool78_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0318 : BasePool := (.leaf ⟨((-2821, 6380, 7172), (-1628,
    -7685,
    6196), (9460, 580, 3205)), 1, 2, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0319 : BasePool := (.leaf ⟨((-9485, 2980, 1120), (-548,
    1939, -9800),
    (-3136, -9352, -1675)), 1, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0320 : BasePool := (.node gPool8p78_pool78_part_0318
    gPool8p78_pool78_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0321 : BasePool := (.leaf ⟨((365, -2152, 9764), (1880,
    9611,
    2048), (-9820, 1760, 755)), 1, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0322 : BasePool := (.leaf ⟨((-4915, 4880, -7220), (7664,
    -1525, -6248),
    (-4148, -8600, -2989)), 2, 2, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0323 : BasePool := (.node gPool8p78_pool78_part_0321
    gPool8p78_pool78_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0324 : BasePool := (.node gPool8p78_pool78_part_0320
    gPool8p78_pool78_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0325 : BasePool := (.leaf ⟨((-7493, 1180, 6524), (-2540,
    -9605, -1180), (6124, -2540, 7493)), 2, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0326 : BasePool := (.leaf ⟨((-1595, 7220, -6740), (2204,
    -6395, -7372), (-9628, -2660, -571)), 3, 3, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0327 : BasePool := (.node gPool8p78_pool78_part_0325
    gPool8p78_pool78_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0328 : BasePool := (.leaf ⟨((8275, 1880, 5300),
    (-4376, 8075, 3968), (-3532, -5600, 7501)), 4, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0329 : BasePool := (.leaf ⟨((-2605, -3560, 8980),
    (-5288, 8309, 1760), (-8084, -4288, -4045)), 4, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0330 : BasePool := (.node gPool8p78_pool78_part_0328
    gPool8p78_pool78_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0331 : BasePool := (.node gPool8p78_pool78_part_0327
    gPool8p78_pool78_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0332 : BasePool := (.node gPool8p78_pool78_part_0324
    gPool8p78_pool78_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0333 : BasePool := (.leaf ⟨((-8725, 400, -4880), (3248,
    -6989, -6380), (-3664, -7148, 5965)), 4, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0334 : BasePool := (.leaf ⟨((-493, 1624, -9860), (-9976,
    493, 580), (580, 9860, 1595)), 4, 4, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0335 : BasePool := (.node gPool8p78_pool78_part_0333
    gPool8p78_pool78_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0336 : BasePool := (.leaf ⟨((-153, 6654, -7470), (1770,
    -7335, -6570), (-9846, -1422, -1065)), 0, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0337 : BasePool := (.leaf ⟨((-1555, -2180, -9640),
    (-9220,
    3835, 620), (3560, 8980, -2605)), 3, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0338 : BasePool := (.node gPool8p78_pool78_part_0336
    gPool8p78_pool78_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0339 : BasePool := (.node gPool8p78_pool78_part_0335
    gPool8p78_pool78_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0340 : BasePool := (.leaf ⟨((585, 9786, 1998), (9870,
    -873,
    1386), (1530, 1890, -9705)), 0, 5, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0341 : BasePool := (.leaf ⟨((-3923, -5900, 7064), (-6860,
    -3245, -6520), (6136, -7400, -2773)), 2, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0342 : BasePool := (.node gPool8p78_pool78_part_0340
    gPool8p78_pool78_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0343 : BasePool := (.leaf ⟨((2675, 5380, 8000), (-1796,
    8435, -5072), (-9472, -80, 3221)), 3, 3, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0344 : BasePool := (.leaf ⟨((8005, -4060, 4420), (-5900,
    -3973, 7036), (-1100, -8236, -5573)), 3, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0345 : BasePool := (.node gPool8p78_pool78_part_0343
    gPool8p78_pool78_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0346 : BasePool := (.node gPool8p78_pool78_part_0342
    gPool8p78_pool78_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0347 : BasePool := (.node gPool8p78_pool78_part_0339
    gPool8p78_pool78_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0348 : BasePool := (.node gPool8p78_pool78_part_0332
    gPool8p78_pool78_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0349 : BasePool := (.leaf ⟨((-3605, 5840, -7280), (9040,
    245, -4280), (-2320, -8120,
    -5365)), 3, 0, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0350 : BasePool := (.leaf ⟨((-2005, 9800, -200), (7720,
    1453, -6196), (-6040, -1396,
    -7853)), 2, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0351 : BasePool := (.node gPool8p78_pool78_part_0349
    gPool8p78_pool78_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0352 : BasePool := (.leaf ⟨((-7315, 2020, -6520), (-6820,
    -2555, 6860), (-280,
    9460, 3245)), 3, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0353 : BasePool := (.leaf ⟨((-393, 7974, 6030), (-9810,
    855,
    -1770), (-1926, -5982,
    7785)), 0, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0354 : BasePool := (.node gPool8p78_pool78_part_0352
    gPool8p78_pool78_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0355 : BasePool := (.node gPool8p78_pool78_part_0351
    gPool8p78_pool78_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0356 : BasePool := (.leaf ⟨((-7335, 498, -6786), (-1770,
    9495, 2610),
    (6570, 3114, -6873)), 0, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0357 : BasePool := (.leaf ⟨((1555, 9220, -3560), (-6404,
    -1805, -7472),
    (-7528, 3440, 5621)), 1, 2, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0358 : BasePool := (.node gPool8p78_pool78_part_0356
    gPool8p78_pool78_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0359 : BasePool := (.leaf ⟨((-7685, 4820, -4220), (3364,
    8645,
    3748), (5452, 1460, -8261)), 3, 3, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0360 : BasePool := (.leaf ⟨((725, 9512, 3016), (5800,
    2059,
    -7888),
    (-8120, 2320, -5365)), 2, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0361 : BasePool := (.node gPool8p78_pool78_part_0359
    gPool8p78_pool78_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0362 : BasePool := (.node gPool8p78_pool78_part_0358
    gPool8p78_pool78_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0363 : BasePool := (.node gPool8p78_pool78_part_0355
    gPool8p78_pool78_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0364 : BasePool := (.leaf ⟨((8845, 4292, 1856),
    (4060, -9019, 1508), (2320, -580, -9715)), 4, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0365 : BasePool := (.leaf ⟨((-8119, 1058, -5750), (-5842,
    -1081, 8050), (230, 9890, 1495)), 2, 1, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0366 : BasePool := (.node gPool8p78_pool78_part_0364
    gPool8p78_pool78_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0367 : BasePool := (.leaf ⟨((1595, 7220, 6740), (6380,
    -5965, 4880), (7540, 3520, -5555)), 1, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0368 : BasePool := (.leaf ⟨((-2245, 2660, 9380), (8260,
    -4595,
    3280), (5180, 8480, -1165)), 1, 0, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0369 : BasePool := (.node gPool8p78_pool78_part_0367
    gPool8p78_pool78_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0370 : BasePool := (.node gPool8p78_pool78_part_0366
    gPool8p78_pool78_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0371 : BasePool := (.leaf ⟨((-2005, 7720, 6040),
    (5720, -4085, 7120), (7960, 4880, -3595)), 4, 0, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0372 : BasePool := (.leaf ⟨((5675, 1400, 8120), (8120,
    725, -5800), (-1400, 9880, -725)), 1, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0373 : BasePool := (.node gPool8p78_pool78_part_0371
    gPool8p78_pool78_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0374 : BasePool := (.leaf ⟨((-1285, -9820, -1420),
    (4220, 755, -9040), (8980, -1760, 4045)), 1, 0, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0375 : BasePool := (.leaf ⟨((-5515, -8320, -680),
    (-6080, 3445, 7160), (-5720, 4360, -6955)), 2, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0376 : BasePool := (.node gPool8p78_pool78_part_0374
    gPool8p78_pool78_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0377 : BasePool := (.node gPool8p78_pool78_part_0373
    gPool8p78_pool78_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0378 : BasePool := (.node gPool8p78_pool78_part_0370
    gPool8p78_pool78_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0379 : BasePool := (.node gPool8p78_pool78_part_0363
    gPool8p78_pool78_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0380 : BasePool := (.node gPool8p78_pool78_part_0348
    gPool8p78_pool78_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0381 : BasePool := (.node gPool8p78_pool78_part_0317
    gPool8p78_pool78_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0382 : BasePool := (.leaf ⟨((365, 9820, 1880), (-7580,
    -955,
    6460), (6520, -1660, 7405)), 3, 0, 23,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0383 : BasePool := (.leaf ⟨((4045, 6380, 6560), (-3980,
    7685, -5020), (-8240, -580, 5645)), 4, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0384 : BasePool := (.node gPool8p78_pool78_part_0382
    gPool8p78_pool78_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0385 : BasePool := (.leaf ⟨((5415, 7470, 3870), (8406,
    -4617, -2850), (-342, 4794, -8775)), 0, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0386 : BasePool := (.leaf ⟨((-2199, 7218, -6570), (-6282,
    -6201, -4710), (-7470, 3090, 5895)), 0, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0387 : BasePool := (.node gPool8p78_pool78_part_0385
    gPool8p78_pool78_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0388 : BasePool := (.node gPool8p78_pool78_part_0384
    gPool8p78_pool78_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0389 : BasePool := (.leaf ⟨((-5145, -3510, -7830), (1890,
    -9369, 2958), (-8370, 42, 5481)), 0, 5,
    4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0390 : BasePool := (.leaf ⟨((5625, 5454, 6222), (-4950,
    8247, -2754), (-6630, -1530, 7335)), 0, 5, 5,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0391 : BasePool := (.node gPool8p78_pool78_part_0389
    gPool8p78_pool78_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0392 : BasePool := (.leaf ⟨((-1575, 9222, 3546), (-9870,
    -1305, -990), (-450, -3654, 9303)), 0, 5,
    22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0393 : BasePool := (.leaf ⟨((3255, 3078, 8946), (6030,
    6615,
    -4470), (-7290, 6846, 297)), 0, 6, 18,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0394 : BasePool := (.node gPool8p78_pool78_part_0392
    gPool8p78_pool78_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0395 : BasePool := (.node gPool8p78_pool78_part_0391
    gPool8p78_pool78_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0396 : BasePool := (.node gPool8p78_pool78_part_0388
    gPool8p78_pool78_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0397 : BasePool := (.leaf ⟨((3255, -3078, -8946), (-6030,
    6615, -4470), (7290, 6846,
    297)), 0, 6, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0398 : BasePool := (.leaf ⟨((3835, -9220, -620), (-2180,
    -1555, 9640), (-8980, -3560,
    -2605)), 3, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0399 : BasePool := (.node gPool8p78_pool78_part_0397
    gPool8p78_pool78_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0400 : BasePool := (.leaf ⟨((1595, -6740, -7220), (-7540,
    -5555, 3520), (-6380,
    4880, -5965)), 4, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0401 : BasePool := (.leaf ⟨((1929, 4122, 8910), (-8478,
    -3879, 3630), (4950, -8250,
    2745)), 0, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0402 : BasePool := (.node gPool8p78_pool78_part_0400
    gPool8p78_pool78_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0403 : BasePool := (.node gPool8p78_pool78_part_0399
    gPool8p78_pool78_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0404 : BasePool := (.leaf ⟨((585, 6630, 7470), (8814,
    3177,
    -3510), (-4698,
    6786, -5655)), 0, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0405 : BasePool := (.leaf ⟨((-4551, 8910, -18), (8730,
    4455,
    -2010), (-1782, -930,
    -9801)), 0, 2, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0406 : BasePool := (.node gPool8p78_pool78_part_0404
    gPool8p78_pool78_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0407 : BasePool := (.leaf ⟨((-567, 3630, 9306), (7194,
    6615,
    -2142), (-6930,
    6570, -2985)), 0, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0408 : BasePool := (.leaf ⟨((-2985, -9414, -1602),
    (-3870,
    2727, -8814), (8730,
    -2010, -4455)), 0, 5, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0409 : BasePool := (.node gPool8p78_pool78_part_0407
    gPool8p78_pool78_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0410 : BasePool := (.node gPool8p78_pool78_part_0406
    gPool8p78_pool78_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0411 : BasePool := (.node gPool8p78_pool78_part_0403
    gPool8p78_pool78_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0412 : BasePool := (.node gPool8p78_pool78_part_0396
    gPool8p78_pool78_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0413 : BasePool := (.leaf ⟨((-9495, -3150, 150),
    (630, -2361, -9702), (3090, -9198, 2439)), 0, 6, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0414 : BasePool := (.leaf ⟨((5415, -7578, 3654),
    (-4770, -6345, -6090), (6930, 1554, -7047)), 0, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0415 : BasePool := (.node gPool8p78_pool78_part_0413
    gPool8p78_pool78_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0416 : BasePool := (.leaf ⟨((855, -8922, 4446),
    (9330, -855, -3510), (3510, 4446, 8247)), 0, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0417 : BasePool := (.leaf ⟨((9203, 3920, -196), (-3920,
    9205, 40), (196, 40, 10003)), 1, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0418 : BasePool := (.node gPool8p78_pool78_part_0416
    gPool8p78_pool78_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0419 : BasePool := (.node gPool8p78_pool78_part_0415
    gPool8p78_pool78_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0420 : BasePool := (.leaf ⟨((9019, 4060, -1508),
    (-2708, 8005, 5356), (3380, -4420, 8315)), 1, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0421 : BasePool := (.leaf ⟨((-4165, 8180, 3980),
    (-5596, -5755, 5972), (7172, 260, 6971)), 1, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0422 : BasePool := (.node gPool8p78_pool78_part_0420
    gPool8p78_pool78_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0423 : BasePool := (.leaf ⟨((-3571, -9040,
    2372), (9328, -3605, 304), (580, 2320, 9715)), 1, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0424 : BasePool := (.leaf ⟨((1285, 8980, -4220),
    (7004, -3835, -6028), (-7028, -2180, -6779)), 1, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0425 : BasePool := (.node gPool8p78_pool78_part_0423
    gPool8p78_pool78_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0426 : BasePool := (.node gPool8p78_pool78_part_0422
    gPool8p78_pool78_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0427 : BasePool := (.node gPool8p78_pool78_part_0419
    gPool8p78_pool78_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0428 : BasePool := (.leaf ⟨((8315, 3380, -4420), (-5564,
    5125, -6548), (52, 7900, 6139)), 1, 3, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0429 : BasePool := (.leaf ⟨((-3595,
    -7120, -6040), (9296, -2125, -3028), (872, -6700, 7379)), 1, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0430 : BasePool := (.node gPool8p78_pool78_part_0428
    gPool8p78_pool78_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0431 : BasePool := (.leaf ⟨((2125, 7120, 6700), (9296,
    -3595, 872), (3028, 6040, -7379)), 1, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0432 : BasePool := (.leaf ⟨((-4019, 9040, 1492), (-2992,
    245, -9544), (-8660, -4280, 2605)), 1, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0433 : BasePool := (.node gPool8p78_pool78_part_0431
    gPool8p78_pool78_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0434 : BasePool := (.node gPool8p78_pool78_part_0430
    gPool8p78_pool78_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0435 : BasePool := (.leaf ⟨((-9715, -2080, -1180), (1856,
    -3445, -9208), (1508, -9160, 3731)), 1, 3, 16,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0436 : BasePool := (.leaf ⟨((8555, 4880, 1760), (-5104,
    8525, 1172), (-928, -1900, 9779)), 1, 3, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0437 : BasePool := (.node gPool8p78_pool78_part_0435
    gPool8p78_pool78_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0438 : BasePool := (.leaf ⟨((-5845, 8120, -40), (-7016,
    -5075, -5012), (-4088, -2900, 8659)), 1, 3, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0439 : BasePool := (.leaf ⟨((-9715, -2320, -580), (2384,
    -9205, -3112), (188, -3160, 9491)), 1, 3, 18,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0440 : BasePool := (.node gPool8p78_pool78_part_0438
    gPool8p78_pool78_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0441 : BasePool := (.node gPool8p78_pool78_part_0437
    gPool8p78_pool78_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0442 : BasePool := (.node gPool8p78_pool78_part_0434
    gPool8p78_pool78_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0443 : BasePool := (.node gPool8p78_pool78_part_0427
    gPool8p78_pool78_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0444 : BasePool := (.node gPool8p78_pool78_part_0412
    gPool8p78_pool78_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0445 : BasePool := (.leaf ⟨((-755, 9820, -1760), (-9764,
    -365,
    2152), (2048, 1880, 9611)), 1, 3, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0446 : BasePool := (.leaf ⟨((9589, -200, 2848), (2552,
    5075,
    -8236),
    (-1280, 8620, 4915)), 1, 3, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0447 : BasePool := (.node gPool8p78_pool78_part_0445
    gPool8p78_pool78_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0448 : BasePool := (.leaf ⟨((-8275, -5620, 200), (1676,
    -2125,
    9632), (-5368, 8000, 2699)), 1, 3, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0449 : BasePool := (.leaf ⟨((4987, -8660, 484), (-8540,
    -4805, 2020),
    (-1516, -1420, -9787)), 1, 3, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0450 : BasePool := (.node gPool8p78_pool78_part_0448
    gPool8p78_pool78_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0451 : BasePool := (.node gPool8p78_pool78_part_0447
    gPool8p78_pool78_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0452 : BasePool := (.leaf ⟨((6989, -400, 7148), (3248,
    -8725, -3664), (6380, 4880, -5965)), 1, 3, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0453 : BasePool := (.leaf ⟨((-1805, -6404, -7472), (9220,
    1555, -3560), (3440, -7528, 5621)), 1, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0454 : BasePool := (.node gPool8p78_pool78_part_0452
    gPool8p78_pool78_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0455 : BasePool := (.leaf ⟨((1165, 9892, -944), (-9380,
    781, -3392), (-3280, 1280, 9365)), 1, 5, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0456 : BasePool := (.leaf ⟨((-3245, 8716, 3688), (-2380,
    -4525,
    8600), (9160, 1912, 3541)), 1, 5, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0457 : BasePool := (.node gPool8p78_pool78_part_0455
    gPool8p78_pool78_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0458 : BasePool := (.node gPool8p78_pool78_part_0454
    gPool8p78_pool78_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0459 : BasePool := (.node gPool8p78_pool78_part_0451
    gPool8p78_pool78_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0460 : BasePool := (.leaf ⟨((-5075, 5656,
    6508), (8120, 5675, 1400), (-2900, 5992, -7469)), 1, 5, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0461 : BasePool := (.leaf ⟨((9005, 3500, 2600),
    (20, 5933, -8056), (-4360, 7256, 5333)), 1, 5, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0462 : BasePool := (.node gPool8p78_pool78_part_0460
    gPool8p78_pool78_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0463 : BasePool := (.leaf ⟨((-6085, -7924, -532),
    (-6020, 4165, 6820), (-5180, 4468, -7301)), 1, 5, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0464 : BasePool := (.leaf ⟨((4205, -8680, 2660),
    (-8120, -4907, -3176), (4060, -824, -9107)), 1, 5, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0465 : BasePool := (.node gPool8p78_pool78_part_0463
    gPool8p78_pool78_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0466 : BasePool := (.node gPool8p78_pool78_part_0462
    gPool8p78_pool78_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0467 : BasePool := (.leaf ⟨((4915,
    2848, 8236), (-1280, 9589, -2552), (-8620, 200, 5075)), 1, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0468 : BasePool := (.leaf ⟨((-4045, -1168,
    -9076), (-8240, -3851, 4168), (-3980, 9160, 595)), 1, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0469 : BasePool := (.node gPool8p78_pool78_part_0467
    gPool8p78_pool78_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0470 : BasePool := (.leaf ⟨((595, -8780,
    -4760), (-4940, -4403, 7504), (-8680, 1904, -4597)), 1, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0471 : BasePool := (.leaf ⟨((-755, 6976,
    7132), (9920, -235, 1280), (1060, 7168, -6899)), 1, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0472 : BasePool := (.node gPool8p78_pool78_part_0470
    gPool8p78_pool78_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0473 : BasePool := (.node gPool8p78_pool78_part_0469
    gPool8p78_pool78_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0474 : BasePool := (.node gPool8p78_pool78_part_0466
    gPool8p78_pool78_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0475 : BasePool := (.node gPool8p78_pool78_part_0459
    gPool8p78_pool78_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0476 : BasePool := (.leaf ⟨((4805, -8764, 452), (-1420,
    -1285, -9820), (8660, 4652, -1861)), 1, 6, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0477 : BasePool := (.leaf ⟨((-2605, 4280, 8660), (-1240,
    8747, -4696), (-9580, -2296, -1747)), 1, 6, 18,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0478 : BasePool := (.node gPool8p78_pool78_part_0476
    gPool8p78_pool78_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0479 : BasePool := (.leaf ⟨((-3245, 9400, -1100), (-280,
    1067, 9944), (9460, 3256, -83)), 1, 6, 18,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0480 : BasePool := (.leaf ⟨((-2285, 9724, 568), (-4420,
    -1555, 8840), (8680, 1768, 4651)), 1, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0481 : BasePool := (.node gPool8p78_pool78_part_0479
    gPool8p78_pool78_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0482 : BasePool := (.node gPool8p78_pool78_part_0478
    gPool8p78_pool78_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0483 : BasePool := (.leaf ⟨((2245, 5908, 7756), (-8260,
    5381, -1708), (-5180, -6020, 6085)), 1, 6,
    23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0484 : BasePool := (.leaf ⟨((-4205, 4060, 8120), (5348,
    8339, -1400), (-7336, 3752, -5675)), 2, 1, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0485 : BasePool := (.node gPool8p78_pool78_part_0483
    gPool8p78_pool78_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0486 : BasePool := (.leaf ⟨((595, 9160, 3980), (-4168,
    3851,
    -8240), (-9076, -1168, 4045)), 2, 1, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0487 : BasePool := (.leaf ⟨((493, 1624, 9860), (7624,
    -6443,
    680), (6460, 7480, -1555)), 2, 1, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0488 : BasePool := (.node gPool8p78_pool78_part_0486
    gPool8p78_pool78_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0489 : BasePool := (.node gPool8p78_pool78_part_0485
    gPool8p78_pool78_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0490 : BasePool := (.node gPool8p78_pool78_part_0482
    gPool8p78_pool78_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0491 : BasePool := (.leaf ⟨((4973, 8264, -2660), (-7736,
    2827, -5680), (-3940, 4880, 7795)),
    2, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0492 : BasePool := (.leaf ⟨((-251, -9068, 4220), (-1180,
    -4165, -9020), (9932, -724, -965)), 2, 1,
    7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0493 : BasePool := (.node gPool8p78_pool78_part_0491
    gPool8p78_pool78_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0494 : BasePool := (.leaf ⟨((-4805, -6740, -5620), (6332,
    -7099, 3100), (-6076, -2068, 7675)), 2,
    1, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0495 : BasePool := (.leaf ⟨((5845, 1960, 7880), (2312,
    -9709, 700), (7784, 1412, -6125)), 2, 1, 21,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0496 : BasePool := (.node gPool8p78_pool78_part_0494
    gPool8p78_pool78_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0497 : BasePool := (.node gPool8p78_pool78_part_0493
    gPool8p78_pool78_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0498 : BasePool := (.leaf ⟨((-5165, -5720, 6380), (1672,
    -7979, -5800), (8404, -1928,
    5075)), 2, 1, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0499 : BasePool := (.leaf ⟨((1805, 9440, -2780), (9248,
    -661, 3760), (3364, -3248, -8845)),
    2, 1, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0500 : BasePool := (.node gPool8p78_pool78_part_0498
    gPool8p78_pool78_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0501 : BasePool := (.leaf ⟨((1669, 9220, -3508), (-5908,
    -1915, -7844), (-7900, 3380,
    5125)), 2, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0502 : BasePool := (.leaf ⟨((-1453, -7720, 6196), (-9800,
    2005, 200), (-1396, -6040,
    -7853)), 2, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0503 : BasePool := (.node gPool8p78_pool78_part_0501
    gPool8p78_pool78_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0504 : BasePool := (.node gPool8p78_pool78_part_0500
    gPool8p78_pool78_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0505 : BasePool := (.node gPool8p78_pool78_part_0497
    gPool8p78_pool78_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0506 : BasePool := (.node gPool8p78_pool78_part_0490
    gPool8p78_pool78_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0507 : BasePool := (.node gPool8p78_pool78_part_0475
    gPool8p78_pool78_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0508 : BasePool := (.node gPool8p78_pool78_part_0444
    gPool8p78_pool78_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0509 : BasePool := (.node gPool8p78_pool78_part_0381
    gPool8p78_pool78_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p78_pool78_part_0510 : BasePool := (.node gPool8p78_pool78_part_0254
    gPool8p78_pool78_part_0509)

/-- Generated certificate root. -/
noncomputable def pool78 : BasePool := gPool8p78_pool78_part_0510

theorem pool78_ok : poolValid 23 29 dirs23 dirs29 pool78 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
