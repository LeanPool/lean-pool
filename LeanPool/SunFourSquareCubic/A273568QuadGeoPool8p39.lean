/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p39 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool39` for the quad geo pool8p39 case. -/
noncomputable abbrev gPool8p39_pool39_part_0000 : BasePool := (.leaf ⟨((1675, 1120, 9800), (-3136,
    9485, -548), (-9352, -2980, 1939)), 2, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0001 : BasePool := (.leaf ⟨((-9395, 2320, 2540), (944,
    -5365,
    8392), (3308, 8120, 4819)), 2, 2, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0002 : BasePool := (.node gPool8p39_pool39_part_0000
    gPool8p39_pool39_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0003 : BasePool := (.leaf ⟨((7571, -6280, 1828), (-5128,
    -7435,
    -4304), (4060, 2320, -8845)), 2, 2, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0004 : BasePool := (.leaf ⟨((-325, 7700, -6380), (9988,
    -59,
    -580),
    (-484, -6388, -7685)), 2, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0005 : BasePool := (.node gPool8p39_pool39_part_0003
    gPool8p39_pool39_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0006 : BasePool := (.node gPool8p39_pool39_part_0002
    gPool8p39_pool39_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0007 : BasePool := (.leaf ⟨((-1397, 6496, -7480), (8896,
    4147, 1940), (4360, -6380, -6355)), 2, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0008 : BasePool := (.leaf ⟨((-5933, 8044, 440), (7444,
    5683,
    -3520), (-3080, -1760, -9355)), 2, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0009 : BasePool := (.node gPool8p39_pool39_part_0007
    gPool8p39_pool39_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0010 : BasePool := (.leaf ⟨((365, 1880, 9820), (-2152,
    9611, -1760), (-9764, -2048, 755)), 2, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0011 : BasePool := (.leaf ⟨((2933, -9544, 640), (-1544,
    -1133,
    -9820), (9440, 2780, -1805)), 2, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0012 : BasePool := (.node gPool8p39_pool39_part_0010
    gPool8p39_pool39_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0013 : BasePool := (.node gPool8p39_pool39_part_0009
    gPool8p39_pool39_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0014 : BasePool := (.node gPool8p39_pool39_part_0006
    gPool8p39_pool39_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0015 : BasePool := (.leaf ⟨((3373, -1364,
    9320), (5036, 8627, -560), (-7960, 4880, 3595)), 2, 4, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0016 : BasePool := (.leaf ⟨((8315, 3380, 4420),
    (-1508, 9019, -4060), (-5356, 2708, 8005)), 2, 4, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0017 : BasePool := (.node gPool8p39_pool39_part_0015
    gPool8p39_pool39_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0018 : BasePool := (.leaf ⟨((-3835, 7004,
    6028), (8980, 1285, 4220), (2180, 7028, -6779)), 2, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0019 : BasePool := (.leaf ⟨((-1675, -4984, 8512),
    (-8120, -4205, -4060), (5600, -7588, -3341)), 2, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0020 : BasePool := (.node gPool8p39_pool39_part_0018
    gPool8p39_pool39_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0021 : BasePool := (.node gPool8p39_pool39_part_0017
    gPool8p39_pool39_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0022 : BasePool := (.leaf ⟨((4805,
    452, 8764), (8660, -1861, -4652), (1420, 9820, -1285)), 2, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0023 : BasePool := (.leaf ⟨((-9485, -548,
    -3136), (2980, 1939, -9352), (1120, -9800, -1675)), 2, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0024 : BasePool := (.node gPool8p39_pool39_part_0022
    gPool8p39_pool39_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0025 : BasePool := (.leaf ⟨((-245,
    -9800, 2000), (-7880, -1043, -6076), (6160, -1724, -7693)), 2, 6, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0026 : BasePool := (.leaf ⟨((8525,
    -5120, 1100), (-3616, -4235, 8312), (-3788, -7480, -5459)), 3, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0027 : BasePool := (.node gPool8p39_pool39_part_0025
    gPool8p39_pool39_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0028 : BasePool := (.node gPool8p39_pool39_part_0024
    gPool8p39_pool39_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0029 : BasePool := (.node gPool8p39_pool39_part_0021
    gPool8p39_pool39_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0030 : BasePool := (.node gPool8p39_pool39_part_0014
    gPool8p39_pool39_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0031 : BasePool := (.leaf ⟨((-197, -6940, 7204), (-7340,
    -4795, -4820), (6796, -5380, -4997)), 3,
    2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0032 : BasePool := (.leaf ⟨((-5965, -4880, 6380), (-3664,
    8725, 3248), (-7148, -400, -6989)), 3, 2,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0033 : BasePool := (.node gPool8p39_pool39_part_0031
    gPool8p39_pool39_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0034 : BasePool := (.leaf ⟨((3973, 5900, 7036), (4060,
    -8005, 4420), (8236, 1100, -5573)), 3, 3,
    22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0035 : BasePool := (.leaf ⟨((-7027, -164, -7120), (-6236,
    4973, 6040), (3440, 8680, -3595)), 3, 4, 20,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0036 : BasePool := (.node gPool8p39_pool39_part_0034
    gPool8p39_pool39_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0037 : BasePool := (.node gPool8p39_pool39_part_0033
    gPool8p39_pool39_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0038 : BasePool := (.leaf ⟨((-307, 4276, -9040), (76,
    -9043,
    -4280), (-10000, -200, 245)), 3,
    4, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0039 : BasePool := (.leaf ⟨((-9485, 2180, 2320), (892,
    8819,
    -4640), (-3056, -4192, -8555)), 3, 4,
    22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0040 : BasePool := (.node gPool8p39_pool39_part_0038
    gPool8p39_pool39_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0041 : BasePool := (.leaf ⟨((9349, 668, -3500), (-1420,
    -8315, -5380), (-3268, 5524, -7675)), 3,
    4, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0042 : BasePool := (.leaf ⟨((-325, 9724, -2332), (-6380,
    1595, 7540), (7700, 1732, 6149)), 3, 6, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0043 : BasePool := (.node gPool8p39_pool39_part_0041
    gPool8p39_pool39_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0044 : BasePool := (.node gPool8p39_pool39_part_0040
    gPool8p39_pool39_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0045 : BasePool := (.node gPool8p39_pool39_part_0037
    gPool8p39_pool39_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0046 : BasePool := (.leaf ⟨((1555, -9880, -260), (9880,
    1547, 304), (-260, -304,
    9997)), 3, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0047 : BasePool := (.leaf ⟨((6955, -4840, 5320), (4360,
    8723, 2236), (-5720, 764, 8173)),
    3, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0048 : BasePool := (.node gPool8p39_pool39_part_0046
    gPool8p39_pool39_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0049 : BasePool := (.leaf ⟨((-1067, 9944, -280), (-3256,
    -83, 9460), (9400, 1100, 3245)),
    4, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0050 : BasePool := (.leaf ⟨((-9005, -1240, -4180), (2632,
    6101, -7480), (3476, -7832, -5165)), 4,
    1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0051 : BasePool := (.node gPool8p39_pool39_part_0049
    gPool8p39_pool39_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0052 : BasePool := (.node gPool8p39_pool39_part_0048
    gPool8p39_pool39_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0053 : BasePool := (.leaf ⟨((-6469, 7108, -2780), (7340,
    4795, -4820), (-2092, -5156,
    -8315)), 4, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0054 : BasePool := (.leaf ⟨((8939, 352, 4480), (1120,
    9485,
    -2980), (-4352, 3164, 8435)),
    4, 1, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0055 : BasePool := (.node gPool8p39_pool39_part_0053
    gPool8p39_pool39_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0056 : BasePool := (.leaf ⟨((-8627, 2864, -4180), (3664,
    9227, -1240), (3500, -2600,
    -9005)), 4, 1, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0057 : BasePool := (.leaf ⟨((9197, -3704, -1340), (3896,
    8053, 4480), (-580, -4640,
    8845)), 4, 1, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0058 : BasePool := (.node gPool8p39_pool39_part_0056
    gPool8p39_pool39_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0059 : BasePool := (.node gPool8p39_pool39_part_0055
    gPool8p39_pool39_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0060 : BasePool := (.node gPool8p39_pool39_part_0052
    gPool8p39_pool39_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0061 : BasePool := (.node gPool8p39_pool39_part_0045
    gPool8p39_pool39_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0062 : BasePool := (.node gPool8p39_pool39_part_0030
    gPool8p39_pool39_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0063 : BasePool := (.leaf ⟨((-3595, -4880, 7960),
    (9104, -3725, 1828), (2072, 7900, 5779)), 4, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0064 : BasePool := (.leaf ⟨((8837, -260, 4684), (3700,
    -5755, -7300), (2884, 8180, -4987)), 4, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0065 : BasePool := (.node gPool8p39_pool39_part_0063
    gPool8p39_pool39_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0066 : BasePool := (.leaf ⟨((5125, -5620, 6500),
    (-8324, -5125, 2132), (2132, -6500, -7301)), 4, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0067 : BasePool := (.leaf ⟨((1331, 4180, 8992),
    (-8492, 5165, -1144), (-5120, -7480, 4235)), 4, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0068 : BasePool := (.node gPool8p39_pool39_part_0066
    gPool8p39_pool39_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0069 : BasePool := (.node gPool8p39_pool39_part_0065
    gPool8p39_pool39_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0070 : BasePool := (.leaf ⟨((9715,
    -580, -2320), (2236, 5645, 7952), (848, -8240, 5611)), 4, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0071 : BasePool := (.leaf ⟨((7213, 4820,
    -4984), (-6700, 2995, -6800), (-1784, 8240, 5387)), 4, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0072 : BasePool := (.node gPool8p39_pool39_part_0070
    gPool8p39_pool39_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0073 : BasePool := (.leaf ⟨((9275,
    -620, 3700), (3644, 3835, -8492), (-892, 9220, 3781)), 4, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0074 : BasePool := (.leaf ⟨((-395, 9920,
    -1240), (-6944, -1165, -7108), (-7192, 580, 6931)), 4, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0075 : BasePool := (.node gPool8p39_pool39_part_0073
    gPool8p39_pool39_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0076 : BasePool := (.node gPool8p39_pool39_part_0072
    gPool8p39_pool39_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0077 : BasePool := (.node gPool8p39_pool39_part_0069
    gPool8p39_pool39_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0078 : BasePool := (.leaf ⟨((6989, 2380, -6752), (-5452,
    7885, -2864), (4640, 5680, 6805)), 4, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0079 : BasePool := (.leaf ⟨((1555, 680, 9860), (-8296,
    5515,
    928), (-5372, -8320, 1421)), 4, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0080 : BasePool := (.node gPool8p39_pool39_part_0078
    gPool8p39_pool39_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0081 : BasePool := (.leaf ⟨((6005, 4960, 6280), (-2432,
    -6349, 7340), (7624, -5932, -2605)), 4, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0082 : BasePool := (.leaf ⟨((1915, 3380, -9220), (7868,
    -6149, -620), (-5876, -7132, -3835)), 4, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0083 : BasePool := (.node gPool8p39_pool39_part_0081
    gPool8p39_pool39_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0084 : BasePool := (.node gPool8p39_pool39_part_0080
    gPool8p39_pool39_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0085 : BasePool := (.leaf ⟨((6733, 3056, 6740), (-944,
    -8683, 4880), (7340, -3920, -5555)), 4, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0086 : BasePool := (.leaf ⟨((-5165, -4180, -7480), (8492,
    -1331, -5120), (1144, -8992, 4235)), 4, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0087 : BasePool := (.node gPool8p39_pool39_part_0085
    gPool8p39_pool39_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0088 : BasePool := (.leaf ⟨((1291, 8912, -4360), (-9040,
    -755, -4220), (-4088, 4484, 7955)), 4, 4, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0089 : BasePool := (.leaf ⟨((595, -9160, 3980), (4168,
    3851,
    8240), (-9076, 1168, 4045)), 4, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0090 : BasePool := (.node gPool8p39_pool39_part_0088
    gPool8p39_pool39_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0091 : BasePool := (.node gPool8p39_pool39_part_0087
    gPool8p39_pool39_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0092 : BasePool := (.node gPool8p39_pool39_part_0084
    gPool8p39_pool39_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0093 : BasePool := (.node gPool8p39_pool39_part_0077
    gPool8p39_pool39_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0094 : BasePool := (.leaf ⟨((-2995, -9440, 1420), (1088,
    1141, 9880), (-9484, 3112,
    685)), 4, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0095 : BasePool := (.leaf ⟨((-3595, 7960, -4880), (-2072,
    -5779, -7900), (-9104, -1828,
    3725)), 4, 4, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0096 : BasePool := (.node gPool8p39_pool39_part_0094
    gPool8p39_pool39_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0097 : BasePool := (.leaf ⟨((-2245, -9380, -2660), (3500,
    -3323, 8764), (-9100,
    1036, 4027)), 4, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0098 : BasePool := (.leaf ⟨((205, -1708, -9856), (9940,
    -1069, 392), (-1120, -9800,
    1675)), 4, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0099 : BasePool := (.node gPool8p39_pool39_part_0097
    gPool8p39_pool39_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0100 : BasePool := (.node gPool8p39_pool39_part_0096
    gPool8p39_pool39_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0101 : BasePool := (.leaf ⟨((-2995, 6700, -6800), (9260,
    307, -3776),
    (-2320, -7424, -6293)), 4, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0102 : BasePool := (.leaf ⟨((-6005, -7624, 2432), (-6280,
    2605, -7340),
    (4960, -5932, -6349)), 4, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0103 : BasePool := (.node gPool8p39_pool39_part_0101
    gPool8p39_pool39_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0104 : BasePool := (.leaf ⟨((-9995, -400, 200), (400,
    -9997,
    -4),
    (200, 4, 10003)), 4, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0105 : BasePool := (.leaf ⟨((2245, -9100, 3500), (-2660,
    -4027, -8764), (9380,
    1036, -3323)), 4, 6, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0106 : BasePool := (.node gPool8p39_pool39_part_0104
    gPool8p39_pool39_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0107 : BasePool := (.node gPool8p39_pool39_part_0103
    gPool8p39_pool39_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0108 : BasePool := (.node gPool8p39_pool39_part_0100
    gPool8p39_pool39_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0109 : BasePool := (.leaf ⟨((-2605, 4360, 8620), (-6920,
    5387, -4816), (-6740, -7216, 1613)), 4, 6, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0110 : BasePool := (.leaf ⟨((1235, 9064, -4052), (-9880,
    1525, 400), (980, 3952, 9139)), 4, 6, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0111 : BasePool := (.node gPool8p39_pool39_part_0109
    gPool8p39_pool39_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0112 : BasePool := (.leaf ⟨((-1305, 2610, 9570), (7830,
    -5655, 2610), (6090, 7830, -1305)), 0, 0, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0113 : BasePool := (.leaf ⟨((-1595, -9628, 2204), (-9860,
    1421,
    -928), (580, -2320, -9715)), 4, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0114 : BasePool := (.node gPool8p39_pool39_part_0112
    gPool8p39_pool39_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0115 : BasePool := (.node gPool8p39_pool39_part_0111
    gPool8p39_pool39_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0116 : BasePool := (.leaf ⟨((1495, 230, 9890), (9338,
    -3335, -1334), (3266, 9430, -713)), 4, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0117 : BasePool := (.leaf ⟨((5075, -6380, 5800), (2900,
    -5075,
    -8120), (8120, 5800, -725)), 4, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0118 : BasePool := (.node gPool8p39_pool39_part_0116
    gPool8p39_pool39_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0119 : BasePool := (.leaf ⟨((7015, 5842, 4094), (6670,
    -3335,
    -6670), (-2530, 7406, -6233)), 2, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0120 : BasePool := (.leaf ⟨((-1035, 5520, 8280), (-9936,
    -1035,
    -552), (552, -8280, 5589)), 0, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0121 : BasePool := (.node gPool8p39_pool39_part_0119
    gPool8p39_pool39_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0122 : BasePool := (.node gPool8p39_pool39_part_0118
    gPool8p39_pool39_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0123 : BasePool := (.node gPool8p39_pool39_part_0115
    gPool8p39_pool39_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0124 : BasePool := (.node gPool8p39_pool39_part_0108
    gPool8p39_pool39_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0125 : BasePool := (.node gPool8p39_pool39_part_0093
    gPool8p39_pool39_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0126 : BasePool := (.node gPool8p39_pool39_part_0062
    gPool8p39_pool39_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0127 : BasePool := (.leaf ⟨((7685, 580, -6380), (3364,
    -8845, 3248), (-5452, -4640, -6989)), 4, 3, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0128 : BasePool := (.leaf ⟨((1305, -6090, 7830), (5130,
    -6345, -5790), (8490, 4770, 2295)), 0, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0129 : BasePool := (.node gPool8p39_pool39_part_0127
    gPool8p39_pool39_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0130 : BasePool := (.leaf ⟨((1065, -4770, 8730), (7470,
    -5415, -3870), (6570, 6930, 2985)), 0, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0131 : BasePool := (.leaf ⟨((-205, 6860, -7280), (9940,
    955,
    620), (1120, -7220, -6835)), 2, 0, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0132 : BasePool := (.node gPool8p39_pool39_part_0130
    gPool8p39_pool39_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0133 : BasePool := (.node gPool8p39_pool39_part_0129
    gPool8p39_pool39_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0134 : BasePool := (.leaf ⟨((-4795, 5380, -6940), (2980,
    8435, 4480), (8260, 80, -5645)), 3, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0135 : BasePool := (.leaf ⟨((2995, -3700, -8800), (6700,
    -5755, 4700), (-6800, -7300, 755)), 4, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0136 : BasePool := (.node gPool8p39_pool39_part_0134
    gPool8p39_pool39_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0137 : BasePool := (.leaf ⟨((-3335, 9338, -1334), (230,
    1495, 9890), (9430, 3266, -713)), 3, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0138 : BasePool := (.leaf ⟨((755, -9820, -1760), (-4220,
    1285, -8980), (9040, 1420, -4045)), 2, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0139 : BasePool := (.node gPool8p39_pool39_part_0137
    gPool8p39_pool39_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0140 : BasePool := (.node gPool8p39_pool39_part_0136
    gPool8p39_pool39_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0141 : BasePool := (.node gPool8p39_pool39_part_0133
    gPool8p39_pool39_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0142 : BasePool := (.leaf ⟨((1285, 4220, 8980), (9820,
    755,
    -1760), (-1420, 9040, -4045)), 3, 0,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0143 : BasePool := (.leaf ⟨((-1805, 3440, -9220), (640,
    9395, 3380), (9820, 20, -1915)), 4, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0144 : BasePool := (.node gPool8p39_pool39_part_0142
    gPool8p39_pool39_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0145 : BasePool := (.leaf ⟨((-235, -9920, -1280), (9920,
    -395, 1240), (-1280, -1240, 9845)), 4, 0, 20,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0146 : BasePool := (.leaf ⟨((-2125, 5620, -8000), (-6700,
    5125, 5380), (7120, 6500, 2675)), 4, 0, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0147 : BasePool := (.node gPool8p39_pool39_part_0145
    gPool8p39_pool39_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0148 : BasePool := (.node gPool8p39_pool39_part_0144
    gPool8p39_pool39_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0149 : BasePool := (.leaf ⟨((5895, 7710, -2430), (6954,
    -3303, 6390), (4122, -5454, -7305)), 0, 1,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0150 : BasePool := (.leaf ⟨((3417, -8910, 3006), (9306,
    2745, -2442), (1350, 3630, 9225)), 0, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0151 : BasePool := (.node gPool8p39_pool39_part_0149
    gPool8p39_pool39_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0152 : BasePool := (.leaf ⟨((-4953, -7146, 4950), (7470,
    -585, 6630), (-4446, 6978, 5625)), 0, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0153 : BasePool := (.leaf ⟨((-9783, 594, -2010), (-90,
    -9705, -2430), (-2094, -2358, 9495)), 0, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0154 : BasePool := (.node gPool8p39_pool39_part_0152
    gPool8p39_pool39_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0155 : BasePool := (.node gPool8p39_pool39_part_0151
    gPool8p39_pool39_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0156 : BasePool := (.node gPool8p39_pool39_part_0148
    gPool8p39_pool39_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0157 : BasePool := (.node gPool8p39_pool39_part_0141
    gPool8p39_pool39_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0158 : BasePool := (.leaf ⟨((-7545, 5706, -3258), (-5310,
    -8217, -2094), (-3870, 150,
    9225)), 0, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0159 : BasePool := (.leaf ⟨((6085, -6020, 5180), (1708,
    -5381, -8260), (7756, 5908,
    -2245)), 2, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0160 : BasePool := (.node gPool8p39_pool39_part_0158
    gPool8p39_pool39_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0161 : BasePool := (.leaf ⟨((-7027, 164, 7120), (6236,
    4973,
    6040), (-3440, 8680,
    -3595)), 2, 1, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0162 : BasePool := (.leaf ⟨((6955, -5720, -4360), (6136,
    1555, 7748), (-3752, -8060,
    4589)), 2, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0163 : BasePool := (.node gPool8p39_pool39_part_0161
    gPool8p39_pool39_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0164 : BasePool := (.node gPool8p39_pool39_part_0160
    gPool8p39_pool39_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0165 : BasePool := (.leaf ⟨((5675, 8120, -1400), (-7336,
    4205, -5348),
    (-3752, 4060, 8339)), 2, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0166 : BasePool := (.leaf ⟨((4805, -1420, -8660), (8764,
    1285, 4652), (452,
    -9820, 1861)), 2, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0167 : BasePool := (.node gPool8p39_pool39_part_0165
    gPool8p39_pool39_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0168 : BasePool := (.leaf ⟨((781, 3392, -9380), (1280,
    -9365, -3280),
    (-9892, -944, -1165)), 3, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0169 : BasePool := (.leaf ⟨((-1709, -6712, 7220), (4840,
    -6955, -5320),
    (8588, 2584, 4435)), 4, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0170 : BasePool := (.node gPool8p39_pool39_part_0168
    gPool8p39_pool39_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0171 : BasePool := (.node gPool8p39_pool39_part_0167
    gPool8p39_pool39_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0172 : BasePool := (.node gPool8p39_pool39_part_0164
    gPool8p39_pool39_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0173 : BasePool := (.leaf ⟨((-493, 6460, 7624), (-9860,
    -1555, 680), (1624, -7480, 6443)), 4, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0174 : BasePool := (.leaf ⟨((-1235, 980, -9880), (-4052,
    -9139,
    -400), (-9064, 3952, 1525)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0175 : BasePool := (.node gPool8p39_pool39_part_0173
    gPool8p39_pool39_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0176 : BasePool := (.leaf ⟨((7483, -5644, 3500), (4156,
    -133,
    -9100), (5180, 8260, 2245)), 4, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0177 : BasePool := (.leaf ⟨((-1555, -8840, 4420), (-8840,
    -757,
    -4624), (4420, -4624, -7693)), 4, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0178 : BasePool := (.node gPool8p39_pool39_part_0176
    gPool8p39_pool39_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0179 : BasePool := (.node gPool8p39_pool39_part_0175
    gPool8p39_pool39_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0180 : BasePool := (.leaf ⟨((1305, 2610, 9570),
    (-174, 9657, -2610), (-9918, 174, 1305)), 0, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0181 : BasePool := (.leaf ⟨((1495, 230, -9890), (2990,
    -9545, 230), (-9430, -2990, -1495)), 3, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0182 : BasePool := (.node gPool8p39_pool39_part_0180
    gPool8p39_pool39_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0183 : BasePool := (.leaf ⟨((-6003, 5796, -5520),
    (-8004, -4347, 4140), (0, 6900, 7245)), 0, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0184 : BasePool := (.leaf ⟨((7685, -4292, 4756), (580,
    -6931, -7192), (6380, 5800, -5075)), 4, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0185 : BasePool := (.node gPool8p39_pool39_part_0183
    gPool8p39_pool39_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0186 : BasePool := (.node gPool8p39_pool39_part_0182
    gPool8p39_pool39_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0187 : BasePool := (.node gPool8p39_pool39_part_0179
    gPool8p39_pool39_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0188 : BasePool := (.node gPool8p39_pool39_part_0172
    gPool8p39_pool39_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0189 : BasePool := (.node gPool8p39_pool39_part_0157
    gPool8p39_pool39_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0190 : BasePool := (.leaf ⟨((725, -3016, -9512), (8120,
    -5365, 2320), (-5800, -7888, 2059)), 2, 6, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0191 : BasePool := (.leaf ⟨((2871, 2610, 9222), (-9570,
    1305, 2610), (-522, -9570, 2871)), 0, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0192 : BasePool := (.node gPool8p39_pool39_part_0190
    gPool8p39_pool39_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0193 : BasePool := (.leaf ⟨((69, 4140, -9108), (-9108,
    3795,
    1656), (4140, 8280, 3795)), 0, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0194 : BasePool := (.leaf ⟨((-5895,
    -4710, 6570), (-7830, 1305, -6090), (2010, -8730, -4455)), 0, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0195 : BasePool := (.node gPool8p39_pool39_part_0193
    gPool8p39_pool39_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0196 : BasePool := (.node gPool8p39_pool39_part_0192
    gPool8p39_pool39_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0197 : BasePool := (.leaf ⟨((4393, 6026, -6670), (-7130,
    -2185, -6670), (-5474, 7682, 3335)), 4, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0198 : BasePool := (.leaf ⟨((-1575, 450, -9870), (-5250,
    -8505, 450), (-8370, 5250, 1575)), 0, 0, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0199 : BasePool := (.node gPool8p39_pool39_part_0197
    gPool8p39_pool39_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0200 : BasePool := (.leaf ⟨((-2185, -6670, -7130),
    (-9430,
    3335, -230), (2530, 6670, -7015)), 2, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0201 : BasePool := (.leaf ⟨((4843, 4640, -7424), (-4640,
    8555, 2320), (7424, 2320, 6293)), 3, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0202 : BasePool := (.node gPool8p39_pool39_part_0200
    gPool8p39_pool39_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0203 : BasePool := (.node gPool8p39_pool39_part_0199
    gPool8p39_pool39_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0204 : BasePool := (.node gPool8p39_pool39_part_0196
    gPool8p39_pool39_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0205 : BasePool := (.leaf ⟨((-5655, -3870, 7290), (2610,
    7545, 6030), (-7830, 5310, -3255)), 0, 0,
    4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0206 : BasePool := (.leaf ⟨((-9545, 1610, -2530), (2806,
    1817, -9430), (-1058, -9706, -2185)), 4, 4, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0207 : BasePool := (.node gPool8p39_pool39_part_0205
    gPool8p39_pool39_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0208 : BasePool := (.leaf ⟨((4045, -6560, 6380), (8240,
    5645, 580), (-3980, 5020, 7685)), 2, 0, 21,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0209 : BasePool := (.leaf ⟨((2439, 4698, 8490), (-1602,
    -8439, 5130), (9570, -2610, -1305)), 0, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0210 : BasePool := (.node gPool8p39_pool39_part_0208
    gPool8p39_pool39_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0211 : BasePool := (.node gPool8p39_pool39_part_0207
    gPool8p39_pool39_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0212 : BasePool := (.leaf ⟨((-1421, -928, 9860), (2320,
    -9715, -580), (9628, 2204, 1595)), 4, 1,
    24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0213 : BasePool := (.leaf ⟨((6615, 3630, 6570), (-6030,
    7785, 1770), (-4470, -5130, 7335)), 0, 0, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0214 : BasePool := (.node gPool8p39_pool39_part_0212
    gPool8p39_pool39_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0215 : BasePool := (.leaf ⟨((-2295, 4770, 8490), (-5790,
    6345, -5130), (-7830, -6090, 1305)), 0, 0,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0216 : BasePool := (.leaf ⟨((7305, -6390, 2430), (6570,
    7545, 90), (-1890, 1530, 9705)), 0, 0, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0217 : BasePool := (.node gPool8p39_pool39_part_0215
    gPool8p39_pool39_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0218 : BasePool := (.node gPool8p39_pool39_part_0214
    gPool8p39_pool39_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0219 : BasePool := (.node gPool8p39_pool39_part_0211
    gPool8p39_pool39_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0220 : BasePool := (.node gPool8p39_pool39_part_0204
    gPool8p39_pool39_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0221 : BasePool := (.leaf ⟨((1285, -4220, -8980), (-9820,
    755, -1760),
    (1420, 9040, -4045)), 2, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0222 : BasePool := (.leaf ⟨((4165, -6820, 6020), (9020,
    3955, -1760), (-1180,
    6160, 7795)), 4, 0, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0223 : BasePool := (.node gPool8p39_pool39_part_0221
    gPool8p39_pool39_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0224 : BasePool := (.leaf ⟨((-855, -1770, -9810), (5982,
    7785, -1926),
    (7974, -6030, 393)), 0, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0225 : BasePool := (.leaf ⟨((6009, -990, 7938), (7830,
    -1305, -6090), (1638,
    9870, -9)), 0, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0226 : BasePool := (.node gPool8p39_pool39_part_0224
    gPool8p39_pool39_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0227 : BasePool := (.node gPool8p39_pool39_part_0223
    gPool8p39_pool39_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0228 : BasePool := (.leaf ⟨((5625, -6630, -4950), (-6978,
    -585,
    -7146), (4446, 7470, -4953)), 0, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0229 : BasePool := (.leaf ⟨((-4455, 8910, -930), (-8730,
    -4551,
    -1782), (-2010, 18, 9801)), 0, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0230 : BasePool := (.node gPool8p39_pool39_part_0228
    gPool8p39_pool39_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0231 : BasePool := (.leaf ⟨((3465, -1746, -9222), (-9270,
    903,
    -3654), (1470, 9810, -1305)), 0, 6, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0232 : BasePool := (.leaf ⟨((7085, -1420, -6920), (6796,
    4045, 6128),
    (1928, -9040, 3829)), 2, 2, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0233 : BasePool := (.node gPool8p39_pool39_part_0231
    gPool8p39_pool39_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0234 : BasePool := (.node gPool8p39_pool39_part_0230
    gPool8p39_pool39_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0235 : BasePool := (.node gPool8p39_pool39_part_0227
    gPool8p39_pool39_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0236 : BasePool := (.leaf ⟨((1555, 9880, 260),
    (-9880, 1547, 304), (260, -304, 9997)), 2, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0237 : BasePool := (.leaf ⟨((3245, 6520, 6860), (-7736,
    6005, -2048), (-5452, -4640, 6989)), 3, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0238 : BasePool := (.node gPool8p39_pool39_part_0236
    gPool8p39_pool39_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0239 : BasePool := (.leaf ⟨((725, -8120, -5800),
    (-7064, -4525, 5452), (-7048, 3700, -6061)), 3, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0240 : BasePool := (.leaf ⟨((-6989, 6860, -2048),
    (5452, 3245, -7736), (-4640, -6520, -6005)), 3, 3, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0241 : BasePool := (.node gPool8p39_pool39_part_0239
    gPool8p39_pool39_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0242 : BasePool := (.node gPool8p39_pool39_part_0238
    gPool8p39_pool39_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0243 : BasePool := (.leaf ⟨((1555,
    260, 9880), (-9412, 3091, 1400), (-3016, -9512, 725)), 3, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0244 : BasePool := (.leaf ⟨((3539, -1352,
    -9260), (-8120, -5365, -2320), (-4652, 8336, -2995)), 4, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0245 : BasePool := (.node gPool8p39_pool39_part_0243
    gPool8p39_pool39_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0246 : BasePool := (.leaf ⟨((-3781,
    8908, -2540), (-9020, -4165, -1180), (-2108, 1844, 9605)), 4, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0247 : BasePool := (.leaf ⟨((6805,
    6560, -3280), (-6560, 3443, -6724), (-3280, 6724, 6643)), 4, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0248 : BasePool := (.node gPool8p39_pool39_part_0246
    gPool8p39_pool39_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0249 : BasePool := (.node gPool8p39_pool39_part_0245
    gPool8p39_pool39_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0250 : BasePool := (.node gPool8p39_pool39_part_0242
    gPool8p39_pool39_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0251 : BasePool := (.node gPool8p39_pool39_part_0235
    gPool8p39_pool39_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0252 : BasePool := (.node gPool8p39_pool39_part_0220
    gPool8p39_pool39_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0253 : BasePool := (.node gPool8p39_pool39_part_0189
    gPool8p39_pool39_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0254 : BasePool := (.node gPool8p39_pool39_part_0126
    gPool8p39_pool39_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0255 : BasePool := (.leaf ⟨((-7015, 230, -7130), (-6670,
    3335, 6670), (2530,
    9430, -2185)), 2, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0256 : BasePool := (.leaf ⟨((-3289, 9430, -598), (5750,
    1495, -8050), (-7498, -2990,
    -5911)), 3, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0257 : BasePool := (.node gPool8p39_pool39_part_0255
    gPool8p39_pool39_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0258 : BasePool := (.leaf ⟨((3205, 7220, 6140), (8620,
    -4915, 1280), (3940, 4880,
    -7795)), 4, 0, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0259 : BasePool := (.leaf ⟨((-2605, 2540, -9320), (7340,
    -5755, -3620), (-6280, -7780,
    -365)), 2, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0260 : BasePool := (.node gPool8p39_pool39_part_0258
    gPool8p39_pool39_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0261 : BasePool := (.node gPool8p39_pool39_part_0257
    gPool8p39_pool39_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0262 : BasePool := (.leaf ⟨((3245, 6860, 6520), (-9460,
    2555, 2020), (-280,
    -6820, 7315)), 2, 0, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0263 : BasePool := (.leaf ⟨((-8525, -1900, -4880),
    (-3380,
    -5125, 7900), (-4000,
    8380, 3725)), 3, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0264 : BasePool := (.node gPool8p39_pool39_part_0262
    gPool8p39_pool39_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0265 : BasePool := (.leaf ⟨((6955, -4840, 5320), (-1960,
    5845, 7880),
    (-6920, -6520, 3115)), 3, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0266 : BasePool := (.leaf ⟨((7955, 3160, 5180), (760,
    7955,
    -6020), (-6020,
    5180, 6085)), 3, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0267 : BasePool := (.node gPool8p39_pool39_part_0265
    gPool8p39_pool39_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0268 : BasePool := (.node gPool8p39_pool39_part_0264
    gPool8p39_pool39_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0269 : BasePool := (.node gPool8p39_pool39_part_0261
    gPool8p39_pool39_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0270 : BasePool := (.leaf ⟨((5075, -620, 8600), (-2900,
    9275, 2380), (-8120, -3700, 4525)), 3, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0271 : BasePool := (.leaf ⟨((-2605, 8980, -3560), (620,
    3835,
    9220), (9640, 2180, -1555)), 4, 0, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0272 : BasePool := (.node gPool8p39_pool39_part_0270
    gPool8p39_pool39_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0273 : BasePool := (.leaf ⟨((-3595, 7960, -4880), (6040,
    -2005, -7720), (-7120, -5720, -4085)), 4, 0, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0274 : BasePool := (.leaf ⟨((-3609, 1770, 9162), (-9330,
    -855, -3510), (162, -9810, 1959)), 0, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0275 : BasePool := (.node gPool8p39_pool39_part_0273
    gPool8p39_pool39_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0276 : BasePool := (.node gPool8p39_pool39_part_0272
    gPool8p39_pool39_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0277 : BasePool := (.leaf ⟨((-5625, 8250, 630),
    (2334, 2313, -9450), (-7938, -5166, -3225)), 0, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0278 : BasePool := (.leaf ⟨((-1527, 9486, -2790),
    (2790, -2295, -9330), (-9486, -2202, -2295)), 0, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0279 : BasePool := (.node gPool8p39_pool39_part_0277
    gPool8p39_pool39_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0280 : BasePool := (.leaf ⟨((-5751, -7182,
    3930), (6282, -6951, -3510), (5250, 450, 8505)), 0, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0281 : BasePool := (.leaf ⟨((-3255, -8370, -4410),
    (-1890, 5145, -8370), (9270, -1890, -3255)), 0, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0282 : BasePool := (.node gPool8p39_pool39_part_0280
    gPool8p39_pool39_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0283 : BasePool := (.node gPool8p39_pool39_part_0279
    gPool8p39_pool39_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0284 : BasePool := (.node gPool8p39_pool39_part_0276
    gPool8p39_pool39_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0285 : BasePool := (.node gPool8p39_pool39_part_0269
    gPool8p39_pool39_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0286 : BasePool := (.leaf ⟨((-4915, -1280, -8620),
    (-4880,
    -7795, 3940), (-7220, 6140, 3205)), 3, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0287 : BasePool := (.leaf ⟨((5075, -8120, -2900), (-8600,
    -4525, -2380), (620, 3700, -9275)), 4, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0288 : BasePool := (.node gPool8p39_pool39_part_0286
    gPool8p39_pool39_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0289 : BasePool := (.leaf ⟨((6009, 2862, 7470), (6138,
    -7641, -2010), (5130, 5790, -6345)), 0, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0290 : BasePool := (.leaf ⟨((-4953, 7146, -4950), (-7470,
    -585, 6630), (4446, 6978, 5625)), 0, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0291 : BasePool := (.node gPool8p39_pool39_part_0289
    gPool8p39_pool39_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0292 : BasePool := (.node gPool8p39_pool39_part_0288
    gPool8p39_pool39_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0293 : BasePool := (.leaf ⟨((3177, 9486, -150), (8730,
    -2985, -3870), (-3714, 1098, -9225)), 0, 1,
    9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0294 : BasePool := (.leaf ⟨((1929, -378, 9810), (5922,
    -7929, -1470), (7830, 6090, -1305)), 0, 1, 9,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0295 : BasePool := (.node gPool8p39_pool39_part_0293
    gPool8p39_pool39_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0296 : BasePool := (.leaf ⟨((-297, -6846, 7290), (4470,
    -6615, -6030), (8946, 3078, 3255)), 0, 1,
    11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0297 : BasePool := (.leaf ⟨((5607, -8274, 450), (8250,
    5625,
    630), (-774, 18, 9975)), 0, 1, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0298 : BasePool := (.node gPool8p39_pool39_part_0296
    gPool8p39_pool39_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0299 : BasePool := (.node gPool8p39_pool39_part_0295
    gPool8p39_pool39_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0300 : BasePool := (.node gPool8p39_pool39_part_0292
    gPool8p39_pool39_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0301 : BasePool := (.leaf ⟨((1065, -6570, 7470), (1422,
    -7335, -6654), (9846, 1770, 153)),
    0, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0302 : BasePool := (.leaf ⟨((-567, 3630, -9306), (7194,
    6615, 2142), (6930, -6570, -2985)), 0, 2,
    15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0303 : BasePool := (.node gPool8p39_pool39_part_0301
    gPool8p39_pool39_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0304 : BasePool := (.leaf ⟨((6951, -3510, -6282), (-450,
    8505, -5250), (7182, 3930, 5751)), 0,
    2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0305 : BasePool := (.leaf ⟨((-4887, -8490, 2034), (-66,
    -2295, -9738), (8730, -4770, 1065)), 0, 2,
    21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0306 : BasePool := (.node gPool8p39_pool39_part_0304
    gPool8p39_pool39_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0307 : BasePool := (.node gPool8p39_pool39_part_0303
    gPool8p39_pool39_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0308 : BasePool := (.leaf ⟨((-5751, 5250, 6282), (3930,
    8505, -3510), (-7182, 450,
    -6951)), 0, 2, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0309 : BasePool := (.leaf ⟨((7977, 5130, 3186), (5886,
    -7785, -2202), (1350, 3630,
    -9225)), 0, 2, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0310 : BasePool := (.node gPool8p39_pool39_part_0308
    gPool8p39_pool39_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0311 : BasePool := (.leaf ⟨((8169, -3150, -4842), (-2790,
    -9495, 1470), (-5058,
    150, -8631)), 0, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0312 : BasePool := (.leaf ⟨((4599, -5982, 6570), (-8682,
    -4599, 1890), (1890, -6570,
    -7305)), 0, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0313 : BasePool := (.node gPool8p39_pool39_part_0311
    gPool8p39_pool39_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0314 : BasePool := (.node gPool8p39_pool39_part_0310
    gPool8p39_pool39_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0315 : BasePool := (.node gPool8p39_pool39_part_0307
    gPool8p39_pool39_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0316 : BasePool := (.node gPool8p39_pool39_part_0300
    gPool8p39_pool39_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0317 : BasePool := (.node gPool8p39_pool39_part_0285
    gPool8p39_pool39_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0318 : BasePool := (.leaf ⟨((3417, -3006, -8910),
    (-1350, 9225, -3630), (9306, 2442, 2745)), 0, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0319 : BasePool := (.leaf ⟨((2439, 8898, 3870), (7302,
    -4311, 5310), (6390, 1530, -7545)), 0, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0320 : BasePool := (.node gPool8p39_pool39_part_0318
    gPool8p39_pool39_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0321 : BasePool := (.leaf ⟨((-153, -9846, 1770),
    (-7470, -1065, -6570), (6654, -1422, -7335)), 0, 4, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0322 : BasePool := (.leaf ⟨((-3465, -6330, -6930),
    (4386, -7623, 4770), (-8298, -1386, 5415)), 0, 4, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0323 : BasePool := (.node gPool8p39_pool39_part_0321
    gPool8p39_pool39_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0324 : BasePool := (.node gPool8p39_pool39_part_0320
    gPool8p39_pool39_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0325 : BasePool := (.leaf ⟨((4455,
    -4374, -7818), (8910, 1257, 4374), (-930, -8910, 4455)), 0, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0326 : BasePool := (.leaf ⟨((43, -7976,
    -6040), (-9976, -493, 580), (-760, 6020, -7955)), 2, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0327 : BasePool := (.node gPool8p39_pool39_part_0325
    gPool8p39_pool39_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0328 : BasePool := (.leaf ⟨((1525, -8600,
    4880), (-5608, -4819, -6740), (8144, -1708, -5555)), 2, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0329 : BasePool := (.leaf ⟨((827, 6236, 7780),
    (-8236, -3973, 4060), (5620, -6740, 4805)), 2, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0330 : BasePool := (.node gPool8p39_pool39_part_0328
    gPool8p39_pool39_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0331 : BasePool := (.node gPool8p39_pool39_part_0327
    gPool8p39_pool39_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0332 : BasePool := (.node gPool8p39_pool39_part_0324
    gPool8p39_pool39_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0333 : BasePool := (.leaf ⟨((4435, -7220, -5320), (8588,
    1709, 4840), (-2584, -6712, 6955)), 2, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0334 : BasePool := (.leaf ⟨((2363, -9316, -2780), (9716,
    2363, 340), (340, -2780, 9605)), 2, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0335 : BasePool := (.node gPool8p39_pool39_part_0333
    gPool8p39_pool39_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0336 : BasePool := (.leaf ⟨((965, 9020, -4220), (9332,
    -2299, -2780), (-3476, -3668, -8635)), 2, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0337 : BasePool := (.leaf ⟨((4147, 8896, 1940), (6496,
    -1397, -7480), (-6380, 4360, -6355)), 2, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0338 : BasePool := (.node gPool8p39_pool39_part_0336
    gPool8p39_pool39_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0339 : BasePool := (.node gPool8p39_pool39_part_0335
    gPool8p39_pool39_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0340 : BasePool := (.leaf ⟨((-9941, -200, 1112), (1112,
    -3475, 9316), (200, 9380, 3475)), 2, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0341 : BasePool := (.leaf ⟨((-245, -8120, 5840), (4664,
    5075, 7252), (-8848, 2900, 3661)), 2, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0342 : BasePool := (.node gPool8p39_pool39_part_0340
    gPool8p39_pool39_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0343 : BasePool := (.leaf ⟨((629, -3160, 9472), (-5272,
    7955, 3004), (-8480, -5180, -1165)), 2, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0344 : BasePool := (.leaf ⟨((-2299, 2780, -9332), (3668,
    -8635, -3476), (-9020, -4220, 965)), 2, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0345 : BasePool := (.node gPool8p39_pool39_part_0343
    gPool8p39_pool39_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0346 : BasePool := (.node gPool8p39_pool39_part_0342
    gPool8p39_pool39_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0347 : BasePool := (.node gPool8p39_pool39_part_0339
    gPool8p39_pool39_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0348 : BasePool := (.node gPool8p39_pool39_part_0332
    gPool8p39_pool39_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0349 : BasePool := (.leaf ⟨((307, -3776, 9260), (-7424,
    -6293, -2320), (6700, -6800,
    -2995)), 2, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0350 : BasePool := (.leaf ⟨((4595, -8260, 3280), (-5188,
    -5491, -6560), (7216, 1312,
    -6805)), 2, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0351 : BasePool := (.node gPool8p39_pool39_part_0349
    gPool8p39_pool39_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0352 : BasePool := (.leaf ⟨((2675, 6500, 7120), (-3172,
    7571, -5720), (-9104,
    -728, 4085)), 2, 4, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0353 : BasePool := (.leaf ⟨((7435, -6416, -1912), (1520,
    -1165, 9820), (-6520,
    -7588, 109)), 2, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0354 : BasePool := (.node gPool8p39_pool39_part_0352
    gPool8p39_pool39_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0355 : BasePool := (.node gPool8p39_pool39_part_0351
    gPool8p39_pool39_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0356 : BasePool := (.leaf ⟨((3245, -9100, -2600), (3380,
    -1453,
    9304), (-8840, -3896, 2603)), 2, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0357 : BasePool := (.leaf ⟨((9965, -196, -872), (580,
    8845,
    4640),
    (680, -4672, 8821)), 2, 6, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0358 : BasePool := (.node gPool8p39_pool39_part_0356
    gPool8p39_pool39_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0359 : BasePool := (.leaf ⟨((-595, 8680, 4940), (7096,
    -3115, 6328),
    (7028, 3880, -5971)), 3, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0360 : BasePool := (.leaf ⟨((-10003, 40, -196), (40,
    -9205,
    -3920), (-196,
    -3920, 9203)), 3, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0361 : BasePool := (.node gPool8p39_pool39_part_0359
    gPool8p39_pool39_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0362 : BasePool := (.node gPool8p39_pool39_part_0358
    gPool8p39_pool39_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0363 : BasePool := (.node gPool8p39_pool39_part_0355
    gPool8p39_pool39_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0364 : BasePool := (.leaf ⟨((-7493, 4700, -4676), (1420,
    -5755, -8060), (-6476, -6700, 3643)), 3, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0365 : BasePool := (.leaf ⟨((-9901, -680, 1268), (1432,
    -5515, 8224), (140, 8320, 5555)), 3, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0366 : BasePool := (.node gPool8p39_pool39_part_0364
    gPool8p39_pool39_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0367 : BasePool := (.leaf ⟨((2059, 4880, 8488), (-7888,
    5965, -1516), (-5800, -6380, 5075)), 3, 3, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0368 : BasePool := (.leaf ⟨((7315, -2020, 6520), (-3868,
    -9101, 1520), (5624, -3632, -7435)), 3, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0369 : BasePool := (.node gPool8p39_pool39_part_0367
    gPool8p39_pool39_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0370 : BasePool := (.node gPool8p39_pool39_part_0366
    gPool8p39_pool39_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0371 : BasePool := (.leaf ⟨((2125, 8000,
    5620), (1088, -5909, 8000), (9716, -1088, -2125)), 3, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0372 : BasePool := (.leaf ⟨((-7379, 5972,
    3160), (1940, 6355, -7480), (-6472, -4904, -5845)), 3, 4, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0373 : BasePool := (.node gPool8p39_pool39_part_0371
    gPool8p39_pool39_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0374 : BasePool := (.leaf ⟨((-6005,
    2432, 7624), (4960, -6349, 5932), (6280, 7340, 2605)), 3, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0375 : BasePool := (.leaf ⟨((1709, -8588,
    4840), (7220, 4435, 5320), (-6712, 2584, 6955)), 4, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0376 : BasePool := (.node gPool8p39_pool39_part_0374
    gPool8p39_pool39_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0377 : BasePool := (.node gPool8p39_pool39_part_0373
    gPool8p39_pool39_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0378 : BasePool := (.node gPool8p39_pool39_part_0370
    gPool8p39_pool39_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0379 : BasePool := (.node gPool8p39_pool39_part_0363
    gPool8p39_pool39_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0380 : BasePool := (.node gPool8p39_pool39_part_0348
    gPool8p39_pool39_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0381 : BasePool := (.node gPool8p39_pool39_part_0317
    gPool8p39_pool39_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0382 : BasePool := (.leaf ⟨((-493, 9976, 580), (7976, 43,
    6040), (6020, 760, -7955)), 4, 1,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0383 : BasePool := (.leaf ⟨((1165, -3280, 9380), (944,
    -9365, -3392), (9892, 1280, -781)), 4, 3, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0384 : BasePool := (.node gPool8p39_pool39_part_0382
    gPool8p39_pool39_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0385 : BasePool := (.leaf ⟨((2605, 620, -9640), (-8236,
    -5075, -2552), (-5048, 8600, -811)), 4, 3,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0386 : BasePool := (.leaf ⟨((1595, -6380, 7540), (9724,
    -325, -2332), (1732, 7700, 6149)), 4, 3, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0387 : BasePool := (.node gPool8p39_pool39_part_0385
    gPool8p39_pool39_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0388 : BasePool := (.node gPool8p39_pool39_part_0384
    gPool8p39_pool39_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0389 : BasePool := (.leaf ⟨((-9613, -2660, 784), (-2660,
    8045, -5320), (784, -5320, -8437)),
    4, 3, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0390 : BasePool := (.leaf ⟨((-2387, 2216, -9460), (-8984,
    -4213, 1280), (-3700, 8800, 2995)), 4,
    4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0391 : BasePool := (.node gPool8p39_pool39_part_0389
    gPool8p39_pool39_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0392 : BasePool := (.leaf ⟨((2989, 9548, -40), (8780,
    -2765,
    -3920), (-3752, 1136, -9205)), 4,
    4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0393 : BasePool := (.leaf ⟨((9589, -2752, -760), (1760,
    7795, -6020), (2248, 5636, 7955)), 4, 4, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0394 : BasePool := (.node gPool8p39_pool39_part_0392
    gPool8p39_pool39_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0395 : BasePool := (.node gPool8p39_pool39_part_0391
    gPool8p39_pool39_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0396 : BasePool := (.node gPool8p39_pool39_part_0388
    gPool8p39_pool39_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0397 : BasePool := (.leaf ⟨((-4619, 2192, 8600), (-5200,
    -8525, -620), (7192, -4756,
    5075)), 4, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0398 : BasePool := (.leaf ⟨((5611, -6448, -5200), (-7280,
    -6835, 620), (-3952, 3436,
    -8525)), 4, 4, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0399 : BasePool := (.node gPool8p39_pool39_part_0397
    gPool8p39_pool39_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0400 : BasePool := (.leaf ⟨((4235, 8584, -2912), (7880,
    -5075, -3500), (-4480,
    -812, -8909)), 4, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0401 : BasePool := (.leaf ⟨((3245, -5900, -7400), (8180,
    5683, -944), (4760, -5744,
    6667)), 4, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0402 : BasePool := (.node gPool8p39_pool39_part_0400
    gPool8p39_pool39_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0403 : BasePool := (.node gPool8p39_pool39_part_0399
    gPool8p39_pool39_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0404 : BasePool := (.leaf ⟨((-4525, -7832, 4276), (8600,
    -2549, 4432),
    (-2380, 5680, 7885)), 4, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0405 : BasePool := (.leaf ⟨((-5755, 7300, 3700), (-8180,
    -4987, -2884),
    (-260, -4684, 8837)), 4, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0406 : BasePool := (.node gPool8p39_pool39_part_0404
    gPool8p39_pool39_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0407 : BasePool := (.leaf ⟨((-8555, -2320, 4640), (5104,
    -5365,
    6728), (928, 8120, 5771)), 4, 3, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0408 : BasePool := (.leaf ⟨((1495, -9430, -2990), (6118,
    -1495, 7774),
    (-7774, -2990, 5543)), 3, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0409 : BasePool := (.node gPool8p39_pool39_part_0407
    gPool8p39_pool39_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0410 : BasePool := (.node gPool8p39_pool39_part_0406
    gPool8p39_pool39_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0411 : BasePool := (.node gPool8p39_pool39_part_0403
    gPool8p39_pool39_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0412 : BasePool := (.node gPool8p39_pool39_part_0396
    gPool8p39_pool39_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0413 : BasePool := (.leaf ⟨((9545, 1978,
    -2254), (-230, -7015, -7130), (-2990, 6854, -6647)), 3, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0414 : BasePool := (.leaf ⟨((6005, -6280,
    4960), (-6520, -7435, -1520), (4640, -2320, -8555)), 2, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0415 : BasePool := (.node gPool8p39_pool39_part_0413
    gPool8p39_pool39_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0416 : BasePool := (.leaf ⟨((8645,
    4940, -980), (1460, -595, 9880), (4820, -8680, -1235)), 2, 0, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0417 : BasePool := (.leaf ⟨((5485, 3080,
    7780), (-8120, 4205, 4060), (-2020, -8540, 4805)), 3, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0418 : BasePool := (.node gPool8p39_pool39_part_0416
    gPool8p39_pool39_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0419 : BasePool := (.node gPool8p39_pool39_part_0415
    gPool8p39_pool39_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0420 : BasePool := (.leaf ⟨((-1285, 1420, -9820), (-8980,
    4045, 1760), (4220, 9040, 755)), 3, 0, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0421 : BasePool := (.leaf ⟨((9595, -2380, -1540), (-980,
    -7885, 6080), (-2660, -5680, -7795)), 4, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0422 : BasePool := (.node gPool8p39_pool39_part_0420
    gPool8p39_pool39_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0423 : BasePool := (.leaf ⟨((1595, -9860, 580), (9860,
    1555,
    -680), (580, 680, 9965)), 4, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0424 : BasePool := (.leaf ⟨((-5655, 3510, 7470), (6786,
    -3177, 6630), (4698, 8814, -585)), 0, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0425 : BasePool := (.node gPool8p39_pool39_part_0423
    gPool8p39_pool39_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0426 : BasePool := (.node gPool8p39_pool39_part_0422
    gPool8p39_pool39_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0427 : BasePool := (.node gPool8p39_pool39_part_0419
    gPool8p39_pool39_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0428 : BasePool := (.leaf ⟨((-153, 1770, 9846), (6654,
    -7335, 1422), (7470, 6570, -1065)), 0, 2,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0429 : BasePool := (.leaf ⟨((7305, 2430, 6390), (-4122,
    -5895, 6954), (5454, -7710, -3303)), 0, 2, 20,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0430 : BasePool := (.node gPool8p39_pool39_part_0428
    gPool8p39_pool39_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0431 : BasePool := (.leaf ⟨((3303, -7710, -5454), (-6954,
    -5895, 4122), (-6390, 2430, -7305)), 0, 3,
    22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0432 : BasePool := (.leaf ⟨((-9801, 18, 2010), (-1782,
    4551,
    -8730), (-930, -8910, -4455)), 0, 4, 21,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0433 : BasePool := (.node gPool8p39_pool39_part_0431
    gPool8p39_pool39_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0434 : BasePool := (.node gPool8p39_pool39_part_0430
    gPool8p39_pool39_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0435 : BasePool := (.leaf ⟨((2745, -6534, 7062), (-990,
    7113, 6966), (-9570, -2610, 1305)),
    0, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0436 : BasePool := (.leaf ⟨((9365, -3280, -1280), (-2992,
    -9331, 2020), (-1856, -1508, -9715)), 2,
    1, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0437 : BasePool := (.node gPool8p39_pool39_part_0435
    gPool8p39_pool39_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0438 : BasePool := (.leaf ⟨((-13, 6640, 7484), (10000,
    245,
    -200), (-316, 7480, -6637)), 3,
    3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0439 : BasePool := (.leaf ⟨((-365, -7780, 6280), (-9628,
    -1421, -2320), (2696, -6128, -7435)), 3, 4,
    22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0440 : BasePool := (.node gPool8p39_pool39_part_0438
    gPool8p39_pool39_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0441 : BasePool := (.node gPool8p39_pool39_part_0437
    gPool8p39_pool39_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0442 : BasePool := (.node gPool8p39_pool39_part_0434
    gPool8p39_pool39_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0443 : BasePool := (.node gPool8p39_pool39_part_0427
    gPool8p39_pool39_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0444 : BasePool := (.node gPool8p39_pool39_part_0412
    gPool8p39_pool39_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0445 : BasePool := (.leaf ⟨((4165, -6820, 6020), (4468,
    7301,
    5180), (-7924, 532, 6085)), 4, 4, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0446 : BasePool := (.leaf ⟨((7685, -6380, -580), (5452,
    6989, -4640),
    (3364, 3248, 8845)), 3, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0447 : BasePool := (.node gPool8p39_pool39_part_0445
    gPool8p39_pool39_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0448 : BasePool := (.leaf ⟨((-4165, -8180, -3980),
    (-2380,
    -3245,
    9160), (-8780, 4760, -595)), 4, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0449 : BasePool := (.leaf ⟨((-5965, -7220, -3520), (6380,
    -1595,
    -7540), (4880, -6740, 5555)), 3, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0450 : BasePool := (.node gPool8p39_pool39_part_0448
    gPool8p39_pool39_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0451 : BasePool := (.node gPool8p39_pool39_part_0447
    gPool8p39_pool39_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0452 : BasePool := (.leaf ⟨((1555, -7480, 6460),
    (-7480, -5165, -4180), (6460, -4180, -6395)), 3, 0, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0453 : BasePool := (.leaf ⟨((-1915, -20, 9820),
    (-3380, 9395, -640), (-9220, -3440, -1805)), 4, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0454 : BasePool := (.node gPool8p39_pool39_part_0452
    gPool8p39_pool39_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0455 : BasePool := (.leaf ⟨((1065, 4770,
    8730), (774, -8793, 4710), (9918, 174, -1305)), 0, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0456 : BasePool := (.leaf ⟨((9783, -906, -1890),
    (-1470, 3465, -9270), (1494, 9342, 3255)), 0, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0457 : BasePool := (.node gPool8p39_pool39_part_0455
    gPool8p39_pool39_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0458 : BasePool := (.node gPool8p39_pool39_part_0454
    gPool8p39_pool39_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0459 : BasePool := (.node gPool8p39_pool39_part_0451
    gPool8p39_pool39_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0460 : BasePool := (.leaf ⟨((4455, 8190, 3630), (7686,
    -5577, 3150), (4602, 1386, -8775)), 0, 1, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0461 : BasePool := (.leaf ⟨((-2125, -5620, -8000), (1676,
    -8275, 5368), (-9632, -200, 2699)), 2, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0462 : BasePool := (.node gPool8p39_pool39_part_0460
    gPool8p39_pool39_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0463 : BasePool := (.leaf ⟨((-1165, -9820, -1520), (8284,
    -1805, 5312), (-5488, -640, 8341)), 2, 2, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0464 : BasePool := (.leaf ⟨((1285, 4220, 8980), (-4756,
    -7685, 4292), (8708, -4820, 1019)), 3, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0465 : BasePool := (.node gPool8p39_pool39_part_0463
    gPool8p39_pool39_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0466 : BasePool := (.node gPool8p39_pool39_part_0462
    gPool8p39_pool39_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0467 : BasePool := (.leaf ⟨((-5435, -580, 8380), (8236,
    1595, 5452), (-1652, 9860, -389)), 3, 3,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0468 : BasePool := (.leaf ⟨((4805, 4060, -7780), (3508,
    -9019, -2540), (-8044, -1508, -5755)), 3, 4, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0469 : BasePool := (.node gPool8p39_pool39_part_0467
    gPool8p39_pool39_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0470 : BasePool := (.leaf ⟨((-1915, -3380, 9220), (20,
    -9395, -3440), (9820, -640, 1805)), 4, 0, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0471 : BasePool := (.leaf ⟨((5607, 8250, -774), (-8274,
    5625, 18), (450, 630, 9975)), 0, 2, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0472 : BasePool := (.node gPool8p39_pool39_part_0470
    gPool8p39_pool39_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0473 : BasePool := (.node gPool8p39_pool39_part_0469
    gPool8p39_pool39_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0474 : BasePool := (.node gPool8p39_pool39_part_0466
    gPool8p39_pool39_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0475 : BasePool := (.node gPool8p39_pool39_part_0459
    gPool8p39_pool39_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0476 : BasePool := (.leaf ⟨((-1165, -8480, 5180), (-3280,
    -4595, -8260), (9380,
    -2660, -2245)), 3, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0477 : BasePool := (.leaf ⟨((3245, -1100, -9400), (-5900,
    -8005, -1100), (-7400,
    5900, -3245)), 3, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0478 : BasePool := (.node gPool8p39_pool39_part_0476
    gPool8p39_pool39_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0479 : BasePool := (.leaf ⟨((245, 7480, -6640), (-7880,
    4235, 4480), (6160,
    5120, 5995)), 3, 0, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0480 : BasePool := (.leaf ⟨((2169, -9558, -2010), (9342,
    2631, -2430), (2850, -1350,
    9495)), 0, 1, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0481 : BasePool := (.node gPool8p39_pool39_part_0479
    gPool8p39_pool39_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0482 : BasePool := (.node gPool8p39_pool39_part_0478
    gPool8p39_pool39_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0483 : BasePool := (.leaf ⟨((-3465, 4386, -8298), (-6330,
    -7623, -1386),
    (-6930, 4770, 5415)), 0, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0484 : BasePool := (.leaf ⟨((-1235, 980, 9880), (-4052,
    -9139, 400), (9064,
    -3952, 1525)), 3, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0485 : BasePool := (.node gPool8p39_pool39_part_0483
    gPool8p39_pool39_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0486 : BasePool := (.leaf ⟨((-5515, 8320, -680), (928,
    1421,
    9860), (8296,
    5372, -1555)), 4, 4, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0487 : BasePool := (.leaf ⟨((2185, 9430, -2530), (1702,
    2185, 9614), (9614, -2530,
    -1127)), 2, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0488 : BasePool := (.node gPool8p39_pool39_part_0486
    gPool8p39_pool39_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0489 : BasePool := (.node gPool8p39_pool39_part_0485
    gPool8p39_pool39_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0490 : BasePool := (.node gPool8p39_pool39_part_0482
    gPool8p39_pool39_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0491 : BasePool := (.leaf ⟨((-1495, 7774, -6118), (-2990,
    5543,
    7774), (9430, 2990, 1495)), 3, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0492 : BasePool := (.leaf ⟨((-1495, 9430, 2990), (-5750,
    -3289, 7498),
    (8050, -598, 5911)), 3, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0493 : BasePool := (.node gPool8p39_pool39_part_0491
    gPool8p39_pool39_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0494 : BasePool := (.leaf ⟨((-1035, -5520, -8280), (9936,
    -1035,
    -552), (-552, -8280, 5589)), 0, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0495 : BasePool := (.leaf ⟨((-5625, -8250, 630), (-4950,
    2745, -8250),
    (6630, -4950, -5625)), 0, 0, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0496 : BasePool := (.node gPool8p39_pool39_part_0494
    gPool8p39_pool39_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0497 : BasePool := (.node gPool8p39_pool39_part_0493
    gPool8p39_pool39_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0498 : BasePool := (.leaf ⟨((8775, 3150, -3630), (-2850,
    9495, 1350), (3870, -150, 9225)), 0, 0, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0499 : BasePool := (.leaf ⟨((4455, 6090, 6570), (8730,
    -1305,
    -4710), (-2010, 7830, -5895)), 0, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0500 : BasePool := (.node gPool8p39_pool39_part_0498
    gPool8p39_pool39_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0501 : BasePool := (.leaf ⟨((-7065, -6930, 1470), (-1470,
    3465, 9270), (-6930, 6330, -3465)), 0, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0502 : BasePool := (.leaf ⟨((1305, 990, -9870), (-9570,
    2745,
    -990), (2610, 9570, 1305)), 0, 0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0503 : BasePool := (.node gPool8p39_pool39_part_0501
    gPool8p39_pool39_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0504 : BasePool := (.node gPool8p39_pool39_part_0500
    gPool8p39_pool39_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0505 : BasePool := (.node gPool8p39_pool39_part_0497
    gPool8p39_pool39_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0506 : BasePool := (.node gPool8p39_pool39_part_0490
    gPool8p39_pool39_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0507 : BasePool := (.node gPool8p39_pool39_part_0475
    gPool8p39_pool39_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0508 : BasePool := (.node gPool8p39_pool39_part_0444
    gPool8p39_pool39_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0509 : BasePool := (.node gPool8p39_pool39_part_0381
    gPool8p39_pool39_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39_part_0510 : BasePool := (.node gPool8p39_pool39_part_0254
    gPool8p39_pool39_part_0509)

/-- Generated certificate root. -/
noncomputable def pool39 : BasePool := gPool8p39_pool39_part_0510

theorem pool39_ok : poolValid 23 29 dirs23 dirs29 pool39 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
