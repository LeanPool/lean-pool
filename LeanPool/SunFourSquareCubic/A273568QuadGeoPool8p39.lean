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
noncomputable abbrev gPool8p39_pool39Part0000 : BasePool := (.leaf ⟨((1675, 1120, 9800), (-3136,
    9485, -548), (-9352, -2980, 1939)), 2, 2, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0001 : BasePool := (.leaf ⟨((-9395, 2320, 2540), (944,
    -5365,
    8392), (3308, 8120, 4819)), 2, 2, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0002 : BasePool := (.node gPool8p39_pool39Part0000
    gPool8p39_pool39Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0003 : BasePool := (.leaf ⟨((7571, -6280, 1828), (-5128,
    -7435,
    -4304), (4060, 2320, -8845)), 2, 2, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0004 : BasePool := (.leaf ⟨((-325, 7700, -6380), (9988,
    -59,
    -580),
    (-484, -6388, -7685)), 2, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0005 : BasePool := (.node gPool8p39_pool39Part0003
    gPool8p39_pool39Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0006 : BasePool := (.node gPool8p39_pool39Part0002
    gPool8p39_pool39Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0007 : BasePool := (.leaf ⟨((-1397, 6496, -7480), (8896,
    4147, 1940), (4360, -6380, -6355)), 2, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0008 : BasePool := (.leaf ⟨((-5933, 8044, 440), (7444,
    5683,
    -3520), (-3080, -1760, -9355)), 2, 4, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0009 : BasePool := (.node gPool8p39_pool39Part0007
    gPool8p39_pool39Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0010 : BasePool := (.leaf ⟨((365, 1880, 9820), (-2152,
    9611, -1760), (-9764, -2048, 755)), 2, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0011 : BasePool := (.leaf ⟨((2933, -9544, 640), (-1544,
    -1133,
    -9820), (9440, 2780, -1805)), 2, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0012 : BasePool := (.node gPool8p39_pool39Part0010
    gPool8p39_pool39Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0013 : BasePool := (.node gPool8p39_pool39Part0009
    gPool8p39_pool39Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0014 : BasePool := (.node gPool8p39_pool39Part0006
    gPool8p39_pool39Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0015 : BasePool := (.leaf ⟨((3373, -1364,
    9320), (5036, 8627, -560), (-7960, 4880, 3595)), 2, 4, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0016 : BasePool := (.leaf ⟨((8315, 3380, 4420),
    (-1508, 9019, -4060), (-5356, 2708, 8005)), 2, 4, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0017 : BasePool := (.node gPool8p39_pool39Part0015
    gPool8p39_pool39Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0018 : BasePool := (.leaf ⟨((-3835, 7004,
    6028), (8980, 1285, 4220), (2180, 7028, -6779)), 2, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0019 : BasePool := (.leaf ⟨((-1675, -4984, 8512),
    (-8120, -4205, -4060), (5600, -7588, -3341)), 2, 6, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0020 : BasePool := (.node gPool8p39_pool39Part0018
    gPool8p39_pool39Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0021 : BasePool := (.node gPool8p39_pool39Part0017
    gPool8p39_pool39Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0022 : BasePool := (.leaf ⟨((4805,
    452, 8764), (8660, -1861, -4652), (1420, 9820, -1285)), 2, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0023 : BasePool := (.leaf ⟨((-9485, -548,
    -3136), (2980, 1939, -9352), (1120, -9800, -1675)), 2, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0024 : BasePool := (.node gPool8p39_pool39Part0022
    gPool8p39_pool39Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0025 : BasePool := (.leaf ⟨((-245,
    -9800, 2000), (-7880, -1043, -6076), (6160, -1724, -7693)), 2, 6, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0026 : BasePool := (.leaf ⟨((8525,
    -5120, 1100), (-3616, -4235, 8312), (-3788, -7480, -5459)), 3, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0027 : BasePool := (.node gPool8p39_pool39Part0025
    gPool8p39_pool39Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0028 : BasePool := (.node gPool8p39_pool39Part0024
    gPool8p39_pool39Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0029 : BasePool := (.node gPool8p39_pool39Part0021
    gPool8p39_pool39Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0030 : BasePool := (.node gPool8p39_pool39Part0014
    gPool8p39_pool39Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0031 : BasePool := (.leaf ⟨((-197, -6940, 7204), (-7340,
    -4795, -4820), (6796, -5380, -4997)), 3,
    2, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0032 : BasePool := (.leaf ⟨((-5965, -4880, 6380), (-3664,
    8725, 3248), (-7148, -400, -6989)), 3, 2,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0033 : BasePool := (.node gPool8p39_pool39Part0031
    gPool8p39_pool39Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0034 : BasePool := (.leaf ⟨((3973, 5900, 7036), (4060,
    -8005, 4420), (8236, 1100, -5573)), 3, 3,
    22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0035 : BasePool := (.leaf ⟨((-7027, -164, -7120), (-6236,
    4973, 6040), (3440, 8680, -3595)), 3, 4, 20,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0036 : BasePool := (.node gPool8p39_pool39Part0034
    gPool8p39_pool39Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0037 : BasePool := (.node gPool8p39_pool39Part0033
    gPool8p39_pool39Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0038 : BasePool := (.leaf ⟨((-307, 4276, -9040), (76,
    -9043,
    -4280), (-10000, -200, 245)), 3,
    4, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0039 : BasePool := (.leaf ⟨((-9485, 2180, 2320), (892,
    8819,
    -4640), (-3056, -4192, -8555)), 3, 4,
    22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0040 : BasePool := (.node gPool8p39_pool39Part0038
    gPool8p39_pool39Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0041 : BasePool := (.leaf ⟨((9349, 668, -3500), (-1420,
    -8315, -5380), (-3268, 5524, -7675)), 3,
    4, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0042 : BasePool := (.leaf ⟨((-325, 9724, -2332), (-6380,
    1595, 7540), (7700, 1732, 6149)), 3, 6, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0043 : BasePool := (.node gPool8p39_pool39Part0041
    gPool8p39_pool39Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0044 : BasePool := (.node gPool8p39_pool39Part0040
    gPool8p39_pool39Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0045 : BasePool := (.node gPool8p39_pool39Part0037
    gPool8p39_pool39Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0046 : BasePool := (.leaf ⟨((1555, -9880, -260), (9880,
    1547, 304), (-260, -304,
    9997)), 3, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0047 : BasePool := (.leaf ⟨((6955, -4840, 5320), (4360,
    8723, 2236), (-5720, 764, 8173)),
    3, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0048 : BasePool := (.node gPool8p39_pool39Part0046
    gPool8p39_pool39Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0049 : BasePool := (.leaf ⟨((-1067, 9944, -280), (-3256,
    -83, 9460), (9400, 1100, 3245)),
    4, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0050 : BasePool := (.leaf ⟨((-9005, -1240, -4180), (2632,
    6101, -7480), (3476, -7832, -5165)), 4,
    1, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0051 : BasePool := (.node gPool8p39_pool39Part0049
    gPool8p39_pool39Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0052 : BasePool := (.node gPool8p39_pool39Part0048
    gPool8p39_pool39Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0053 : BasePool := (.leaf ⟨((-6469, 7108, -2780), (7340,
    4795, -4820), (-2092, -5156,
    -8315)), 4, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0054 : BasePool := (.leaf ⟨((8939, 352, 4480), (1120,
    9485,
    -2980), (-4352, 3164, 8435)),
    4, 1, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0055 : BasePool := (.node gPool8p39_pool39Part0053
    gPool8p39_pool39Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0056 : BasePool := (.leaf ⟨((-8627, 2864, -4180), (3664,
    9227, -1240), (3500, -2600,
    -9005)), 4, 1, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0057 : BasePool := (.leaf ⟨((9197, -3704, -1340), (3896,
    8053, 4480), (-580, -4640,
    8845)), 4, 1, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0058 : BasePool := (.node gPool8p39_pool39Part0056
    gPool8p39_pool39Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0059 : BasePool := (.node gPool8p39_pool39Part0055
    gPool8p39_pool39Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0060 : BasePool := (.node gPool8p39_pool39Part0052
    gPool8p39_pool39Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0061 : BasePool := (.node gPool8p39_pool39Part0045
    gPool8p39_pool39Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0062 : BasePool := (.node gPool8p39_pool39Part0030
    gPool8p39_pool39Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0063 : BasePool := (.leaf ⟨((-3595, -4880, 7960),
    (9104, -3725, 1828), (2072, 7900, 5779)), 4, 3, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0064 : BasePool := (.leaf ⟨((8837, -260, 4684), (3700,
    -5755, -7300), (2884, 8180, -4987)), 4, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0065 : BasePool := (.node gPool8p39_pool39Part0063
    gPool8p39_pool39Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0066 : BasePool := (.leaf ⟨((5125, -5620, 6500),
    (-8324, -5125, 2132), (2132, -6500, -7301)), 4, 3, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0067 : BasePool := (.leaf ⟨((1331, 4180, 8992),
    (-8492, 5165, -1144), (-5120, -7480, 4235)), 4, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0068 : BasePool := (.node gPool8p39_pool39Part0066
    gPool8p39_pool39Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0069 : BasePool := (.node gPool8p39_pool39Part0065
    gPool8p39_pool39Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0070 : BasePool := (.leaf ⟨((9715,
    -580, -2320), (2236, 5645, 7952), (848, -8240, 5611)), 4, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0071 : BasePool := (.leaf ⟨((7213, 4820,
    -4984), (-6700, 2995, -6800), (-1784, 8240, 5387)), 4, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0072 : BasePool := (.node gPool8p39_pool39Part0070
    gPool8p39_pool39Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0073 : BasePool := (.leaf ⟨((9275,
    -620, 3700), (3644, 3835, -8492), (-892, 9220, 3781)), 4, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0074 : BasePool := (.leaf ⟨((-395, 9920,
    -1240), (-6944, -1165, -7108), (-7192, 580, 6931)), 4, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0075 : BasePool := (.node gPool8p39_pool39Part0073
    gPool8p39_pool39Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0076 : BasePool := (.node gPool8p39_pool39Part0072
    gPool8p39_pool39Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0077 : BasePool := (.node gPool8p39_pool39Part0069
    gPool8p39_pool39Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0078 : BasePool := (.leaf ⟨((6989, 2380, -6752), (-5452,
    7885, -2864), (4640, 5680, 6805)), 4, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0079 : BasePool := (.leaf ⟨((1555, 680, 9860), (-8296,
    5515,
    928), (-5372, -8320, 1421)), 4, 3, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0080 : BasePool := (.node gPool8p39_pool39Part0078
    gPool8p39_pool39Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0081 : BasePool := (.leaf ⟨((6005, 4960, 6280), (-2432,
    -6349, 7340), (7624, -5932, -2605)), 4, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0082 : BasePool := (.leaf ⟨((1915, 3380, -9220), (7868,
    -6149, -620), (-5876, -7132, -3835)), 4, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0083 : BasePool := (.node gPool8p39_pool39Part0081
    gPool8p39_pool39Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0084 : BasePool := (.node gPool8p39_pool39Part0080
    gPool8p39_pool39Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0085 : BasePool := (.leaf ⟨((6733, 3056, 6740), (-944,
    -8683, 4880), (7340, -3920, -5555)), 4, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0086 : BasePool := (.leaf ⟨((-5165, -4180, -7480), (8492,
    -1331, -5120), (1144, -8992, 4235)), 4, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0087 : BasePool := (.node gPool8p39_pool39Part0085
    gPool8p39_pool39Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0088 : BasePool := (.leaf ⟨((1291, 8912, -4360), (-9040,
    -755, -4220), (-4088, 4484, 7955)), 4, 4, 16,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0089 : BasePool := (.leaf ⟨((595, -9160, 3980), (4168,
    3851,
    8240), (-9076, 1168, 4045)), 4, 4, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0090 : BasePool := (.node gPool8p39_pool39Part0088
    gPool8p39_pool39Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0091 : BasePool := (.node gPool8p39_pool39Part0087
    gPool8p39_pool39Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0092 : BasePool := (.node gPool8p39_pool39Part0084
    gPool8p39_pool39Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0093 : BasePool := (.node gPool8p39_pool39Part0077
    gPool8p39_pool39Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0094 : BasePool := (.leaf ⟨((-2995, -9440, 1420), (1088,
    1141, 9880), (-9484, 3112,
    685)), 4, 4, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0095 : BasePool := (.leaf ⟨((-3595, 7960, -4880), (-2072,
    -5779, -7900), (-9104, -1828,
    3725)), 4, 4, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0096 : BasePool := (.node gPool8p39_pool39Part0094
    gPool8p39_pool39Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0097 : BasePool := (.leaf ⟨((-2245, -9380, -2660), (3500,
    -3323, 8764), (-9100,
    1036, 4027)), 4, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0098 : BasePool := (.leaf ⟨((205, -1708, -9856), (9940,
    -1069, 392), (-1120, -9800,
    1675)), 4, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0099 : BasePool := (.node gPool8p39_pool39Part0097
    gPool8p39_pool39Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0100 : BasePool := (.node gPool8p39_pool39Part0096
    gPool8p39_pool39Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0101 : BasePool := (.leaf ⟨((-2995, 6700, -6800), (9260,
    307, -3776),
    (-2320, -7424, -6293)), 4, 6, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0102 : BasePool := (.leaf ⟨((-6005, -7624, 2432), (-6280,
    2605, -7340),
    (4960, -5932, -6349)), 4, 6, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0103 : BasePool := (.node gPool8p39_pool39Part0101
    gPool8p39_pool39Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0104 : BasePool := (.leaf ⟨((-9995, -400, 200), (400,
    -9997,
    -4),
    (200, 4, 10003)), 4, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0105 : BasePool := (.leaf ⟨((2245, -9100, 3500), (-2660,
    -4027, -8764), (9380,
    1036, -3323)), 4, 6, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0106 : BasePool := (.node gPool8p39_pool39Part0104
    gPool8p39_pool39Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0107 : BasePool := (.node gPool8p39_pool39Part0103
    gPool8p39_pool39Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0108 : BasePool := (.node gPool8p39_pool39Part0100
    gPool8p39_pool39Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0109 : BasePool := (.leaf ⟨((-2605, 4360, 8620), (-6920,
    5387, -4816), (-6740, -7216, 1613)), 4, 6, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0110 : BasePool := (.leaf ⟨((1235, 9064, -4052), (-9880,
    1525, 400), (980, 3952, 9139)), 4, 6, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0111 : BasePool := (.node gPool8p39_pool39Part0109
    gPool8p39_pool39Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0112 : BasePool := (.leaf ⟨((-1305, 2610, 9570), (7830,
    -5655, 2610), (6090, 7830, -1305)), 0, 0, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0113 : BasePool := (.leaf ⟨((-1595, -9628, 2204), (-9860,
    1421,
    -928), (580, -2320, -9715)), 4, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0114 : BasePool := (.node gPool8p39_pool39Part0112
    gPool8p39_pool39Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0115 : BasePool := (.node gPool8p39_pool39Part0111
    gPool8p39_pool39Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0116 : BasePool := (.leaf ⟨((1495, 230, 9890), (9338,
    -3335, -1334), (3266, 9430, -713)), 4, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0117 : BasePool := (.leaf ⟨((5075, -6380, 5800), (2900,
    -5075,
    -8120), (8120, 5800, -725)), 4, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0118 : BasePool := (.node gPool8p39_pool39Part0116
    gPool8p39_pool39Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0119 : BasePool := (.leaf ⟨((7015, 5842, 4094), (6670,
    -3335,
    -6670), (-2530, 7406, -6233)), 2, 6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0120 : BasePool := (.leaf ⟨((-1035, 5520, 8280), (-9936,
    -1035,
    -552), (552, -8280, 5589)), 0, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0121 : BasePool := (.node gPool8p39_pool39Part0119
    gPool8p39_pool39Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0122 : BasePool := (.node gPool8p39_pool39Part0118
    gPool8p39_pool39Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0123 : BasePool := (.node gPool8p39_pool39Part0115
    gPool8p39_pool39Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0124 : BasePool := (.node gPool8p39_pool39Part0108
    gPool8p39_pool39Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0125 : BasePool := (.node gPool8p39_pool39Part0093
    gPool8p39_pool39Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0126 : BasePool := (.node gPool8p39_pool39Part0062
    gPool8p39_pool39Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0127 : BasePool := (.leaf ⟨((7685, 580, -6380), (3364,
    -8845, 3248), (-5452, -4640, -6989)), 4, 3, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0128 : BasePool := (.leaf ⟨((1305, -6090, 7830), (5130,
    -6345, -5790), (8490, 4770, 2295)), 0, 0, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0129 : BasePool := (.node gPool8p39_pool39Part0127
    gPool8p39_pool39Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0130 : BasePool := (.leaf ⟨((1065, -4770, 8730), (7470,
    -5415, -3870), (6570, 6930, 2985)), 0, 0, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0131 : BasePool := (.leaf ⟨((-205, 6860, -7280), (9940,
    955,
    620), (1120, -7220, -6835)), 2, 0, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0132 : BasePool := (.node gPool8p39_pool39Part0130
    gPool8p39_pool39Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0133 : BasePool := (.node gPool8p39_pool39Part0129
    gPool8p39_pool39Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0134 : BasePool := (.leaf ⟨((-4795, 5380, -6940), (2980,
    8435, 4480), (8260, 80, -5645)), 3, 0, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0135 : BasePool := (.leaf ⟨((2995, -3700, -8800), (6700,
    -5755, 4700), (-6800, -7300, 755)), 4, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0136 : BasePool := (.node gPool8p39_pool39Part0134
    gPool8p39_pool39Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0137 : BasePool := (.leaf ⟨((-3335, 9338, -1334), (230,
    1495, 9890), (9430, 3266, -713)), 3, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0138 : BasePool := (.leaf ⟨((755, -9820, -1760), (-4220,
    1285, -8980), (9040, 1420, -4045)), 2, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0139 : BasePool := (.node gPool8p39_pool39Part0137
    gPool8p39_pool39Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0140 : BasePool := (.node gPool8p39_pool39Part0136
    gPool8p39_pool39Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0141 : BasePool := (.node gPool8p39_pool39Part0133
    gPool8p39_pool39Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0142 : BasePool := (.leaf ⟨((1285, 4220, 8980), (9820,
    755,
    -1760), (-1420, 9040, -4045)), 3, 0,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0143 : BasePool := (.leaf ⟨((-1805, 3440, -9220), (640,
    9395, 3380), (9820, 20, -1915)), 4, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0144 : BasePool := (.node gPool8p39_pool39Part0142
    gPool8p39_pool39Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0145 : BasePool := (.leaf ⟨((-235, -9920, -1280), (9920,
    -395, 1240), (-1280, -1240, 9845)), 4, 0, 20,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0146 : BasePool := (.leaf ⟨((-2125, 5620, -8000), (-6700,
    5125, 5380), (7120, 6500, 2675)), 4, 0, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0147 : BasePool := (.node gPool8p39_pool39Part0145
    gPool8p39_pool39Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0148 : BasePool := (.node gPool8p39_pool39Part0144
    gPool8p39_pool39Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0149 : BasePool := (.leaf ⟨((5895, 7710, -2430), (6954,
    -3303, 6390), (4122, -5454, -7305)), 0, 1,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0150 : BasePool := (.leaf ⟨((3417, -8910, 3006), (9306,
    2745, -2442), (1350, 3630, 9225)), 0, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0151 : BasePool := (.node gPool8p39_pool39Part0149
    gPool8p39_pool39Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0152 : BasePool := (.leaf ⟨((-4953, -7146, 4950), (7470,
    -585, 6630), (-4446, 6978, 5625)), 0, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0153 : BasePool := (.leaf ⟨((-9783, 594, -2010), (-90,
    -9705, -2430), (-2094, -2358, 9495)), 0, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0154 : BasePool := (.node gPool8p39_pool39Part0152
    gPool8p39_pool39Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0155 : BasePool := (.node gPool8p39_pool39Part0151
    gPool8p39_pool39Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0156 : BasePool := (.node gPool8p39_pool39Part0148
    gPool8p39_pool39Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0157 : BasePool := (.node gPool8p39_pool39Part0141
    gPool8p39_pool39Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0158 : BasePool := (.leaf ⟨((-7545, 5706, -3258), (-5310,
    -8217, -2094), (-3870, 150,
    9225)), 0, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0159 : BasePool := (.leaf ⟨((6085, -6020, 5180), (1708,
    -5381, -8260), (7756, 5908,
    -2245)), 2, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0160 : BasePool := (.node gPool8p39_pool39Part0158
    gPool8p39_pool39Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0161 : BasePool := (.leaf ⟨((-7027, 164, 7120), (6236,
    4973,
    6040), (-3440, 8680,
    -3595)), 2, 1, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0162 : BasePool := (.leaf ⟨((6955, -5720, -4360), (6136,
    1555, 7748), (-3752, -8060,
    4589)), 2, 2, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0163 : BasePool := (.node gPool8p39_pool39Part0161
    gPool8p39_pool39Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0164 : BasePool := (.node gPool8p39_pool39Part0160
    gPool8p39_pool39Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0165 : BasePool := (.leaf ⟨((5675, 8120, -1400), (-7336,
    4205, -5348),
    (-3752, 4060, 8339)), 2, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0166 : BasePool := (.leaf ⟨((4805, -1420, -8660), (8764,
    1285, 4652), (452,
    -9820, 1861)), 2, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0167 : BasePool := (.node gPool8p39_pool39Part0165
    gPool8p39_pool39Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0168 : BasePool := (.leaf ⟨((781, 3392, -9380), (1280,
    -9365, -3280),
    (-9892, -944, -1165)), 3, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0169 : BasePool := (.leaf ⟨((-1709, -6712, 7220), (4840,
    -6955, -5320),
    (8588, 2584, 4435)), 4, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0170 : BasePool := (.node gPool8p39_pool39Part0168
    gPool8p39_pool39Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0171 : BasePool := (.node gPool8p39_pool39Part0167
    gPool8p39_pool39Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0172 : BasePool := (.node gPool8p39_pool39Part0164
    gPool8p39_pool39Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0173 : BasePool := (.leaf ⟨((-493, 6460, 7624), (-9860,
    -1555, 680), (1624, -7480, 6443)), 4, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0174 : BasePool := (.leaf ⟨((-1235, 980, -9880), (-4052,
    -9139,
    -400), (-9064, 3952, 1525)), 4, 4, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0175 : BasePool := (.node gPool8p39_pool39Part0173
    gPool8p39_pool39Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0176 : BasePool := (.leaf ⟨((7483, -5644, 3500), (4156,
    -133,
    -9100), (5180, 8260, 2245)), 4, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0177 : BasePool := (.leaf ⟨((-1555, -8840, 4420), (-8840,
    -757,
    -4624), (4420, -4624, -7693)), 4, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0178 : BasePool := (.node gPool8p39_pool39Part0176
    gPool8p39_pool39Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0179 : BasePool := (.node gPool8p39_pool39Part0175
    gPool8p39_pool39Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0180 : BasePool := (.leaf ⟨((1305, 2610, 9570),
    (-174, 9657, -2610), (-9918, 174, 1305)), 0, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0181 : BasePool := (.leaf ⟨((1495, 230, -9890), (2990,
    -9545, 230), (-9430, -2990, -1495)), 3, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0182 : BasePool := (.node gPool8p39_pool39Part0180
    gPool8p39_pool39Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0183 : BasePool := (.leaf ⟨((-6003, 5796, -5520),
    (-8004, -4347, 4140), (0, 6900, 7245)), 0, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0184 : BasePool := (.leaf ⟨((7685, -4292, 4756), (580,
    -6931, -7192), (6380, 5800, -5075)), 4, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0185 : BasePool := (.node gPool8p39_pool39Part0183
    gPool8p39_pool39Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0186 : BasePool := (.node gPool8p39_pool39Part0182
    gPool8p39_pool39Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0187 : BasePool := (.node gPool8p39_pool39Part0179
    gPool8p39_pool39Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0188 : BasePool := (.node gPool8p39_pool39Part0172
    gPool8p39_pool39Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0189 : BasePool := (.node gPool8p39_pool39Part0157
    gPool8p39_pool39Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0190 : BasePool := (.leaf ⟨((725, -3016, -9512), (8120,
    -5365, 2320), (-5800, -7888, 2059)), 2, 6, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0191 : BasePool := (.leaf ⟨((2871, 2610, 9222), (-9570,
    1305, 2610), (-522, -9570, 2871)), 0, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0192 : BasePool := (.node gPool8p39_pool39Part0190
    gPool8p39_pool39Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0193 : BasePool := (.leaf ⟨((69, 4140, -9108), (-9108,
    3795,
    1656), (4140, 8280, 3795)), 0, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0194 : BasePool := (.leaf ⟨((-5895,
    -4710, 6570), (-7830, 1305, -6090), (2010, -8730, -4455)), 0, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0195 : BasePool := (.node gPool8p39_pool39Part0193
    gPool8p39_pool39Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0196 : BasePool := (.node gPool8p39_pool39Part0192
    gPool8p39_pool39Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0197 : BasePool := (.leaf ⟨((4393, 6026, -6670), (-7130,
    -2185, -6670), (-5474, 7682, 3335)), 4, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0198 : BasePool := (.leaf ⟨((-1575, 450, -9870), (-5250,
    -8505, 450), (-8370, 5250, 1575)), 0, 0, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0199 : BasePool := (.node gPool8p39_pool39Part0197
    gPool8p39_pool39Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0200 : BasePool := (.leaf ⟨((-2185, -6670, -7130),
    (-9430,
    3335, -230), (2530, 6670, -7015)), 2, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0201 : BasePool := (.leaf ⟨((4843, 4640, -7424), (-4640,
    8555, 2320), (7424, 2320, 6293)), 3, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0202 : BasePool := (.node gPool8p39_pool39Part0200
    gPool8p39_pool39Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0203 : BasePool := (.node gPool8p39_pool39Part0199
    gPool8p39_pool39Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0204 : BasePool := (.node gPool8p39_pool39Part0196
    gPool8p39_pool39Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0205 : BasePool := (.leaf ⟨((-5655, -3870, 7290), (2610,
    7545, 6030), (-7830, 5310, -3255)), 0, 0,
    4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0206 : BasePool := (.leaf ⟨((-9545, 1610, -2530), (2806,
    1817, -9430), (-1058, -9706, -2185)), 4, 4, 0,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0207 : BasePool := (.node gPool8p39_pool39Part0205
    gPool8p39_pool39Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0208 : BasePool := (.leaf ⟨((4045, -6560, 6380), (8240,
    5645, 580), (-3980, 5020, 7685)), 2, 0, 21,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0209 : BasePool := (.leaf ⟨((2439, 4698, 8490), (-1602,
    -8439, 5130), (9570, -2610, -1305)), 0, 4, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0210 : BasePool := (.node gPool8p39_pool39Part0208
    gPool8p39_pool39Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0211 : BasePool := (.node gPool8p39_pool39Part0207
    gPool8p39_pool39Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0212 : BasePool := (.leaf ⟨((-1421, -928, 9860), (2320,
    -9715, -580), (9628, 2204, 1595)), 4, 1,
    24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0213 : BasePool := (.leaf ⟨((6615, 3630, 6570), (-6030,
    7785, 1770), (-4470, -5130, 7335)), 0, 0, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0214 : BasePool := (.node gPool8p39_pool39Part0212
    gPool8p39_pool39Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0215 : BasePool := (.leaf ⟨((-2295, 4770, 8490), (-5790,
    6345, -5130), (-7830, -6090, 1305)), 0, 0,
    9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0216 : BasePool := (.leaf ⟨((7305, -6390, 2430), (6570,
    7545, 90), (-1890, 1530, 9705)), 0, 0, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0217 : BasePool := (.node gPool8p39_pool39Part0215
    gPool8p39_pool39Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0218 : BasePool := (.node gPool8p39_pool39Part0214
    gPool8p39_pool39Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0219 : BasePool := (.node gPool8p39_pool39Part0211
    gPool8p39_pool39Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0220 : BasePool := (.node gPool8p39_pool39Part0204
    gPool8p39_pool39Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0221 : BasePool := (.leaf ⟨((1285, -4220, -8980), (-9820,
    755, -1760),
    (1420, 9040, -4045)), 2, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0222 : BasePool := (.leaf ⟨((4165, -6820, 6020), (9020,
    3955, -1760), (-1180,
    6160, 7795)), 4, 0, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0223 : BasePool := (.node gPool8p39_pool39Part0221
    gPool8p39_pool39Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0224 : BasePool := (.leaf ⟨((-855, -1770, -9810), (5982,
    7785, -1926),
    (7974, -6030, 393)), 0, 3, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0225 : BasePool := (.leaf ⟨((6009, -990, 7938), (7830,
    -1305, -6090), (1638,
    9870, -9)), 0, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0226 : BasePool := (.node gPool8p39_pool39Part0224
    gPool8p39_pool39Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0227 : BasePool := (.node gPool8p39_pool39Part0223
    gPool8p39_pool39Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0228 : BasePool := (.leaf ⟨((5625, -6630, -4950), (-6978,
    -585,
    -7146), (4446, 7470, -4953)), 0, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0229 : BasePool := (.leaf ⟨((-4455, 8910, -930), (-8730,
    -4551,
    -1782), (-2010, 18, 9801)), 0, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0230 : BasePool := (.node gPool8p39_pool39Part0228
    gPool8p39_pool39Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0231 : BasePool := (.leaf ⟨((3465, -1746, -9222), (-9270,
    903,
    -3654), (1470, 9810, -1305)), 0, 6, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0232 : BasePool := (.leaf ⟨((7085, -1420, -6920), (6796,
    4045, 6128),
    (1928, -9040, 3829)), 2, 2, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0233 : BasePool := (.node gPool8p39_pool39Part0231
    gPool8p39_pool39Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0234 : BasePool := (.node gPool8p39_pool39Part0230
    gPool8p39_pool39Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0235 : BasePool := (.node gPool8p39_pool39Part0227
    gPool8p39_pool39Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0236 : BasePool := (.leaf ⟨((1555, 9880, 260),
    (-9880, 1547, 304), (260, -304, 9997)), 2, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0237 : BasePool := (.leaf ⟨((3245, 6520, 6860), (-7736,
    6005, -2048), (-5452, -4640, 6989)), 3, 2, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0238 : BasePool := (.node gPool8p39_pool39Part0236
    gPool8p39_pool39Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0239 : BasePool := (.leaf ⟨((725, -8120, -5800),
    (-7064, -4525, 5452), (-7048, 3700, -6061)), 3, 3, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0240 : BasePool := (.leaf ⟨((-6989, 6860, -2048),
    (5452, 3245, -7736), (-4640, -6520, -6005)), 3, 3, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0241 : BasePool := (.node gPool8p39_pool39Part0239
    gPool8p39_pool39Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0242 : BasePool := (.node gPool8p39_pool39Part0238
    gPool8p39_pool39Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0243 : BasePool := (.leaf ⟨((1555,
    260, 9880), (-9412, 3091, 1400), (-3016, -9512, 725)), 3, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0244 : BasePool := (.leaf ⟨((3539, -1352,
    -9260), (-8120, -5365, -2320), (-4652, 8336, -2995)), 4, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0245 : BasePool := (.node gPool8p39_pool39Part0243
    gPool8p39_pool39Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0246 : BasePool := (.leaf ⟨((-3781,
    8908, -2540), (-9020, -4165, -1180), (-2108, 1844, 9605)), 4, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0247 : BasePool := (.leaf ⟨((6805,
    6560, -3280), (-6560, 3443, -6724), (-3280, 6724, 6643)), 4, 6, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0248 : BasePool := (.node gPool8p39_pool39Part0246
    gPool8p39_pool39Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0249 : BasePool := (.node gPool8p39_pool39Part0245
    gPool8p39_pool39Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0250 : BasePool := (.node gPool8p39_pool39Part0242
    gPool8p39_pool39Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0251 : BasePool := (.node gPool8p39_pool39Part0235
    gPool8p39_pool39Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0252 : BasePool := (.node gPool8p39_pool39Part0220
    gPool8p39_pool39Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0253 : BasePool := (.node gPool8p39_pool39Part0189
    gPool8p39_pool39Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0254 : BasePool := (.node gPool8p39_pool39Part0126
    gPool8p39_pool39Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0255 : BasePool := (.leaf ⟨((-7015, 230, -7130), (-6670,
    3335, 6670), (2530,
    9430, -2185)), 2, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0256 : BasePool := (.leaf ⟨((-3289, 9430, -598), (5750,
    1495, -8050), (-7498, -2990,
    -5911)), 3, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0257 : BasePool := (.node gPool8p39_pool39Part0255
    gPool8p39_pool39Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0258 : BasePool := (.leaf ⟨((3205, 7220, 6140), (8620,
    -4915, 1280), (3940, 4880,
    -7795)), 4, 0, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0259 : BasePool := (.leaf ⟨((-2605, 2540, -9320), (7340,
    -5755, -3620), (-6280, -7780,
    -365)), 2, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0260 : BasePool := (.node gPool8p39_pool39Part0258
    gPool8p39_pool39Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0261 : BasePool := (.node gPool8p39_pool39Part0257
    gPool8p39_pool39Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0262 : BasePool := (.leaf ⟨((3245, 6860, 6520), (-9460,
    2555, 2020), (-280,
    -6820, 7315)), 2, 0, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0263 : BasePool := (.leaf ⟨((-8525, -1900, -4880),
    (-3380,
    -5125, 7900), (-4000,
    8380, 3725)), 3, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0264 : BasePool := (.node gPool8p39_pool39Part0262
    gPool8p39_pool39Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0265 : BasePool := (.leaf ⟨((6955, -4840, 5320), (-1960,
    5845, 7880),
    (-6920, -6520, 3115)), 3, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0266 : BasePool := (.leaf ⟨((7955, 3160, 5180), (760,
    7955,
    -6020), (-6020,
    5180, 6085)), 3, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0267 : BasePool := (.node gPool8p39_pool39Part0265
    gPool8p39_pool39Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0268 : BasePool := (.node gPool8p39_pool39Part0264
    gPool8p39_pool39Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0269 : BasePool := (.node gPool8p39_pool39Part0261
    gPool8p39_pool39Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0270 : BasePool := (.leaf ⟨((5075, -620, 8600), (-2900,
    9275, 2380), (-8120, -3700, 4525)), 3, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0271 : BasePool := (.leaf ⟨((-2605, 8980, -3560), (620,
    3835,
    9220), (9640, 2180, -1555)), 4, 0, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0272 : BasePool := (.node gPool8p39_pool39Part0270
    gPool8p39_pool39Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0273 : BasePool := (.leaf ⟨((-3595, 7960, -4880), (6040,
    -2005, -7720), (-7120, -5720, -4085)), 4, 0, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0274 : BasePool := (.leaf ⟨((-3609, 1770, 9162), (-9330,
    -855, -3510), (162, -9810, 1959)), 0, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0275 : BasePool := (.node gPool8p39_pool39Part0273
    gPool8p39_pool39Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0276 : BasePool := (.node gPool8p39_pool39Part0272
    gPool8p39_pool39Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0277 : BasePool := (.leaf ⟨((-5625, 8250, 630),
    (2334, 2313, -9450), (-7938, -5166, -3225)), 0, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0278 : BasePool := (.leaf ⟨((-1527, 9486, -2790),
    (2790, -2295, -9330), (-9486, -2202, -2295)), 0, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0279 : BasePool := (.node gPool8p39_pool39Part0277
    gPool8p39_pool39Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0280 : BasePool := (.leaf ⟨((-5751, -7182,
    3930), (6282, -6951, -3510), (5250, 450, 8505)), 0, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0281 : BasePool := (.leaf ⟨((-3255, -8370, -4410),
    (-1890, 5145, -8370), (9270, -1890, -3255)), 0, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0282 : BasePool := (.node gPool8p39_pool39Part0280
    gPool8p39_pool39Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0283 : BasePool := (.node gPool8p39_pool39Part0279
    gPool8p39_pool39Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0284 : BasePool := (.node gPool8p39_pool39Part0276
    gPool8p39_pool39Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0285 : BasePool := (.node gPool8p39_pool39Part0269
    gPool8p39_pool39Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0286 : BasePool := (.leaf ⟨((-4915, -1280, -8620),
    (-4880,
    -7795, 3940), (-7220, 6140, 3205)), 3, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0287 : BasePool := (.leaf ⟨((5075, -8120, -2900), (-8600,
    -4525, -2380), (620, 3700, -9275)), 4, 0, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0288 : BasePool := (.node gPool8p39_pool39Part0286
    gPool8p39_pool39Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0289 : BasePool := (.leaf ⟨((6009, 2862, 7470), (6138,
    -7641, -2010), (5130, 5790, -6345)), 0, 1, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0290 : BasePool := (.leaf ⟨((-4953, 7146, -4950), (-7470,
    -585, 6630), (4446, 6978, 5625)), 0, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0291 : BasePool := (.node gPool8p39_pool39Part0289
    gPool8p39_pool39Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0292 : BasePool := (.node gPool8p39_pool39Part0288
    gPool8p39_pool39Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0293 : BasePool := (.leaf ⟨((3177, 9486, -150), (8730,
    -2985, -3870), (-3714, 1098, -9225)), 0, 1,
    9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0294 : BasePool := (.leaf ⟨((1929, -378, 9810), (5922,
    -7929, -1470), (7830, 6090, -1305)), 0, 1, 9,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0295 : BasePool := (.node gPool8p39_pool39Part0293
    gPool8p39_pool39Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0296 : BasePool := (.leaf ⟨((-297, -6846, 7290), (4470,
    -6615, -6030), (8946, 3078, 3255)), 0, 1,
    11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0297 : BasePool := (.leaf ⟨((5607, -8274, 450), (8250,
    5625,
    630), (-774, 18, 9975)), 0, 1, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0298 : BasePool := (.node gPool8p39_pool39Part0296
    gPool8p39_pool39Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0299 : BasePool := (.node gPool8p39_pool39Part0295
    gPool8p39_pool39Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0300 : BasePool := (.node gPool8p39_pool39Part0292
    gPool8p39_pool39Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0301 : BasePool := (.leaf ⟨((1065, -6570, 7470), (1422,
    -7335, -6654), (9846, 1770, 153)),
    0, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0302 : BasePool := (.leaf ⟨((-567, 3630, -9306), (7194,
    6615, 2142), (6930, -6570, -2985)), 0, 2,
    15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0303 : BasePool := (.node gPool8p39_pool39Part0301
    gPool8p39_pool39Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0304 : BasePool := (.leaf ⟨((6951, -3510, -6282), (-450,
    8505, -5250), (7182, 3930, 5751)), 0,
    2, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0305 : BasePool := (.leaf ⟨((-4887, -8490, 2034), (-66,
    -2295, -9738), (8730, -4770, 1065)), 0, 2,
    21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0306 : BasePool := (.node gPool8p39_pool39Part0304
    gPool8p39_pool39Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0307 : BasePool := (.node gPool8p39_pool39Part0303
    gPool8p39_pool39Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0308 : BasePool := (.leaf ⟨((-5751, 5250, 6282), (3930,
    8505, -3510), (-7182, 450,
    -6951)), 0, 2, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0309 : BasePool := (.leaf ⟨((7977, 5130, 3186), (5886,
    -7785, -2202), (1350, 3630,
    -9225)), 0, 2, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0310 : BasePool := (.node gPool8p39_pool39Part0308
    gPool8p39_pool39Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0311 : BasePool := (.leaf ⟨((8169, -3150, -4842), (-2790,
    -9495, 1470), (-5058,
    150, -8631)), 0, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0312 : BasePool := (.leaf ⟨((4599, -5982, 6570), (-8682,
    -4599, 1890), (1890, -6570,
    -7305)), 0, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0313 : BasePool := (.node gPool8p39_pool39Part0311
    gPool8p39_pool39Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0314 : BasePool := (.node gPool8p39_pool39Part0310
    gPool8p39_pool39Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0315 : BasePool := (.node gPool8p39_pool39Part0307
    gPool8p39_pool39Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0316 : BasePool := (.node gPool8p39_pool39Part0300
    gPool8p39_pool39Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0317 : BasePool := (.node gPool8p39_pool39Part0285
    gPool8p39_pool39Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0318 : BasePool := (.leaf ⟨((3417, -3006, -8910),
    (-1350, 9225, -3630), (9306, 2442, 2745)), 0, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0319 : BasePool := (.leaf ⟨((2439, 8898, 3870), (7302,
    -4311, 5310), (6390, 1530, -7545)), 0, 4, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0320 : BasePool := (.node gPool8p39_pool39Part0318
    gPool8p39_pool39Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0321 : BasePool := (.leaf ⟨((-153, -9846, 1770),
    (-7470, -1065, -6570), (6654, -1422, -7335)), 0, 4, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0322 : BasePool := (.leaf ⟨((-3465, -6330, -6930),
    (4386, -7623, 4770), (-8298, -1386, 5415)), 0, 4, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0323 : BasePool := (.node gPool8p39_pool39Part0321
    gPool8p39_pool39Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0324 : BasePool := (.node gPool8p39_pool39Part0320
    gPool8p39_pool39Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0325 : BasePool := (.leaf ⟨((4455,
    -4374, -7818), (8910, 1257, 4374), (-930, -8910, 4455)), 0, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0326 : BasePool := (.leaf ⟨((43, -7976,
    -6040), (-9976, -493, 580), (-760, 6020, -7955)), 2, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0327 : BasePool := (.node gPool8p39_pool39Part0325
    gPool8p39_pool39Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0328 : BasePool := (.leaf ⟨((1525, -8600,
    4880), (-5608, -4819, -6740), (8144, -1708, -5555)), 2, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0329 : BasePool := (.leaf ⟨((827, 6236, 7780),
    (-8236, -3973, 4060), (5620, -6740, 4805)), 2, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0330 : BasePool := (.node gPool8p39_pool39Part0328
    gPool8p39_pool39Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0331 : BasePool := (.node gPool8p39_pool39Part0327
    gPool8p39_pool39Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0332 : BasePool := (.node gPool8p39_pool39Part0324
    gPool8p39_pool39Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0333 : BasePool := (.leaf ⟨((4435, -7220, -5320), (8588,
    1709, 4840), (-2584, -6712, 6955)), 2, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0334 : BasePool := (.leaf ⟨((2363, -9316, -2780), (9716,
    2363, 340), (340, -2780, 9605)), 2, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0335 : BasePool := (.node gPool8p39_pool39Part0333
    gPool8p39_pool39Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0336 : BasePool := (.leaf ⟨((965, 9020, -4220), (9332,
    -2299, -2780), (-3476, -3668, -8635)), 2, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0337 : BasePool := (.leaf ⟨((4147, 8896, 1940), (6496,
    -1397, -7480), (-6380, 4360, -6355)), 2, 1, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0338 : BasePool := (.node gPool8p39_pool39Part0336
    gPool8p39_pool39Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0339 : BasePool := (.node gPool8p39_pool39Part0335
    gPool8p39_pool39Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0340 : BasePool := (.leaf ⟨((-9941, -200, 1112), (1112,
    -3475, 9316), (200, 9380, 3475)), 2, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0341 : BasePool := (.leaf ⟨((-245, -8120, 5840), (4664,
    5075, 7252), (-8848, 2900, 3661)), 2, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0342 : BasePool := (.node gPool8p39_pool39Part0340
    gPool8p39_pool39Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0343 : BasePool := (.leaf ⟨((629, -3160, 9472), (-5272,
    7955, 3004), (-8480, -5180, -1165)), 2, 2, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0344 : BasePool := (.leaf ⟨((-2299, 2780, -9332), (3668,
    -8635, -3476), (-9020, -4220, 965)), 2, 2, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0345 : BasePool := (.node gPool8p39_pool39Part0343
    gPool8p39_pool39Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0346 : BasePool := (.node gPool8p39_pool39Part0342
    gPool8p39_pool39Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0347 : BasePool := (.node gPool8p39_pool39Part0339
    gPool8p39_pool39Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0348 : BasePool := (.node gPool8p39_pool39Part0332
    gPool8p39_pool39Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0349 : BasePool := (.leaf ⟨((307, -3776, 9260), (-7424,
    -6293, -2320), (6700, -6800,
    -2995)), 2, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0350 : BasePool := (.leaf ⟨((4595, -8260, 3280), (-5188,
    -5491, -6560), (7216, 1312,
    -6805)), 2, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0351 : BasePool := (.node gPool8p39_pool39Part0349
    gPool8p39_pool39Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0352 : BasePool := (.leaf ⟨((2675, 6500, 7120), (-3172,
    7571, -5720), (-9104,
    -728, 4085)), 2, 4, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0353 : BasePool := (.leaf ⟨((7435, -6416, -1912), (1520,
    -1165, 9820), (-6520,
    -7588, 109)), 2, 6, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0354 : BasePool := (.node gPool8p39_pool39Part0352
    gPool8p39_pool39Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0355 : BasePool := (.node gPool8p39_pool39Part0351
    gPool8p39_pool39Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0356 : BasePool := (.leaf ⟨((3245, -9100, -2600), (3380,
    -1453,
    9304), (-8840, -3896, 2603)), 2, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0357 : BasePool := (.leaf ⟨((9965, -196, -872), (580,
    8845,
    4640),
    (680, -4672, 8821)), 2, 6, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0358 : BasePool := (.node gPool8p39_pool39Part0356
    gPool8p39_pool39Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0359 : BasePool := (.leaf ⟨((-595, 8680, 4940), (7096,
    -3115, 6328),
    (7028, 3880, -5971)), 3, 2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0360 : BasePool := (.leaf ⟨((-10003, 40, -196), (40,
    -9205,
    -3920), (-196,
    -3920, 9203)), 3, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0361 : BasePool := (.node gPool8p39_pool39Part0359
    gPool8p39_pool39Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0362 : BasePool := (.node gPool8p39_pool39Part0358
    gPool8p39_pool39Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0363 : BasePool := (.node gPool8p39_pool39Part0355
    gPool8p39_pool39Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0364 : BasePool := (.leaf ⟨((-7493, 4700, -4676), (1420,
    -5755, -8060), (-6476, -6700, 3643)), 3, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0365 : BasePool := (.leaf ⟨((-9901, -680, 1268), (1432,
    -5515, 8224), (140, 8320, 5555)), 3, 3, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0366 : BasePool := (.node gPool8p39_pool39Part0364
    gPool8p39_pool39Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0367 : BasePool := (.leaf ⟨((2059, 4880, 8488), (-7888,
    5965, -1516), (-5800, -6380, 5075)), 3, 3, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0368 : BasePool := (.leaf ⟨((7315, -2020, 6520), (-3868,
    -9101, 1520), (5624, -3632, -7435)), 3, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0369 : BasePool := (.node gPool8p39_pool39Part0367
    gPool8p39_pool39Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0370 : BasePool := (.node gPool8p39_pool39Part0366
    gPool8p39_pool39Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0371 : BasePool := (.leaf ⟨((2125, 8000,
    5620), (1088, -5909, 8000), (9716, -1088, -2125)), 3, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0372 : BasePool := (.leaf ⟨((-7379, 5972,
    3160), (1940, 6355, -7480), (-6472, -4904, -5845)), 3, 4, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0373 : BasePool := (.node gPool8p39_pool39Part0371
    gPool8p39_pool39Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0374 : BasePool := (.leaf ⟨((-6005,
    2432, 7624), (4960, -6349, 5932), (6280, 7340, 2605)), 3, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0375 : BasePool := (.leaf ⟨((1709, -8588,
    4840), (7220, 4435, 5320), (-6712, 2584, 6955)), 4, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0376 : BasePool := (.node gPool8p39_pool39Part0374
    gPool8p39_pool39Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0377 : BasePool := (.node gPool8p39_pool39Part0373
    gPool8p39_pool39Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0378 : BasePool := (.node gPool8p39_pool39Part0370
    gPool8p39_pool39Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0379 : BasePool := (.node gPool8p39_pool39Part0363
    gPool8p39_pool39Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0380 : BasePool := (.node gPool8p39_pool39Part0348
    gPool8p39_pool39Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0381 : BasePool := (.node gPool8p39_pool39Part0317
    gPool8p39_pool39Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0382 : BasePool := (.leaf ⟨((-493, 9976, 580), (7976, 43,
    6040), (6020, 760, -7955)), 4, 1,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0383 : BasePool := (.leaf ⟨((1165, -3280, 9380), (944,
    -9365, -3392), (9892, 1280, -781)), 4, 3, 10,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0384 : BasePool := (.node gPool8p39_pool39Part0382
    gPool8p39_pool39Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0385 : BasePool := (.leaf ⟨((2605, 620, -9640), (-8236,
    -5075, -2552), (-5048, 8600, -811)), 4, 3,
    16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0386 : BasePool := (.leaf ⟨((1595, -6380, 7540), (9724,
    -325, -2332), (1732, 7700, 6149)), 4, 3, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0387 : BasePool := (.node gPool8p39_pool39Part0385
    gPool8p39_pool39Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0388 : BasePool := (.node gPool8p39_pool39Part0384
    gPool8p39_pool39Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0389 : BasePool := (.leaf ⟨((-9613, -2660, 784), (-2660,
    8045, -5320), (784, -5320, -8437)),
    4, 3, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0390 : BasePool := (.leaf ⟨((-2387, 2216, -9460), (-8984,
    -4213, 1280), (-3700, 8800, 2995)), 4,
    4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0391 : BasePool := (.node gPool8p39_pool39Part0389
    gPool8p39_pool39Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0392 : BasePool := (.leaf ⟨((2989, 9548, -40), (8780,
    -2765,
    -3920), (-3752, 1136, -9205)), 4,
    4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0393 : BasePool := (.leaf ⟨((9589, -2752, -760), (1760,
    7795, -6020), (2248, 5636, 7955)), 4, 4, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0394 : BasePool := (.node gPool8p39_pool39Part0392
    gPool8p39_pool39Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0395 : BasePool := (.node gPool8p39_pool39Part0391
    gPool8p39_pool39Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0396 : BasePool := (.node gPool8p39_pool39Part0388
    gPool8p39_pool39Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0397 : BasePool := (.leaf ⟨((-4619, 2192, 8600), (-5200,
    -8525, -620), (7192, -4756,
    5075)), 4, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0398 : BasePool := (.leaf ⟨((5611, -6448, -5200), (-7280,
    -6835, 620), (-3952, 3436,
    -8525)), 4, 4, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0399 : BasePool := (.node gPool8p39_pool39Part0397
    gPool8p39_pool39Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0400 : BasePool := (.leaf ⟨((4235, 8584, -2912), (7880,
    -5075, -3500), (-4480,
    -812, -8909)), 4, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0401 : BasePool := (.leaf ⟨((3245, -5900, -7400), (8180,
    5683, -944), (4760, -5744,
    6667)), 4, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0402 : BasePool := (.node gPool8p39_pool39Part0400
    gPool8p39_pool39Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0403 : BasePool := (.node gPool8p39_pool39Part0399
    gPool8p39_pool39Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0404 : BasePool := (.leaf ⟨((-4525, -7832, 4276), (8600,
    -2549, 4432),
    (-2380, 5680, 7885)), 4, 6, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0405 : BasePool := (.leaf ⟨((-5755, 7300, 3700), (-8180,
    -4987, -2884),
    (-260, -4684, 8837)), 4, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0406 : BasePool := (.node gPool8p39_pool39Part0404
    gPool8p39_pool39Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0407 : BasePool := (.leaf ⟨((-8555, -2320, 4640), (5104,
    -5365,
    6728), (928, 8120, 5771)), 4, 3, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0408 : BasePool := (.leaf ⟨((1495, -9430, -2990), (6118,
    -1495, 7774),
    (-7774, -2990, 5543)), 3, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0409 : BasePool := (.node gPool8p39_pool39Part0407
    gPool8p39_pool39Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0410 : BasePool := (.node gPool8p39_pool39Part0406
    gPool8p39_pool39Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0411 : BasePool := (.node gPool8p39_pool39Part0403
    gPool8p39_pool39Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0412 : BasePool := (.node gPool8p39_pool39Part0396
    gPool8p39_pool39Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0413 : BasePool := (.leaf ⟨((9545, 1978,
    -2254), (-230, -7015, -7130), (-2990, 6854, -6647)), 3, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0414 : BasePool := (.leaf ⟨((6005, -6280,
    4960), (-6520, -7435, -1520), (4640, -2320, -8555)), 2, 0, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0415 : BasePool := (.node gPool8p39_pool39Part0413
    gPool8p39_pool39Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0416 : BasePool := (.leaf ⟨((8645,
    4940, -980), (1460, -595, 9880), (4820, -8680, -1235)), 2, 0, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0417 : BasePool := (.leaf ⟨((5485, 3080,
    7780), (-8120, 4205, 4060), (-2020, -8540, 4805)), 3, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0418 : BasePool := (.node gPool8p39_pool39Part0416
    gPool8p39_pool39Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0419 : BasePool := (.node gPool8p39_pool39Part0415
    gPool8p39_pool39Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0420 : BasePool := (.leaf ⟨((-1285, 1420, -9820), (-8980,
    4045, 1760), (4220, 9040, 755)), 3, 0, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0421 : BasePool := (.leaf ⟨((9595, -2380, -1540), (-980,
    -7885, 6080), (-2660, -5680, -7795)), 4, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0422 : BasePool := (.node gPool8p39_pool39Part0420
    gPool8p39_pool39Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0423 : BasePool := (.leaf ⟨((1595, -9860, 580), (9860,
    1555,
    -680), (580, 680, 9965)), 4, 0, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0424 : BasePool := (.leaf ⟨((-5655, 3510, 7470), (6786,
    -3177, 6630), (4698, 8814, -585)), 0, 1, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0425 : BasePool := (.node gPool8p39_pool39Part0423
    gPool8p39_pool39Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0426 : BasePool := (.node gPool8p39_pool39Part0422
    gPool8p39_pool39Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0427 : BasePool := (.node gPool8p39_pool39Part0419
    gPool8p39_pool39Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0428 : BasePool := (.leaf ⟨((-153, 1770, 9846), (6654,
    -7335, 1422), (7470, 6570, -1065)), 0, 2,
    17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0429 : BasePool := (.leaf ⟨((7305, 2430, 6390), (-4122,
    -5895, 6954), (5454, -7710, -3303)), 0, 2, 20,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0430 : BasePool := (.node gPool8p39_pool39Part0428
    gPool8p39_pool39Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0431 : BasePool := (.leaf ⟨((3303, -7710, -5454), (-6954,
    -5895, 4122), (-6390, 2430, -7305)), 0, 3,
    22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0432 : BasePool := (.leaf ⟨((-9801, 18, 2010), (-1782,
    4551,
    -8730), (-930, -8910, -4455)), 0, 4, 21,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0433 : BasePool := (.node gPool8p39_pool39Part0431
    gPool8p39_pool39Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0434 : BasePool := (.node gPool8p39_pool39Part0430
    gPool8p39_pool39Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0435 : BasePool := (.leaf ⟨((2745, -6534, 7062), (-990,
    7113, 6966), (-9570, -2610, 1305)),
    0, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0436 : BasePool := (.leaf ⟨((9365, -3280, -1280), (-2992,
    -9331, 2020), (-1856, -1508, -9715)), 2,
    1, 23, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0437 : BasePool := (.node gPool8p39_pool39Part0435
    gPool8p39_pool39Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0438 : BasePool := (.leaf ⟨((-13, 6640, 7484), (10000,
    245,
    -200), (-316, 7480, -6637)), 3,
    3, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0439 : BasePool := (.leaf ⟨((-365, -7780, 6280), (-9628,
    -1421, -2320), (2696, -6128, -7435)), 3, 4,
    22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0440 : BasePool := (.node gPool8p39_pool39Part0438
    gPool8p39_pool39Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0441 : BasePool := (.node gPool8p39_pool39Part0437
    gPool8p39_pool39Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0442 : BasePool := (.node gPool8p39_pool39Part0434
    gPool8p39_pool39Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0443 : BasePool := (.node gPool8p39_pool39Part0427
    gPool8p39_pool39Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0444 : BasePool := (.node gPool8p39_pool39Part0412
    gPool8p39_pool39Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0445 : BasePool := (.leaf ⟨((4165, -6820, 6020), (4468,
    7301,
    5180), (-7924, 532, 6085)), 4, 4, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0446 : BasePool := (.leaf ⟨((7685, -6380, -580), (5452,
    6989, -4640),
    (3364, 3248, 8845)), 3, 4, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0447 : BasePool := (.node gPool8p39_pool39Part0445
    gPool8p39_pool39Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0448 : BasePool := (.leaf ⟨((-4165, -8180, -3980),
    (-2380,
    -3245,
    9160), (-8780, 4760, -595)), 4, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0449 : BasePool := (.leaf ⟨((-5965, -7220, -3520), (6380,
    -1595,
    -7540), (4880, -6740, 5555)), 3, 0, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0450 : BasePool := (.node gPool8p39_pool39Part0448
    gPool8p39_pool39Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0451 : BasePool := (.node gPool8p39_pool39Part0447
    gPool8p39_pool39Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0452 : BasePool := (.leaf ⟨((1555, -7480, 6460),
    (-7480, -5165, -4180), (6460, -4180, -6395)), 3, 0, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0453 : BasePool := (.leaf ⟨((-1915, -20, 9820),
    (-3380, 9395, -640), (-9220, -3440, -1805)), 4, 0, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0454 : BasePool := (.node gPool8p39_pool39Part0452
    gPool8p39_pool39Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0455 : BasePool := (.leaf ⟨((1065, 4770,
    8730), (774, -8793, 4710), (9918, 174, -1305)), 0, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0456 : BasePool := (.leaf ⟨((9783, -906, -1890),
    (-1470, 3465, -9270), (1494, 9342, 3255)), 0, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0457 : BasePool := (.node gPool8p39_pool39Part0455
    gPool8p39_pool39Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0458 : BasePool := (.node gPool8p39_pool39Part0454
    gPool8p39_pool39Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0459 : BasePool := (.node gPool8p39_pool39Part0451
    gPool8p39_pool39Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0460 : BasePool := (.leaf ⟨((4455, 8190, 3630), (7686,
    -5577, 3150), (4602, 1386, -8775)), 0, 1, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0461 : BasePool := (.leaf ⟨((-2125, -5620, -8000), (1676,
    -8275, 5368), (-9632, -200, 2699)), 2, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0462 : BasePool := (.node gPool8p39_pool39Part0460
    gPool8p39_pool39Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0463 : BasePool := (.leaf ⟨((-1165, -9820, -1520), (8284,
    -1805, 5312), (-5488, -640, 8341)), 2, 2, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0464 : BasePool := (.leaf ⟨((1285, 4220, 8980), (-4756,
    -7685, 4292), (8708, -4820, 1019)), 3, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0465 : BasePool := (.node gPool8p39_pool39Part0463
    gPool8p39_pool39Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0466 : BasePool := (.node gPool8p39_pool39Part0462
    gPool8p39_pool39Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0467 : BasePool := (.leaf ⟨((-5435, -580, 8380), (8236,
    1595, 5452), (-1652, 9860, -389)), 3, 3,
    13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0468 : BasePool := (.leaf ⟨((4805, 4060, -7780), (3508,
    -9019, -2540), (-8044, -1508, -5755)), 3, 4, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0469 : BasePool := (.node gPool8p39_pool39Part0467
    gPool8p39_pool39Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0470 : BasePool := (.leaf ⟨((-1915, -3380, 9220), (20,
    -9395, -3440), (9820, -640, 1805)), 4, 0, 10,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0471 : BasePool := (.leaf ⟨((5607, 8250, -774), (-8274,
    5625, 18), (450, 630, 9975)), 0, 2, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0472 : BasePool := (.node gPool8p39_pool39Part0470
    gPool8p39_pool39Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0473 : BasePool := (.node gPool8p39_pool39Part0469
    gPool8p39_pool39Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0474 : BasePool := (.node gPool8p39_pool39Part0466
    gPool8p39_pool39Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0475 : BasePool := (.node gPool8p39_pool39Part0459
    gPool8p39_pool39Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0476 : BasePool := (.leaf ⟨((-1165, -8480, 5180), (-3280,
    -4595, -8260), (9380,
    -2660, -2245)), 3, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0477 : BasePool := (.leaf ⟨((3245, -1100, -9400), (-5900,
    -8005, -1100), (-7400,
    5900, -3245)), 3, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0478 : BasePool := (.node gPool8p39_pool39Part0476
    gPool8p39_pool39Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0479 : BasePool := (.leaf ⟨((245, 7480, -6640), (-7880,
    4235, 4480), (6160,
    5120, 5995)), 3, 0, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0480 : BasePool := (.leaf ⟨((2169, -9558, -2010), (9342,
    2631, -2430), (2850, -1350,
    9495)), 0, 1, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0481 : BasePool := (.node gPool8p39_pool39Part0479
    gPool8p39_pool39Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0482 : BasePool := (.node gPool8p39_pool39Part0478
    gPool8p39_pool39Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0483 : BasePool := (.leaf ⟨((-3465, 4386, -8298), (-6330,
    -7623, -1386),
    (-6930, 4770, 5415)), 0, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0484 : BasePool := (.leaf ⟨((-1235, 980, 9880), (-4052,
    -9139, 400), (9064,
    -3952, 1525)), 3, 4, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0485 : BasePool := (.node gPool8p39_pool39Part0483
    gPool8p39_pool39Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0486 : BasePool := (.leaf ⟨((-5515, 8320, -680), (928,
    1421,
    9860), (8296,
    5372, -1555)), 4, 4, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0487 : BasePool := (.leaf ⟨((2185, 9430, -2530), (1702,
    2185, 9614), (9614, -2530,
    -1127)), 2, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0488 : BasePool := (.node gPool8p39_pool39Part0486
    gPool8p39_pool39Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0489 : BasePool := (.node gPool8p39_pool39Part0485
    gPool8p39_pool39Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0490 : BasePool := (.node gPool8p39_pool39Part0482
    gPool8p39_pool39Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0491 : BasePool := (.leaf ⟨((-1495, 7774, -6118), (-2990,
    5543,
    7774), (9430, 2990, 1495)), 3, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0492 : BasePool := (.leaf ⟨((-1495, 9430, 2990), (-5750,
    -3289, 7498),
    (8050, -598, 5911)), 3, 5, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0493 : BasePool := (.node gPool8p39_pool39Part0491
    gPool8p39_pool39Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0494 : BasePool := (.leaf ⟨((-1035, -5520, -8280), (9936,
    -1035,
    -552), (-552, -8280, 5589)), 0, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0495 : BasePool := (.leaf ⟨((-5625, -8250, 630), (-4950,
    2745, -8250),
    (6630, -4950, -5625)), 0, 0, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0496 : BasePool := (.node gPool8p39_pool39Part0494
    gPool8p39_pool39Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0497 : BasePool := (.node gPool8p39_pool39Part0493
    gPool8p39_pool39Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0498 : BasePool := (.leaf ⟨((8775, 3150, -3630), (-2850,
    9495, 1350), (3870, -150, 9225)), 0, 0, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0499 : BasePool := (.leaf ⟨((4455, 6090, 6570), (8730,
    -1305,
    -4710), (-2010, 7830, -5895)), 0, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0500 : BasePool := (.node gPool8p39_pool39Part0498
    gPool8p39_pool39Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0501 : BasePool := (.leaf ⟨((-7065, -6930, 1470), (-1470,
    3465, 9270), (-6930, 6330, -3465)), 0, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0502 : BasePool := (.leaf ⟨((1305, 990, -9870), (-9570,
    2745,
    -990), (2610, 9570, 1305)), 0, 0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0503 : BasePool := (.node gPool8p39_pool39Part0501
    gPool8p39_pool39Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0504 : BasePool := (.node gPool8p39_pool39Part0500
    gPool8p39_pool39Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0505 : BasePool := (.node gPool8p39_pool39Part0497
    gPool8p39_pool39Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0506 : BasePool := (.node gPool8p39_pool39Part0490
    gPool8p39_pool39Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0507 : BasePool := (.node gPool8p39_pool39Part0475
    gPool8p39_pool39Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0508 : BasePool := (.node gPool8p39_pool39Part0444
    gPool8p39_pool39Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0509 : BasePool := (.node gPool8p39_pool39Part0381
    gPool8p39_pool39Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p39_pool39Part0510 : BasePool := (.node gPool8p39_pool39Part0254
    gPool8p39_pool39Part0509)

/-- Generated certificate root. -/
noncomputable def pool39 : BasePool := gPool8p39_pool39Part0510

theorem pool39_ok : poolValid 23 29 dirs23 dirs29 pool39 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
