/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p102 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool102` for the quad geo pool8p102 case. -/
noncomputable abbrev gPool8p102_pool102_part_0000 : BasePool := (.leaf ⟨((3205, 6140, -7220),
    (-9260,
    3653, -1004), (2020, 7004, 6853)), 3, 6, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0001 : BasePool := (.leaf ⟨((-6283, 4256, -6520),
    (-6656,
    -7283, 1660), (-4040, 5380, 7405)), 1, 1, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0002 : BasePool := (.node gPool8p102_pool102_part_0000
    gPool8p102_pool102_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0003 : BasePool := (.leaf ⟨((6779, 2180, 7028), (6028,
    3835, -7004), (-4220, 8980, 1285)), 1, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0004 : BasePool := (.leaf ⟨((2677, 8536, -4480), (7064,
    1427,
    6940), (6560, -5020, -5645)), 2, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0005 : BasePool := (.node gPool8p102_pool102_part_0003
    gPool8p102_pool102_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0006 : BasePool := (.node gPool8p102_pool102_part_0002
    gPool8p102_pool102_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0007 : BasePool := (.leaf ⟨((4147, 6496, 6380),
    (1504, -7403, 6560), (8980, -1760, -4045)), 2, 1, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0008 : BasePool := (.leaf ⟨((-493, -7300, -6824),
    (-9860, -755, 1520), (-1624, 6800, -7157)), 2, 2, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0009 : BasePool := (.node gPool8p102_pool102_part_0007
    gPool8p102_pool102_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0010 : BasePool := (.leaf ⟨((1723, -1340,
    9764), (-9460, 2555, 2020), (-2764, -9580, -827)), 2, 2, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0011 : BasePool := (.leaf ⟨((9811, 1420, 1352),
    (52, -7085, 7064), (1960, -6920, -6955)), 2, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0012 : BasePool := (.node gPool8p102_pool102_part_0010
    gPool8p102_pool102_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0013 : BasePool := (.node gPool8p102_pool102_part_0009
    gPool8p102_pool102_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0014 : BasePool := (.node gPool8p102_pool102_part_0006
    gPool8p102_pool102_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0015 : BasePool := (.leaf ⟨((-6931, -4540, 5608),
    (4292,
    -8845, -1856), (5800, 1120, 8075)), 2, 3, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0016 : BasePool := (.leaf ⟨((-6635, 2416, 7088),
    (-5680,
    -7795, -2660), (4880, -5788, 6541)), 2, 5, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0017 : BasePool := (.node gPool8p102_pool102_part_0015
    gPool8p102_pool102_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0018 : BasePool := (.leaf ⟨((2989, -40, -9548), (3752,
    9205, 1136), (8780, -3920, 2765)), 3, 2, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0019 : BasePool := (.leaf ⟨((7163, 4060, 5684), (-980,
    8645, -4940), (-6916, 2980, 6587)), 3, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0020 : BasePool := (.node gPool8p102_pool102_part_0018
    gPool8p102_pool102_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0021 : BasePool := (.node gPool8p102_pool102_part_0017
    gPool8p102_pool102_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0022 : BasePool := (.leaf ⟨((3245, 280, -9460), (-1576,
    -9845, -832), (-9332, 1760, -3149)), 3, 3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0023 : BasePool := (.leaf ⟨((7301, -6500, 2132), (2132,
    5125, 8324), (-6500, -5620, 5125)), 3, 3, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0024 : BasePool := (.node gPool8p102_pool102_part_0022
    gPool8p102_pool102_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0025 : BasePool := (.leaf ⟨((7637, 3784, 5240), (-6184,
    6637, 4220), (-1880, -6460, 7405)), 3, 4, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0026 : BasePool := (.leaf ⟨((-6955, -680, 7160),
    (-6920,
    3347, -6404), (-1960, -9404, -2797)), 3, 5, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0027 : BasePool := (.node gPool8p102_pool102_part_0025
    gPool8p102_pool102_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0028 : BasePool := (.node gPool8p102_pool102_part_0024
    gPool8p102_pool102_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0029 : BasePool := (.node gPool8p102_pool102_part_0021
    gPool8p102_pool102_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0030 : BasePool := (.node gPool8p102_pool102_part_0014
    gPool8p102_pool102_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0031 : BasePool := (.leaf ⟨((-8645, 1460, -4820),
    (2180,
    -7547, -6196), (-4540, -6404,
    6203)), 3, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0032 : BasePool := (.leaf ⟨((8819, 4640, -892), (4192,
    -8555, -3056), (-2180, 2320,
    -9485)), 1, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0033 : BasePool := (.node gPool8p102_pool102_part_0031
    gPool8p102_pool102_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0034 : BasePool := (.leaf ⟨((629, -9472, -3160), (8480,
    -1165, 5180), (-5272,
    -3004, 7955)), 1, 4, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0035 : BasePool := (.leaf ⟨((-9355, 440, 3520), (2552,
    -6061, 7540), (2464, 7948,
    5555)), 2, 4, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0036 : BasePool := (.node gPool8p102_pool102_part_0034
    gPool8p102_pool102_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0037 : BasePool := (.node gPool8p102_pool102_part_0033
    gPool8p102_pool102_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0038 : BasePool := (.leaf ⟨((-7283, 1660, 6656), (5380,
    7405, 4040),
    (-4256, 6520, -6283)), 2, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0039 : BasePool := (.leaf ⟨((2059, -8488, -4880),
    (5800,
    5075, -6380),
    (7888, -1516, 5965)), 3, 1, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0040 : BasePool := (.node gPool8p102_pool102_part_0038
    gPool8p102_pool102_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0041 : BasePool := (.leaf ⟨((6637, -4220, 6184), (6460,
    7405, -1880),
    (-3784, 5240, 7637)), 1, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0042 : BasePool := (.leaf ⟨((-2387, -2216, -9460),
    (8984,
    -4213, -1280),
    (-3700, -8800, 2995)), 2, 1, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0043 : BasePool := (.node gPool8p102_pool102_part_0041
    gPool8p102_pool102_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0044 : BasePool := (.node gPool8p102_pool102_part_0040
    gPool8p102_pool102_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0045 : BasePool := (.node gPool8p102_pool102_part_0037
    gPool8p102_pool102_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0046 : BasePool := (.leaf ⟨((395, -4960, 8680),
    (3968, 8051, 4420), (-9176, 3268, 2285)), 2, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0047 : BasePool := (.leaf ⟨((-2285, -9596, -1672),
    (-5380,
    2675, -8000), (8120, -928, -5771)), 2, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0048 : BasePool := (.node gPool8p102_pool102_part_0046
    gPool8p102_pool102_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0049 : BasePool := (.leaf ⟨((-2605, 9512, -1684),
    (-1240, -2059, -9712), (-9580, -2320, 1715)), 1, 5, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0050 : BasePool := (.leaf ⟨((3853, -9104, -1540),
    (-6896, -3947, 6080), (-6140, -1280, -7795)), 2, 4, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0051 : BasePool := (.node gPool8p102_pool102_part_0049
    gPool8p102_pool102_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0052 : BasePool := (.node gPool8p102_pool102_part_0048
    gPool8p102_pool102_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0053 : BasePool := (.leaf ⟨((8467,
    5180, -1256), (-4220, 7955, 4360), (3256, -3160, 8917)), 3, 3, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0054 : BasePool := (.leaf ⟨((-1915, 9820,
    20), (2828, 571, -9580), (-9404, -1828, -2885)), 3, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0055 : BasePool := (.node gPool8p102_pool102_part_0053
    gPool8p102_pool102_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0056 : BasePool := (.leaf ⟨((1747, 5804,
    7960), (1004, -8147, 5720), (9800, -200, -2005)), 3, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0057 : BasePool := (.leaf ⟨((2245, -5908, 7756),
    (8260, 5381, 1708), (-5180, 6020, 6085)), 3, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0058 : BasePool := (.node gPool8p102_pool102_part_0056
    gPool8p102_pool102_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0059 : BasePool := (.node gPool8p102_pool102_part_0055
    gPool8p102_pool102_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0060 : BasePool := (.node gPool8p102_pool102_part_0052
    gPool8p102_pool102_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0061 : BasePool := (.node gPool8p102_pool102_part_0045
    gPool8p102_pool102_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0062 : BasePool := (.node gPool8p102_pool102_part_0030
    gPool8p102_pool102_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0063 : BasePool := (.leaf ⟨((-9485, 1712, -2684),
    (2320,
    -2059, -9512), (-2180, -9640, 1555)), 3, 5, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0064 : BasePool := (.leaf ⟨((3245, 5044, -8008),
    (-3380,
    8525, 4000), (8840, 1408, 4469)), 3, 5, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0065 : BasePool := (.node gPool8p102_pool102_part_0063
    gPool8p102_pool102_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0066 : BasePool := (.leaf ⟨((5645, 7952, 2236), (-8240,
    5611, 848), (-580, -2320, 9715)), 2, 5, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0067 : BasePool := (.leaf ⟨((7819, -4000, 4792), (3392,
    -3725, -8644), (5240, 8380, -1555)), 3, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0068 : BasePool := (.node gPool8p102_pool102_part_0066
    gPool8p102_pool102_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0069 : BasePool := (.node gPool8p102_pool102_part_0065
    gPool8p102_pool102_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0070 : BasePool := (.leaf ⟨((-4411, -8980, 52), (-7748,
    3835, 5036), (-4540, 2180, -8645)), 2, 2,
    4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0071 : BasePool := (.leaf ⟨((8491, -200, 5288), (-3112,
    -8275, 4684), (4280, -5620, -7085)), 2, 2, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0072 : BasePool := (.node gPool8p102_pool102_part_0070
    gPool8p102_pool102_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0073 : BasePool := (.leaf ⟨((5971, -4940, -6328),
    (-7028,
    595, -7096), (3880, 8680, -3115)), 2, 3, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0074 : BasePool := (.leaf ⟨((-773, -9836, -1660),
    (-836,
    1723, -9820), (9940, -620, -955)), 2, 4, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0075 : BasePool := (.node gPool8p102_pool102_part_0073
    gPool8p102_pool102_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0076 : BasePool := (.node gPool8p102_pool102_part_0072
    gPool8p102_pool102_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0077 : BasePool := (.node gPool8p102_pool102_part_0069
    gPool8p102_pool102_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0078 : BasePool := (.leaf ⟨((-5075, 5656, -6508),
    (8120,
    5675, -1400), (2900, -5992,
    -7469)), 2, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0079 : BasePool := (.leaf ⟨((2605, 4280, -8660),
    (-9544,
    -245, -2992), (-1492, 9040,
    4019)), 3, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0080 : BasePool := (.node gPool8p102_pool102_part_0078
    gPool8p102_pool102_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0081 : BasePool := (.leaf ⟨((-6931, 4540, -5608),
    (-4292,
    -8845, -1856), (-5800,
    1120, 8075)), 3, 2, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0082 : BasePool := (.leaf ⟨((-9083, -4180, -356),
    (2660,
    -6395, 7220), (-3244, 6460,
    6917)), 3, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0083 : BasePool := (.node gPool8p102_pool102_part_0081
    gPool8p102_pool102_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0084 : BasePool := (.node gPool8p102_pool102_part_0080
    gPool8p102_pool102_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0085 : BasePool := (.leaf ⟨((365, -2456, 9692), (9320,
    3595, 560), (-3620,
    9008, 2419)), 3, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0086 : BasePool := (.leaf ⟨((-5933, 440, -8044),
    (-3080,
    -9355, 1760), (-7444, 3520,
    5683)), 4, 2, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0087 : BasePool := (.node gPool8p102_pool102_part_0085
    gPool8p102_pool102_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0088 : BasePool := (.leaf ⟨((9541, 2900, 812), (-1412,
    1925, 9716), (2660, -9380,
    2245)), 4, 3, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0089 : BasePool := (.leaf ⟨((1235, -4052, 9064), (980,
    9139, 3952), (-9880, 400, 1525)),
    4, 5, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0090 : BasePool := (.node gPool8p102_pool102_part_0088
    gPool8p102_pool102_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0091 : BasePool := (.node gPool8p102_pool102_part_0087
    gPool8p102_pool102_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0092 : BasePool := (.node gPool8p102_pool102_part_0084
    gPool8p102_pool102_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0093 : BasePool := (.node gPool8p102_pool102_part_0077
    gPool8p102_pool102_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0094 : BasePool := (.leaf ⟨((2605, -7624, -5932),
    (6280,
    6005,
    -4960), (7340, -2432, 6349)), 4, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0095 : BasePool := (.leaf ⟨((-9083, -356, -4180),
    (-3244,
    6917,
    6460), (2660, 7220, -6395)), 2, 4, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0096 : BasePool := (.node gPool8p102_pool102_part_0094
    gPool8p102_pool102_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0097 : BasePool := (.leaf ⟨((-2871, -4470, -8478),
    (-9570,
    855, 2790), (-522, 8910, -4521)), 0, 2, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0098 : BasePool := (.leaf ⟨((-6349, 2900, 7168), (5332,
    -5075,
    6776), (5600, 8120, 1675)), 2, 2, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0099 : BasePool := (.node gPool8p102_pool102_part_0097
    gPool8p102_pool102_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0100 : BasePool := (.node gPool8p102_pool102_part_0096
    gPool8p102_pool102_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0101 : BasePool := (.leaf ⟨((-8315, -5524, 668), (5380,
    -7675, 3500), (-1420, 3268, 9349)), 4, 5, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0102 : BasePool := (.leaf ⟨((-3539, -4652, -8120),
    (9260,
    -2995, -2320), (-1352, -8336, 5365)), 1, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0103 : BasePool := (.node gPool8p102_pool102_part_0101
    gPool8p102_pool102_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0104 : BasePool := (.leaf ⟨((-6355, -6040, 4820),
    (2488, 4309, 8680), (-7316, 6712, -1235)), 1, 1, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0105 : BasePool := (.leaf ⟨((9845, 1760, -280), (-832,
    3149, -9460), (-1576, 9332, 3245)), 1, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0106 : BasePool := (.node gPool8p102_pool102_part_0104
    gPool8p102_pool102_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0107 : BasePool := (.node gPool8p102_pool102_part_0103
    gPool8p102_pool102_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0108 : BasePool := (.node gPool8p102_pool102_part_0100
    gPool8p102_pool102_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0109 : BasePool := (.leaf ⟨((-7301,
    -2468, -6380), (-2740, 9605, -580), (6268, 1324, -7685)), 1, 1, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0110 : BasePool := (.leaf ⟨((1723, 9820,
    -836), (-620, 955, 9940), (9836, -1660, 773)), 1, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0111 : BasePool := (.node gPool8p102_pool102_part_0109
    gPool8p102_pool102_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0112 : BasePool := (.leaf ⟨((7405, -5240,
    -4220), (-6728, -5771, -4640), (-4, 6272, -7795)), 1, 4, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0113 : BasePool := (.leaf ⟨((-5995, -7792,
    1856), (6640, -6131, -4292), (4480, -1340, 8845)), 1, 6, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0114 : BasePool := (.node gPool8p102_pool102_part_0112
    gPool8p102_pool102_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0115 : BasePool := (.node gPool8p102_pool102_part_0111
    gPool8p102_pool102_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0116 : BasePool := (.leaf ⟨((-8243, 4480, 3476),
    (-1280,
    -7445, 6560), (5524, 4960, 6707)), 2, 2, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0117 : BasePool := (.leaf ⟨((-5771, -5240, 6272),
    (-6728,
    7405, -4), (-4640, -4220, -7795)), 2, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0118 : BasePool := (.node gPool8p102_pool102_part_0116
    gPool8p102_pool102_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0119 : BasePool := (.leaf ⟨((-5365, -2320, -8120),
    (-8336,
    2995, 4652), (1352, 9260, -3539)), 2, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0120 : BasePool := (.leaf ⟨((-7693, 2000, 6076), (6160,
    -245, 7880), (1724, 9800, -1043)), 2, 2, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0121 : BasePool := (.node gPool8p102_pool102_part_0119
    gPool8p102_pool102_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0122 : BasePool := (.node gPool8p102_pool102_part_0118
    gPool8p102_pool102_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0123 : BasePool := (.node gPool8p102_pool102_part_0115
    gPool8p102_pool102_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0124 : BasePool := (.node gPool8p102_pool102_part_0108
    gPool8p102_pool102_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0125 : BasePool := (.node gPool8p102_pool102_part_0093
    gPool8p102_pool102_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0126 : BasePool := (.node gPool8p102_pool102_part_0062
    gPool8p102_pool102_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0127 : BasePool := (.leaf ⟨((5741, 6920, -4388), (3112,
    3115, 8984),
    (7580, -6520, -365)), 2, 3, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0128 : BasePool := (.leaf ⟨((-8051, 3268, -4960),
    (-4420,
    2285, 8680),
    (3968, 9176, -395)), 2, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0129 : BasePool := (.node gPool8p102_pool102_part_0127
    gPool8p102_pool102_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0130 : BasePool := (.leaf ⟨((-1141, -3112, -9440),
    (-9880,
    -685, 1420),
    (-1088, 9484, -2995)), 2, 4, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0131 : BasePool := (.leaf ⟨((-7885, 980, -6080),
    (-5972,
    -3629, 7160),
    (-1504, 9272, 3445)), 2, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0132 : BasePool := (.node gPool8p102_pool102_part_0130
    gPool8p102_pool102_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0133 : BasePool := (.node gPool8p102_pool102_part_0129
    gPool8p102_pool102_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0134 : BasePool := (.leaf ⟨((-9325, -2776, 2332),
    (-1880,
    9205, 3440), (-3100, 2768, -9101)), 2, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0135 : BasePool := (.leaf ⟨((9715, -2204, -928), (1180,
    7795,
    -6160), (2080, 5872, 7829)), 2, 6, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0136 : BasePool := (.node gPool8p102_pool102_part_0134
    gPool8p102_pool102_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0137 : BasePool := (.leaf ⟨((1235, 7316, 6712), (4820,
    -6355,
    6040), (8680, 2488, -4309)), 2, 6, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0138 : BasePool := (.leaf ⟨((-5771, 4640, -6728),
    (-6272,
    -7795, 4),
    (-5240, 4220, 7405)), 3, 2, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0139 : BasePool := (.node gPool8p102_pool102_part_0137
    gPool8p102_pool102_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0140 : BasePool := (.node gPool8p102_pool102_part_0136
    gPool8p102_pool102_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0141 : BasePool := (.node gPool8p102_pool102_part_0133
    gPool8p102_pool102_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0142 : BasePool := (.leaf ⟨((4309, -6040, 6712),
    (-2488, 6355, 7316), (-8680, -4820, 1235)), 3, 2, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0143 : BasePool := (.leaf ⟨((5485, 3080, 7780),
    (-3256, 9355, -1408), (-7708, -1760, 6131)), 3, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0144 : BasePool := (.node gPool8p102_pool102_part_0142
    gPool8p102_pool102_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0145 : BasePool := (.leaf ⟨((-9595, -980,
    2660), (-196, 9595, 2828), (-2828, 2660, -9221)), 3, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0146 : BasePool := (.leaf ⟨((-7819, -5240, 3392),
    (4792, -1555, 8644), (-4000, 8380, 3725)), 3, 3, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0147 : BasePool := (.node gPool8p102_pool102_part_0145
    gPool8p102_pool102_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0148 : BasePool := (.node gPool8p102_pool102_part_0144
    gPool8p102_pool102_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0149 : BasePool := (.leaf ⟨((-7829,
    -1120, -6128), (-3872, -6835, 6196), (-4880, 7220, 4915)), 3, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0150 : BasePool := (.leaf ⟨((3539,
    6040, 7148), (-9352, 2005, 2936), (340, -7720, 6355)), 3, 3, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0151 : BasePool := (.node gPool8p102_pool102_part_0149
    gPool8p102_pool102_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0152 : BasePool := (.leaf ⟨((7795,
    6140, -1280), (-6268, 7699, -1240), (224, 1768, 9845)), 3, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0153 : BasePool := (.leaf ⟨((755, -1520,
    9860), (6800, -7157, -1624), (7300, 6824, 493)), 3, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0154 : BasePool := (.node gPool8p102_pool102_part_0152
    gPool8p102_pool102_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0155 : BasePool := (.node gPool8p102_pool102_part_0151
    gPool8p102_pool102_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0156 : BasePool := (.node gPool8p102_pool102_part_0148
    gPool8p102_pool102_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0157 : BasePool := (.node gPool8p102_pool102_part_0141
    gPool8p102_pool102_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0158 : BasePool := (.leaf ⟨((-6805, -1760, -7120),
    (1760,
    9037, -3916), (7120, -3916, -5837)), 3, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0159 : BasePool := (.leaf ⟨((4997, 5380, 6796), (4820,
    4795, -7340), (-7204, 6940, -197)), 4, 2, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0160 : BasePool := (.node gPool8p102_pool102_part_0158
    gPool8p102_pool102_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0161 : BasePool := (.leaf ⟨((2059, -2320, 9512),
    (-1712,
    9485, 2684), (-9640, -2180, 1555)), 4, 2, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0162 : BasePool := (.leaf ⟨((-5419, -200, -8408),
    (-7192,
    -5075, 4756), (-4360, 8620, 2605)), 4, 3, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0163 : BasePool := (.node gPool8p102_pool102_part_0161
    gPool8p102_pool102_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0164 : BasePool := (.node gPool8p102_pool102_part_0160
    gPool8p102_pool102_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0165 : BasePool := (.leaf ⟨((-2605, -8408, 4756),
    (4360,
    -5419, -7192), (8620, 200, 5075)), 4, 5,
    6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0166 : BasePool := (.leaf ⟨((8525, 4756, -2192), (620,
    -5075, -8600), (-5200, 7192, -4619)), 4, 5, 18,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0167 : BasePool := (.node gPool8p102_pool102_part_0165
    gPool8p102_pool102_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0168 : BasePool := (.leaf ⟨((-2995, -8240, -4820),
    (6800,
    -5387, 4984), (-6700, -1784, 7213)), 4, 5,
    18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0169 : BasePool := (.leaf ⟨((7085, 6388, 3016), (5620,
    -2509, -7888), (-4280, 7280, -5365)), 4, 6, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0170 : BasePool := (.node gPool8p102_pool102_part_0168
    gPool8p102_pool102_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0171 : BasePool := (.node gPool8p102_pool102_part_0167
    gPool8p102_pool102_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0172 : BasePool := (.node gPool8p102_pool102_part_0164
    gPool8p102_pool102_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0173 : BasePool := (.leaf ⟨((7301, -532, -6820), (5180,
    -6085, 6020), (-4468, -7924,
    -4165)), 1, 1, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0174 : BasePool := (.leaf ⟨((-5965, 6380, 4880), (7148,
    6989, -400), (-3664, 3248,
    -8725)), 1, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0175 : BasePool := (.node gPool8p102_pool102_part_0173
    gPool8p102_pool102_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0176 : BasePool := (.leaf ⟨((-1019, 9892, 1100), (9940,
    955, 620), (508, 1156,
    -9925)), 2, 4, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0177 : BasePool := (.leaf ⟨((-5779, -2072, -7900),
    (7960,
    -3595, -4880), (-1828, -9104,
    3725)), 3, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0178 : BasePool := (.node gPool8p102_pool102_part_0176
    gPool8p102_pool102_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0179 : BasePool := (.node gPool8p102_pool102_part_0175
    gPool8p102_pool102_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0180 : BasePool := (.leaf ⟨((3563, -6416, -6800),
    (2384,
    -6413, 7300),
    (-9040, -4220, -755)), 4, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0181 : BasePool := (.leaf ⟨((2885, -4388, -8516), (-20,
    8891, -4588), (9580,
    1340, 2555)), 4, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0182 : BasePool := (.node gPool8p102_pool102_part_0180
    gPool8p102_pool102_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0183 : BasePool := (.leaf ⟨((9925, -508, -1156),
    (-1100,
    1019, -9892), (620,
    9940, 955)), 4, 6, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0184 : BasePool := (.leaf ⟨((-5485, 3080, 7780),
    (-6488,
    4309, -6280), (-5284, -8488,
    -365)), 2, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0185 : BasePool := (.node gPool8p102_pool102_part_0183
    gPool8p102_pool102_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0186 : BasePool := (.node gPool8p102_pool102_part_0182
    gPool8p102_pool102_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0187 : BasePool := (.node gPool8p102_pool102_part_0179
    gPool8p102_pool102_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0188 : BasePool := (.node gPool8p102_pool102_part_0172
    gPool8p102_pool102_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0189 : BasePool := (.node gPool8p102_pool102_part_0157
    gPool8p102_pool102_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0190 : BasePool := (.leaf ⟨((2125, -6700, 7120),
    (9772, 1229, -1760), (304, 7328, 6805)), 3, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0191 : BasePool := (.leaf ⟨((6355, 2936, -7148),
    (-7720,
    2005, -6040), (-340, 9352, 3539)), 3, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0192 : BasePool := (.node gPool8p102_pool102_part_0190
    gPool8p102_pool102_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0193 : BasePool := (.leaf ⟨((-6131, 1340, -7792),
    (-4292, -8845, 1856), (-6640, 4480, 5995)), 4, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0194 : BasePool := (.leaf ⟨((-6085, 5180, 6020),
    (-532, 7301, -6820), (-7924, -4468, -4165)), 1, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0195 : BasePool := (.node gPool8p102_pool102_part_0193
    gPool8p102_pool102_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0196 : BasePool := (.node gPool8p102_pool102_part_0192
    gPool8p102_pool102_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0197 : BasePool := (.leaf ⟨((8045,
    -1064, 5852), (5320, -3115, -7880), (2660, 9448, -1939)), 3, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0198 : BasePool := (.leaf ⟨((-5683,
    -8044, -1760), (-7444, 5933, -3080), (3520, -440, -9355)), 2, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0199 : BasePool := (.node gPool8p102_pool102_part_0197
    gPool8p102_pool102_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0200 : BasePool := (.leaf ⟨((-9395, 640, 3380), (2048,
    8939, 4000), (-2764, 4448, -8525)), 2, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0201 : BasePool := (.leaf ⟨((-1525, -8600, 4880),
    (-6248,
    -2989, -7220), (7664, -4148, -4915)), 3, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0202 : BasePool := (.node gPool8p102_pool102_part_0200
    gPool8p102_pool102_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0203 : BasePool := (.node gPool8p102_pool102_part_0199
    gPool8p102_pool102_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0204 : BasePool := (.node gPool8p102_pool102_part_0196
    gPool8p102_pool102_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0205 : BasePool := (.leaf ⟨((-2583, -6090, 7506),
    (9006,
    1305, 4158), (-3510, 7830, 5145)), 0, 2,
    10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0206 : BasePool := (.leaf ⟨((7885, 5680, -2380),
    (-2864,
    6805, 6752), (5452, -4640, 6989)), 2, 3, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0207 : BasePool := (.node gPool8p102_pool102_part_0205
    gPool8p102_pool102_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0208 : BasePool := (.leaf ⟨((5165, -748, 8536), (6380,
    6989, -3248), (-5720, 7120, 4085)), 2, 5, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0209 : BasePool := (.leaf ⟨((8845, -4540, 1120), (4292,
    6931, -5800), (1856, 5608, 8075)), 3, 1, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0210 : BasePool := (.node gPool8p102_pool102_part_0208
    gPool8p102_pool102_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0211 : BasePool := (.node gPool8p102_pool102_part_0207
    gPool8p102_pool102_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0212 : BasePool := (.leaf ⟨((-6061, 7960, -52), (-2552,
    -2005, -9464), (-7540, -5720, 3245)), 3, 3,
    10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0213 : BasePool := (.leaf ⟨((6835, -6448, 3436), (7280,
    5611, -3952), (620, 5200, 8525)), 3, 5, 22,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0214 : BasePool := (.node gPool8p102_pool102_part_0212
    gPool8p102_pool102_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0215 : BasePool := (.leaf ⟨((-4805, 8660, -1420),
    (-8540,
    -4987, -1516), (-2020, 484, 9787)), 4, 5,
    20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0216 : BasePool := (.leaf ⟨((4595, -8380, -2960),
    (8260,
    2797, 4904), (-3280, -4696, 8203)), 2, 6, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0217 : BasePool := (.node gPool8p102_pool102_part_0215
    gPool8p102_pool102_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0218 : BasePool := (.node gPool8p102_pool102_part_0214
    gPool8p102_pool102_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0219 : BasePool := (.node gPool8p102_pool102_part_0211
    gPool8p102_pool102_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0220 : BasePool := (.node gPool8p102_pool102_part_0204
    gPool8p102_pool102_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0221 : BasePool := (.leaf ⟨((4883, -2180, 8456), (8380,
    -1555, -5240),
    (2456, 9640, 1067)), 3, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0222 : BasePool := (.leaf ⟨((9605, 2020, 1940), (1940,
    -9797, 596), (2020,
    -196, -9797)), 3, 6, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0223 : BasePool := (.node gPool8p102_pool102_part_0221
    gPool8p102_pool102_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0224 : BasePool := (.leaf ⟨((-1421, 4960, 8572), (-928,
    8555, -5104),
    (-9860, -1520, -755)), 1, 2, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0225 : BasePool := (.leaf ⟨((-8845, 4388, -1616),
    (4060,
    5491, -7312),
    (-2320, -7120, -6635)), 2, 5, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0226 : BasePool := (.node gPool8p102_pool102_part_0224
    gPool8p102_pool102_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0227 : BasePool := (.node gPool8p102_pool102_part_0223
    gPool8p102_pool102_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0228 : BasePool := (.leaf ⟨((-9395, -20, 3440), (2540,
    6707, 6976), (-2320, 7424, -6293)), 2, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0229 : BasePool := (.leaf ⟨((2827, -8264, 4880),
    (-7736,
    -4973, -3940), (5680, -2660, -7795)), 2, 1, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0230 : BasePool := (.node gPool8p102_pool102_part_0228
    gPool8p102_pool102_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0231 : BasePool := (.leaf ⟨((8693, 2320, 4376),
    (-3760, 8845, 2780), (-3224, -4060, 8557)), 3, 3, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0232 : BasePool := (.leaf ⟨((3643, 4676, -8060), (6476,
    -7493, -1420), (-6700, -4700, -5755)), 3, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0233 : BasePool := (.node gPool8p102_pool102_part_0231
    gPool8p102_pool102_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0234 : BasePool := (.node gPool8p102_pool102_part_0230
    gPool8p102_pool102_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0235 : BasePool := (.node gPool8p102_pool102_part_0227
    gPool8p102_pool102_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0236 : BasePool := (.leaf ⟨((-7445,
    -1280, -6560), (-6016, -2995, 7412), (-2912, 9460, 1459)), 1, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0237 : BasePool := (.leaf ⟨((-7085,
    6796, -1928), (1420, 4045, 9040), (6920, 6128, -3829)), 1, 6, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0238 : BasePool := (.node gPool8p102_pool102_part_0236
    gPool8p102_pool102_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0239 : BasePool := (.leaf ⟨((6355,
    -7316, 2488), (4820, 1235, -8680), (6040, 6712, 4309)), 1, 6, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0240 : BasePool := (.leaf ⟨((-6413, 7300,
    2384), (4220, 755, 9040), (6416, 6800, -3563)), 2, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0241 : BasePool := (.node gPool8p102_pool102_part_0239
    gPool8p102_pool102_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0242 : BasePool := (.node gPool8p102_pool102_part_0238
    gPool8p102_pool102_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0243 : BasePool := (.leaf ⟨((-9139,
    -4052, -400), (980, -1235, -9880), (3952, -9064, 1525)), 3, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0244 : BasePool := (.leaf ⟨((9275, -620,
    -3700), (3644, 3835, 8492), (892, -9220, 3781)), 3, 2, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0245 : BasePool := (.node gPool8p102_pool102_part_0243
    gPool8p102_pool102_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0246 : BasePool := (.leaf ⟨((2939, 6460,
    7052), (-8852, -955, 4564), (3620, -7580, 5435)), 3, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0247 : BasePool := (.leaf ⟨((-8747, -3304,
    -3560), (2696, 2797, -9220), (4040, -9020, -1555)), 3, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0248 : BasePool := (.node gPool8p102_pool102_part_0246
    gPool8p102_pool102_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0249 : BasePool := (.node gPool8p102_pool102_part_0245
    gPool8p102_pool102_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0250 : BasePool := (.node gPool8p102_pool102_part_0242
    gPool8p102_pool102_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0251 : BasePool := (.node gPool8p102_pool102_part_0235
    gPool8p102_pool102_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0252 : BasePool := (.node gPool8p102_pool102_part_0220
    gPool8p102_pool102_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0253 : BasePool := (.node gPool8p102_pool102_part_0189
    gPool8p102_pool102_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0254 : BasePool := (.node gPool8p102_pool102_part_0126
    gPool8p102_pool102_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0255 : BasePool := (.leaf ⟨((-6061, 2552, -7540),
    (7960,
    2005, -5720), (52, -9464,
    -3245)), 1, 1, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0256 : BasePool := (.leaf ⟨((-3341, 4060, 8512),
    (-7588,
    4205, -4984), (-5600, -8120,
    1675)), 1, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0257 : BasePool := (.node gPool8p102_pool102_part_0255
    gPool8p102_pool102_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0258 : BasePool := (.leaf ⟨((-2989, 7220, 6248),
    (-4148,
    4915, -7664), (-8600,
    -4880, 1525)), 1, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0259 : BasePool := (.leaf ⟨((-9101, 3100, -2768),
    (-2332,
    -9325, -2776), (-3440,
    -1880, 9205)), 1, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0260 : BasePool := (.node gPool8p102_pool102_part_0258
    gPool8p102_pool102_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0261 : BasePool := (.node gPool8p102_pool102_part_0257
    gPool8p102_pool102_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0262 : BasePool := (.leaf ⟨((6917, -6460, -3244),
    (7220,
    6395,
    2660), (356, -4180, 9083)), 1, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0263 : BasePool := (.leaf ⟨((3947, -8896, -2320),
    (8704,
    2803, 4060),
    (-2960, -3620, 8845)), 1, 4, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0264 : BasePool := (.node gPool8p102_pool102_part_0262
    gPool8p102_pool102_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0265 : BasePool := (.leaf ⟨((6131, 4292, -6640),
    (-1340,
    8845,
    4480), (7792, -1856, 5995)), 1, 4, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0266 : BasePool := (.leaf ⟨((-4843, -2176, 8480),
    (-7424,
    6157,
    -2660), (-4640, -7580, -4595)), 1, 4, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0267 : BasePool := (.node gPool8p102_pool102_part_0265
    gPool8p102_pool102_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0268 : BasePool := (.node gPool8p102_pool102_part_0264
    gPool8p102_pool102_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0269 : BasePool := (.node gPool8p102_pool102_part_0261
    gPool8p102_pool102_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0270 : BasePool := (.leaf ⟨((2555, -9580,
    1340), (2020, -827, -9764), (9460, 2764, 1723)), 1, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0271 : BasePool := (.leaf ⟨((-9395, -20, -3440),
    (2540, 6707, -6976), (2320, -7424, -6293)), 1, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0272 : BasePool := (.node gPool8p102_pool102_part_0270
    gPool8p102_pool102_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0273 : BasePool := (.leaf ⟨((371, 8228, 5680),
    (-7900, 3725, -4880), (-6128, -4304, 6635)), 2, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0274 : BasePool := (.leaf ⟨((6139, 52, -7900), (-4420,
    8315, -3380), (6548, 5564, 5125)), 2, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0275 : BasePool := (.node gPool8p102_pool102_part_0273
    gPool8p102_pool102_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0276 : BasePool := (.node gPool8p102_pool102_part_0272
    gPool8p102_pool102_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0277 : BasePool := (.leaf ⟨((7157, 1520, -6824),
    (-6800, -755, -7300), (-1624, 9860, 493)), 2, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0278 : BasePool := (.leaf ⟨((-2387, 9460, 2216),
    (-3700, -2995, 8800), (8984, 1280, 4213)), 2, 3, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0279 : BasePool := (.node gPool8p102_pool102_part_0277
    gPool8p102_pool102_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0280 : BasePool := (.leaf ⟨((8053, -3704, 4640),
    (-3896, -9197, -580), (4480, -1340, -8845)), 2, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0281 : BasePool := (.leaf ⟨((-8051, -3268, 4960),
    (4420, 2285, 8680), (-3968, 9176, -395)), 3, 1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0282 : BasePool := (.node gPool8p102_pool102_part_0280
    gPool8p102_pool102_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0283 : BasePool := (.node gPool8p102_pool102_part_0279
    gPool8p102_pool102_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0284 : BasePool := (.node gPool8p102_pool102_part_0276
    gPool8p102_pool102_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0285 : BasePool := (.node gPool8p102_pool102_part_0269
    gPool8p102_pool102_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0286 : BasePool := (.leaf ⟨((6931, -5800, -4292),
    (5608,
    8075, -1856), (4540, -1120, 8845)), 3, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0287 : BasePool := (.leaf ⟨((3451, -4060, -8468),
    (-8468,
    2555, -4676), (4060, 8780, -2555)), 3, 3, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0288 : BasePool := (.node gPool8p102_pool102_part_0286
    gPool8p102_pool102_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0289 : BasePool := (.leaf ⟨((9589, -2752, 760), (1760,
    7795, 6020), (-2248, -5636, 7955)), 3, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0290 : BasePool := (.leaf ⟨((8555, -1760, 4880), (4640,
    -1613, -8716), (2320, 9716, -563)), 3, 6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0291 : BasePool := (.node gPool8p102_pool102_part_0289
    gPool8p102_pool102_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0292 : BasePool := (.node gPool8p102_pool102_part_0288
    gPool8p102_pool102_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0293 : BasePool := (.leaf ⟨((4781, -392, -8780),
    (-7880,
    4235, -4480), (3892, 9056, 1715)), 4, 1, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0294 : BasePool := (.leaf ⟨((-9325, -200, -3620),
    (3608,
    469, -9320), (356, -9992, -365)), 4, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0295 : BasePool := (.node gPool8p102_pool102_part_0293
    gPool8p102_pool102_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0296 : BasePool := (.leaf ⟨((9107, 4060, -824), (2660,
    -4205, 8680), (3176, -8120, -4907)), 4, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0297 : BasePool := (.leaf ⟨((-7027, -164, 7120),
    (-6236,
    4973, -6040), (-3440, -8680, -3595)), 4, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0298 : BasePool := (.node gPool8p102_pool102_part_0296
    gPool8p102_pool102_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0299 : BasePool := (.node gPool8p102_pool102_part_0295
    gPool8p102_pool102_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0300 : BasePool := (.node gPool8p102_pool102_part_0292
    gPool8p102_pool102_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0301 : BasePool := (.leaf ⟨((4613, 5684, 6820), (1316,
    7163, -6860), (-8780, 4060, 2555)), 2, 1, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0302 : BasePool := (.leaf ⟨((6917, -3244, 6460), (-356,
    -9083, -4180), (7220, 2660, -6395)), 2, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0303 : BasePool := (.node gPool8p102_pool102_part_0301
    gPool8p102_pool102_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0304 : BasePool := (.leaf ⟨((-4085, 7120, 5720),
    (-3248,
    -6989, 6380), (8536, 748, 5165)), 2, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0305 : BasePool := (.leaf ⟨((-5419, -7192, 4360),
    (-200,
    -5075, -8620), (8408, -4756, 2605)), 2, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0306 : BasePool := (.node gPool8p102_pool102_part_0304
    gPool8p102_pool102_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0307 : BasePool := (.node gPool8p102_pool102_part_0303
    gPool8p102_pool102_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0308 : BasePool := (.leaf ⟨((6355, 340, -7720), (7148,
    3539, 6040), (2936, -9352, 2005)), 2, 1, 16,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0309 : BasePool := (.leaf ⟨((-6443, -1624, -7480),
    (7624,
    -493, -6460), (680, -9860, 1555)), 4, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0310 : BasePool := (.node gPool8p102_pool102_part_0308
    gPool8p102_pool102_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0311 : BasePool := (.leaf ⟨((-1019, -1100, -9892),
    (-508,
    -9925, 1156), (-9940, 620, 955)), 2, 2, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0312 : BasePool := (.leaf ⟨((-3205, -3940, 8620),
    (-2092,
    -8581, -4700), (9244, -3308, 1925)), 2, 1, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0313 : BasePool := (.node gPool8p102_pool102_part_0311
    gPool8p102_pool102_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0314 : BasePool := (.node gPool8p102_pool102_part_0310
    gPool8p102_pool102_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0315 : BasePool := (.node gPool8p102_pool102_part_0307
    gPool8p102_pool102_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0316 : BasePool := (.node gPool8p102_pool102_part_0300
    gPool8p102_pool102_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0317 : BasePool := (.node gPool8p102_pool102_part_0285
    gPool8p102_pool102_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0318 : BasePool := (.leaf ⟨((-3277, 8236, -4640),
    (8236,
    77, -5680), (-4640,
    -5680, -6805)), 4, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0319 : BasePool := (.leaf ⟨((-629, 5272, -8480), (3160,
    -7955, -5180), (-9472,
    -3004, -1165)), 1, 4, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0320 : BasePool := (.node gPool8p102_pool102_part_0318
    gPool8p102_pool102_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0321 : BasePool := (.leaf ⟨((7987, 2000, -5684),
    (-5840,
    245, -8120),
    (-1484, 9800, 1363)), 3, 2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0322 : BasePool := (.leaf ⟨((3245, 8840, -3380), (8008,
    -4469, -4000),
    (-5044, -1408, -8525)), 2, 4, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0323 : BasePool := (.node gPool8p102_pool102_part_0321
    gPool8p102_pool102_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0324 : BasePool := (.node gPool8p102_pool102_part_0320
    gPool8p102_pool102_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0325 : BasePool := (.leaf ⟨((5435, 8380, -580), (7444,
    -5125, -4292), (-3892, 1900, -9019)), 3, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0326 : BasePool := (.leaf ⟨((1267, -6080, 7844), (8480,
    -3445,
    -4040), (5156, 7160, 4717)), 2, 3, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0327 : BasePool := (.node gPool8p102_pool102_part_0325
    gPool8p102_pool102_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0328 : BasePool := (.leaf ⟨((1901, 668, 9800), (-9820,
    365,
    1880), (-232, -9976, 725)), 1, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0329 : BasePool := (.leaf ⟨((-5587, 8084, 1880),
    (-8084,
    -4787, -3440),
    (-1880, -3440, 9205)), 1, 1, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0330 : BasePool := (.node gPool8p102_pool102_part_0328
    gPool8p102_pool102_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0331 : BasePool := (.node gPool8p102_pool102_part_0327
    gPool8p102_pool102_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0332 : BasePool := (.node gPool8p102_pool102_part_0324
    gPool8p102_pool102_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0333 : BasePool := (.leaf ⟨((-9715, 1280, -2020),
    (-1856, -9365, 2992), (-1508, 3280, 9331)), 1, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0334 : BasePool := (.leaf ⟨((4717, 1180, 8744), (5020,
    7795, -3760), (-7256, 6160, 3083)), 2, 3, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0335 : BasePool := (.node gPool8p102_pool102_part_0333
    gPool8p102_pool102_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0336 : BasePool := (.leaf ⟨((-7099, -3100, -6332),
    (2068, 7675, -6076), (6740, -5620, -4805)), 2, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0337 : BasePool := (.leaf ⟨((3277, -2764, 9040), (9164,
    3277, -2320), (-2320, 9040, 3605)), 3, 1, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0338 : BasePool := (.node gPool8p102_pool102_part_0336
    gPool8p102_pool102_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0339 : BasePool := (.node gPool8p102_pool102_part_0335
    gPool8p102_pool102_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0340 : BasePool := (.leaf ⟨((-5485, 2020,
    8120), (2204, 9715, -928), (-8072, 1280, -5771)), 3, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0341 : BasePool := (.leaf ⟨((4147, -8980, 1504),
    (-6380, -4045, -6560), (6496, 1760, -7403)), 3, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0342 : BasePool := (.node gPool8p102_pool102_part_0340
    gPool8p102_pool102_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0343 : BasePool := (.leaf ⟨((-3667, -6644,
    -6520), (8756, -83, -4840), (3160, -7480, 5845)), 3, 4, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0344 : BasePool := (.leaf ⟨((-2995, -8240, 4820),
    (6800, -5387, -4984), (6700, 1784, 7213)), 3, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0345 : BasePool := (.node gPool8p102_pool102_part_0343
    gPool8p102_pool102_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0346 : BasePool := (.node gPool8p102_pool102_part_0342
    gPool8p102_pool102_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0347 : BasePool := (.node gPool8p102_pool102_part_0339
    gPool8p102_pool102_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0348 : BasePool := (.node gPool8p102_pool102_part_0332
    gPool8p102_pool102_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0349 : BasePool := (.leaf ⟨((-4987, -1516, 8540),
    (-484,
    -9787, -2020), (8660, -1420, 4805)), 1, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0350 : BasePool := (.leaf ⟨((-9997, -304, 260), (-304,
    1547, -9880), (260, -9880, -1555)), 1, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0351 : BasePool := (.node gPool8p102_pool102_part_0349
    gPool8p102_pool102_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0352 : BasePool := (.leaf ⟨((5125, 7444, -4292), (8380,
    -5435, 580), (-1900, -3892, -9019)), 1, 6, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0353 : BasePool := (.leaf ⟨((9589, 2752, -760), (-1760,
    7795, 6020), (2248, -5636, 7955)), 2, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0354 : BasePool := (.node gPool8p102_pool102_part_0352
    gPool8p102_pool102_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0355 : BasePool := (.node gPool8p102_pool102_part_0351
    gPool8p102_pool102_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0356 : BasePool := (.leaf ⟨((-5491, -4060, 7312),
    (-4388,
    8845, 1616), (-7120, -2320, -6635)), 2, 2, 4,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0357 : BasePool := (.leaf ⟨((-9541, 2660, -1412),
    (-812,
    2245, 9716), (2900, 9380, -1925)), 2, 3, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0358 : BasePool := (.node gPool8p102_pool102_part_0356
    gPool8p102_pool102_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0359 : BasePool := (.leaf ⟨((-6125, -7880, -700),
    (-7784,
    5845, 2312), (-1412, 1960, -9709)), 2, 3, 5,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0360 : BasePool := (.leaf ⟨((5485, 3256, -7708), (3080,
    -9355, -1760), (-7780, -1408, -6131)), 2, 6, 17,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0361 : BasePool := (.node gPool8p102_pool102_part_0359
    gPool8p102_pool102_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0362 : BasePool := (.node gPool8p102_pool102_part_0358
    gPool8p102_pool102_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0363 : BasePool := (.node gPool8p102_pool102_part_0355
    gPool8p102_pool102_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0364 : BasePool := (.leaf ⟨((9275, 3700, 620), (892,
    -3781, 9220), (3644, -8492,
    -3835)), 3, 4, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0365 : BasePool := (.leaf ⟨((-9989, 452, 340), (-340,
    -9605, 2780), (452, 2764, 9605)), 3,
    4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0366 : BasePool := (.node gPool8p102_pool102_part_0364
    gPool8p102_pool102_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0367 : BasePool := (.leaf ⟨((-3973, -9164, 580),
    (-8764,
    3973, 2740), (-2740, 580, -9605)),
    4, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0368 : BasePool := (.leaf ⟨((-6413, 6416, 4220), (2384,
    -3563, 9040), (7300, 6800, 755)), 4, 1, 21,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0369 : BasePool := (.node gPool8p102_pool102_part_0367
    gPool8p102_pool102_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0370 : BasePool := (.node gPool8p102_pool102_part_0366
    gPool8p102_pool102_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0371 : BasePool := (.leaf ⟨((-7493, -6124, 2540),
    (6524,
    -7493, 1180), (1180, 2540, 9605)),
    4, 1, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0372 : BasePool := (.leaf ⟨((2477, 3160, -9164),
    (-3160,
    9205, 2320), (9164, 2320, 3277)), 4, 2,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0373 : BasePool := (.node gPool8p102_pool102_part_0371
    gPool8p102_pool102_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0374 : BasePool := (.leaf ⟨((-8645, 1460, 4820),
    (-3748,
    -8261, -4220), (3364, -5452, 7685)), 4,
    4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0375 : BasePool := (.leaf ⟨((9019, 1508, -4060), (2540,
    5755, 7780), (3508, -8044, 4805)), 4, 4, 14,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0376 : BasePool := (.node gPool8p102_pool102_part_0374
    gPool8p102_pool102_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0377 : BasePool := (.node gPool8p102_pool102_part_0373
    gPool8p102_pool102_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0378 : BasePool := (.node gPool8p102_pool102_part_0370
    gPool8p102_pool102_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0379 : BasePool := (.node gPool8p102_pool102_part_0363
    gPool8p102_pool102_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0380 : BasePool := (.node gPool8p102_pool102_part_0348
    gPool8p102_pool102_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0381 : BasePool := (.node gPool8p102_pool102_part_0317
    gPool8p102_pool102_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0382 : BasePool := (.leaf ⟨((-5485, -8072, -2204),
    (8120,
    -5771, 928), (-2020, -1280, 9715)), 4, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0383 : BasePool := (.leaf ⟨((-3461, -7748, 5300),
    (-7340,
    5755,
    3620), (-5852, -2636, -7675)), 2, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0384 : BasePool := (.node gPool8p102_pool102_part_0382
    gPool8p102_pool102_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0385 : BasePool := (.leaf ⟨((8275, 3112, 4684), (200,
    -8491,
    5288), (5620, -4280, -7085)), 1, 6, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0386 : BasePool := (.leaf ⟨((-7099, -6332, 3100),
    (6740,
    -4805,
    5620), (-2068, 6076, 7675)), 4, 1, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0387 : BasePool := (.node gPool8p102_pool102_part_0385
    gPool8p102_pool102_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0388 : BasePool := (.node gPool8p102_pool102_part_0384
    gPool8p102_pool102_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0389 : BasePool := (.leaf ⟨((3955, -6160, 6820),
    (-8272, -5621, -280), (4004, -5528, -7315)), 3, 1, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0390 : BasePool := (.leaf ⟨((245, -7880, 6160), (824,
    -6125, -7868), (9968, 700, 499)), 4, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0391 : BasePool := (.node gPool8p102_pool102_part_0389
    gPool8p102_pool102_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0392 : BasePool := (.leaf ⟨((-4907, -8120, 3176),
    (-8680, 4205, -2660), (824, -4060, -9107)), 2, 3, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0393 : BasePool := (.leaf ⟨((-1595, 9860, -580), (8492,
    1669, 5020), (5044, 308, -8635)), 4, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0394 : BasePool := (.node gPool8p102_pool102_part_0392
    gPool8p102_pool102_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0395 : BasePool := (.node gPool8p102_pool102_part_0391
    gPool8p102_pool102_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0396 : BasePool := (.node gPool8p102_pool102_part_0388
    gPool8p102_pool102_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0397 : BasePool := (.leaf ⟨((5845, -1960,
    7880), (-2312, -9709, -700), (7784, -1412, -6125)), 4, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0398 : BasePool := (.leaf ⟨((-9659, 1420, 2188),
    (2012, -1285, 9716), (1660, 9820, 955)), 1, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0399 : BasePool := (.node gPool8p102_pool102_part_0397
    gPool8p102_pool102_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0400 : BasePool := (.leaf ⟨((2923, -8240, 4864),
    (-9040, -4045, -1420), (3136, -3980, -8627)), 1, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0401 : BasePool := (.leaf ⟨((-9787, -2020, -484),
    (-1420, 4805, 8660), (-1516, 8540, -4987)), 1, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0402 : BasePool := (.node gPool8p102_pool102_part_0400
    gPool8p102_pool102_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0403 : BasePool := (.node gPool8p102_pool102_part_0399
    gPool8p102_pool102_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0404 : BasePool := (.leaf ⟨((-9787,
    -484, -2020), (-1516, -4987, 8540), (-1420, 8660, 4805)), 1, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0405 : BasePool := (.leaf ⟨((595, -7028,
    7096), (-4940, 5971, 6328), (-8680, -3880, -3115)), 1, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0406 : BasePool := (.node gPool8p102_pool102_part_0404
    gPool8p102_pool102_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0407 : BasePool := (.leaf ⟨((-4045,
    -1420, -9040), (-3980, -8627, 3136), (-8240, 4864, 2923)), 1, 6, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0408 : BasePool := (.leaf ⟨((-3205,
    7220, -6140), (-8324, 955, 5468), (4532, 6860, 5701)), 2, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0409 : BasePool := (.node gPool8p102_pool102_part_0407
    gPool8p102_pool102_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0410 : BasePool := (.node gPool8p102_pool102_part_0406
    gPool8p102_pool102_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0411 : BasePool := (.node gPool8p102_pool102_part_0403
    gPool8p102_pool102_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0412 : BasePool := (.node gPool8p102_pool102_part_0396
    gPool8p102_pool102_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0413 : BasePool := (.leaf ⟨((-8747, -3560, -3304),
    (-4040,
    1555, 9020), (-2696, 9220, -2797)), 2, 3, 10,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0414 : BasePool := (.leaf ⟨((3245, -5044, 8008), (3380,
    8525, 4000), (-8840, 1408, 4469)), 2, 5, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0415 : BasePool := (.node gPool8p102_pool102_part_0413
    gPool8p102_pool102_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0416 : BasePool := (.leaf ⟨((-8525, -3788, -3616),
    (-1100,
    -5459, 8312), (-5120, 7480, 4235)), 2, 6, 22,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0417 : BasePool := (.leaf ⟨((-1285, 1420, -9820),
    (-2012,
    9659, 1660), (9716, 2188, -955)), 3, 1, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0418 : BasePool := (.node gPool8p102_pool102_part_0416
    gPool8p102_pool102_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0419 : BasePool := (.node gPool8p102_pool102_part_0415
    gPool8p102_pool102_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0420 : BasePool := (.leaf ⟨((-1595, -580, -9860),
    (-8236,
    -5435, 1652), (-5452, 8380, 389)), 3, 2,
    8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0421 : BasePool := (.leaf ⟨((-7379, 620, -6728),
    (-5228,
    -6835, 5104), (-4280, 7280, 5365)), 3, 3, 21,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0422 : BasePool := (.node gPool8p102_pool102_part_0420
    gPool8p102_pool102_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0423 : BasePool := (.leaf ⟨((-7283, 4256, -5380),
    (6656,
    6283, -4040), (1660, -6520, -7405)), 4, 1,
    2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0424 : BasePool := (.leaf ⟨((9845, -1760, 280), (832,
    3149, -9460), (1576, 9332, 3245)), 4, 4, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0425 : BasePool := (.node gPool8p102_pool102_part_0423
    gPool8p102_pool102_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0426 : BasePool := (.node gPool8p102_pool102_part_0422
    gPool8p102_pool102_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0427 : BasePool := (.node gPool8p102_pool102_part_0419
    gPool8p102_pool102_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0428 : BasePool := (.leaf ⟨((4525, -8308, -3256),
    (3700,
    5069, -7792), (8120, 2320,
    5365)), 4, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0429 : BasePool := (.leaf ⟨((2699, 8968, -3520), (5320,
    -4435, -7220), (-8032, 76, -5965)),
    3, 4, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0430 : BasePool := (.node gPool8p102_pool102_part_0428
    gPool8p102_pool102_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0431 : BasePool := (.leaf ⟨((-7955, 5636, 2248),
    (-6020,
    -7795, -1760), (760, -2752,
    9589)), 3, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0432 : BasePool := (.leaf ⟨((-9101, -2768, 3100),
    (3440,
    -9205, 1880), (2332, 2776, 9325)),
    1, 1, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0433 : BasePool := (.node gPool8p102_pool102_part_0431
    gPool8p102_pool102_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0434 : BasePool := (.node gPool8p102_pool102_part_0430
    gPool8p102_pool102_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0435 : BasePool := (.leaf ⟨((-9205, 3440, 1880), (3440,
    4787, 8084), (1880, 8084,
    -5587)), 1, 6, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0436 : BasePool := (.leaf ⟨((8723, 2236, -4360), (-764,
    -8173, -5720), (-4840, 5320,
    -6955)), 3, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0437 : BasePool := (.node gPool8p102_pool102_part_0435
    gPool8p102_pool102_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0438 : BasePool := (.leaf ⟨((-7405, -2372, 6296),
    (1660,
    8429, 5128), (-6520,
    4840, -5845)), 3, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0439 : BasePool := (.leaf ⟨((-6035, -7480, 2780),
    (6248,
    -2261, 7480), (-4964, 6248,
    6035)), 4, 1, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0440 : BasePool := (.node gPool8p102_pool102_part_0438
    gPool8p102_pool102_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0441 : BasePool := (.node gPool8p102_pool102_part_0437
    gPool8p102_pool102_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0442 : BasePool := (.node gPool8p102_pool102_part_0434
    gPool8p102_pool102_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0443 : BasePool := (.node gPool8p102_pool102_part_0427
    gPool8p102_pool102_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0444 : BasePool := (.node gPool8p102_pool102_part_0412
    gPool8p102_pool102_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0445 : BasePool := (.leaf ⟨((-8555, 1520, 4960),
    (5104, 755, 8572), (928, 9860, -1421)), 3, 2, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0446 : BasePool := (.leaf ⟨((9395, -640, 3380), (2080,
    -6773, -7064), (2740, 7336, -6227)), 1, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0447 : BasePool := (.node gPool8p102_pool102_part_0445
    gPool8p102_pool102_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0448 : BasePool := (.leaf ⟨((2771, -2540, 9272),
    (-9428, -2605, 2104), (1880, -9320, -3115)), 3, 3, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0449 : BasePool := (.leaf ⟨((4165, -4156, 8092), (8780,
    4165, -2380), (-2380, 8092, 5381)), 3, 5, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0450 : BasePool := (.node gPool8p102_pool102_part_0448
    gPool8p102_pool102_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0451 : BasePool := (.node gPool8p102_pool102_part_0447
    gPool8p102_pool102_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0452 : BasePool := (.leaf ⟨((-595, 9160,
    -3980), (9880, -43, -1576), (-1460, -4024, -9043)), 4, 6, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0453 : BasePool := (.leaf ⟨((1235, 7316,
    -6712), (4820, -6355, -6040), (-8680, -2488, -4309)), 1, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0454 : BasePool := (.node gPool8p102_pool102_part_0452
    gPool8p102_pool102_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0455 : BasePool := (.leaf ⟨((9101,
    2020, -3632), (-3868, 7315, -5624), (1520, 6520, 7435)), 4, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0456 : BasePool := (.leaf ⟨((-1229, 7328,
    -6700), (1760, 6805, 7120), (9772, -304, -2125)), 4, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0457 : BasePool := (.node gPool8p102_pool102_part_0455
    gPool8p102_pool102_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0458 : BasePool := (.node gPool8p102_pool102_part_0454
    gPool8p102_pool102_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0459 : BasePool := (.node gPool8p102_pool102_part_0451
    gPool8p102_pool102_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0460 : BasePool := (.leaf ⟨((-5653, -7504, 3440),
    (-496,
    -3853, -9220), (8240, -5380, 1805)), 1, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0461 : BasePool := (.leaf ⟨((-7379, 3028, 6040), (6700,
    2125, 7120), (872, 9296, -3595)), 1, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0462 : BasePool := (.node gPool8p102_pool102_part_0460
    gPool8p102_pool102_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0463 : BasePool := (.leaf ⟨((-9485, -2180, 2320),
    (-892,
    8819, 4640), (-3056, 4192, -8555)), 1, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0464 : BasePool := (.leaf ⟨((-8467, -3256, 4220),
    (1256,
    -8917, -4360), (5180, -3160, 7955)), 1, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0465 : BasePool := (.node gPool8p102_pool102_part_0463
    gPool8p102_pool102_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0466 : BasePool := (.node gPool8p102_pool102_part_0462
    gPool8p102_pool102_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0467 : BasePool := (.leaf ⟨((8821, -872, -4640), (-680,
    -9965, 580), (-4672, -196, -8845)), 1, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0468 : BasePool := (.leaf ⟨((6379, 4480, -6272), (6272,
    1715, 7604), (4480, -8780, -1715)), 1, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0469 : BasePool := (.node gPool8p102_pool102_part_0467
    gPool8p102_pool102_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0470 : BasePool := (.leaf ⟨((-8851, 4040, -2332),
    (3832,
    3445, -8576), (-2660, -8480, -4595)), 1, 3, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0471 : BasePool := (.leaf ⟨((8813, -1060, 4616), (4700,
    755, -8800), (584, 9920, 1163)), 1, 3, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0472 : BasePool := (.node gPool8p102_pool102_part_0470
    gPool8p102_pool102_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0473 : BasePool := (.node gPool8p102_pool102_part_0469
    gPool8p102_pool102_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0474 : BasePool := (.node gPool8p102_pool102_part_0466
    gPool8p102_pool102_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0475 : BasePool := (.node gPool8p102_pool102_part_0459
    gPool8p102_pool102_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0476 : BasePool := (.leaf ⟨((8075, -4864, -3352),
    (1120,
    6835, -7220), (5800, 5452, 6061)),
    1, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0477 : BasePool := (.leaf ⟨((-6635, 7120, -2320),
    (-7312,
    -5491, 4060), (1616, 4388, 8845)), 2, 1,
    2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0478 : BasePool := (.node gPool8p102_pool102_part_0476
    gPool8p102_pool102_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0479 : BasePool := (.leaf ⟨((9019, -1508, -4060),
    (-2540,
    5755, -7780), (3508, 8044, 4805)), 2, 1,
    9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0480 : BasePool := (.leaf ⟨((8891, 4388, -1340), (20,
    2885, 9580), (4588, -8516, 2555)), 2, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0481 : BasePool := (.node gPool8p102_pool102_part_0479
    gPool8p102_pool102_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0482 : BasePool := (.node gPool8p102_pool102_part_0478
    gPool8p102_pool102_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0483 : BasePool := (.leaf ⟨((-6805, -7120, -1760),
    (7120,
    -5837, -3916), (1760, -3916, 9037)), 2,
    5, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0484 : BasePool := (.leaf ⟨((-7085, 6796, 1928), (1420,
    4045, -9040), (-6920, -6128, -3829)), 2, 5,
    12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0485 : BasePool := (.node gPool8p102_pool102_part_0483
    gPool8p102_pool102_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0486 : BasePool := (.leaf ⟨((1555, 7528, 6404), (-3560,
    -5621, 7472), (9220, -3440, 1805)), 2, 5,
    12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0487 : BasePool := (.leaf ⟨((-1675, -7168, -6776),
    (-5600,
    6349, -5332), (8120, 2900, -5075)), 2, 6, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0488 : BasePool := (.node gPool8p102_pool102_part_0486
    gPool8p102_pool102_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0489 : BasePool := (.node gPool8p102_pool102_part_0485
    gPool8p102_pool102_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0490 : BasePool := (.node gPool8p102_pool102_part_0482
    gPool8p102_pool102_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0491 : BasePool := (.leaf ⟨((7885, 4432, -4276), (5680,
    -2549, 7832), (2380, -8600,
    -4525)), 2, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0492 : BasePool := (.leaf ⟨((7157, -6824, 1520),
    (-1624,
    493, 9860), (-6800, -7300,
    -755)), 3, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0493 : BasePool := (.node gPool8p102_pool102_part_0491
    gPool8p102_pool102_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0494 : BasePool := (.leaf ⟨((6779, -2180, 7028),
    (-6028,
    3835, 7004), (-4220,
    -8980, 1285)), 3, 3, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0495 : BasePool := (.leaf ⟨((8891, -4388, 1340), (-20,
    2885, 9580), (-4588, -8516,
    2555)), 3, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0496 : BasePool := (.node gPool8p102_pool102_part_0494
    gPool8p102_pool102_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0497 : BasePool := (.node gPool8p102_pool102_part_0493
    gPool8p102_pool102_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0498 : BasePool := (.leaf ⟨((-5611, -7952, -2320),
    (-8240,
    5645, 580),
    (848, 2236, -9715)), 3, 4, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0499 : BasePool := (.leaf ⟨((-7675, 2068, -6076),
    (-3100,
    7099, 6332), (5620,
    6740, -4805)), 3, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0500 : BasePool := (.node gPool8p102_pool102_part_0498
    gPool8p102_pool102_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0501 : BasePool := (.leaf ⟨((3947, 8896, 2320), (-8704,
    2803, 4060), (2960,
    -3620, 8845)), 4, 1, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0502 : BasePool := (.leaf ⟨((-9461, 3248, 200), (2960,
    8845, -3620), (-1352, -3364,
    -9325)), 4, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0503 : BasePool := (.node gPool8p102_pool102_part_0501
    gPool8p102_pool102_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0504 : BasePool := (.node gPool8p102_pool102_part_0500
    gPool8p102_pool102_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0505 : BasePool := (.node gPool8p102_pool102_part_0497
    gPool8p102_pool102_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0506 : BasePool := (.node gPool8p102_pool102_part_0490
    gPool8p102_pool102_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0507 : BasePool := (.node gPool8p102_pool102_part_0475
    gPool8p102_pool102_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0508 : BasePool := (.node gPool8p102_pool102_part_0444
    gPool8p102_pool102_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0509 : BasePool := (.node gPool8p102_pool102_part_0381
    gPool8p102_pool102_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p102_pool102_part_0510 : BasePool := (.node gPool8p102_pool102_part_0254
    gPool8p102_pool102_part_0509)

/-- Generated certificate root. -/
noncomputable def pool102 : BasePool := gPool8p102_pool102_part_0510

theorem pool102_ok : poolValid 23 29 dirs23 dirs29 pool102 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
