/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p64 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool64` for the quad geo pool6p64 case. -/
noncomputable abbrev gPool6p64_pool64_part_0000 : BasePool := (.leaf ⟨((-3625, -4640, -5800), (-640,
    6625, -4900), (7400, -1700, -3265)), 3, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0001 : BasePool := (.leaf ⟨((-7295, 440, -3860), (3160,
    -4105,
    -6440), (-2260, -7160, 3455)), 3, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0002 : BasePool := (.node gPool6p64_pool64_part_0000
    gPool6p64_pool64_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0003 : BasePool := (.leaf ⟨((5215, 640, 6380), (-16,
    8225,
    -812), (-6412, 500, 5191)), 2, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0004 : BasePool := (.leaf ⟨((-265, 1000, -8200), (5720,
    -5897, -904),
    (-5960, -5704, -503)), 3, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0005 : BasePool := (.node gPool6p64_pool64_part_0003
    gPool6p64_pool64_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0006 : BasePool := (.node gPool6p64_pool64_part_0002
    gPool6p64_pool64_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0007 : BasePool := (.leaf ⟨((-8135, 340, -1420), (-1180,
    -6265, 5260), (-860, 5380, 6215)), 2, 0, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0008 : BasePool := (.leaf ⟨((2135, 7976, -368), (-6440,
    1495,
    -4960), (-4720, 1568, 6601)), 2, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0009 : BasePool := (.node gPool6p64_pool64_part_0007
    gPool6p64_pool64_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0010 : BasePool := (.leaf ⟨((-377, -8236, 580), (-3364,
    -377,
    -7540), (7540, -580, -3335)), 3, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0011 : BasePool := (.leaf ⟨((-2785, 7580, 1760), (-6940,
    -3265,
    3080), (3520, -440, 7465)), 1, 0, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0012 : BasePool := (.node gPool6p64_pool64_part_0010
    gPool6p64_pool64_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0013 : BasePool := (.node gPool6p64_pool64_part_0009
    gPool6p64_pool64_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0014 : BasePool := (.node gPool6p64_pool64_part_0006
    gPool6p64_pool64_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0015 : BasePool := (.leaf ⟨((3405, 5886,
    -4698), (1890, 4323, 6786), (7290, -3870, 435)), 0, 6, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0016 : BasePool := (.leaf ⟨((7735, 1760, 2320),
    (2720, -2015, -7540), (-1040, 7820, -2465)), 3, 0, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0017 : BasePool := (.node gPool6p64_pool64_part_0015
    gPool6p64_pool64_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0018 : BasePool := (.leaf ⟨((-3625, 1000,
    -7360), (-5800, 4735, 3500), (4640, 6700, -1375)), 3, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0019 : BasePool := (.leaf ⟨((55, -640, 8240),
    (-7360, 3745, 340), (-3760, -7340, -545)), 4, 0, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0020 : BasePool := (.node gPool6p64_pool64_part_0018
    gPool6p64_pool64_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0021 : BasePool := (.node gPool6p64_pool64_part_0017
    gPool6p64_pool64_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0022 : BasePool := (.leaf ⟨((6525,
    -4890, -1350), (-522, -2835, 7746), (-5046, -6030, -2547)), 0, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0023 : BasePool := (.leaf ⟨((4705,
    -5660, 3760), (-6268, -1849, 5060), (-2624, -5732, -5345)), 1, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0024 : BasePool := (.node gPool6p64_pool64_part_0022
    gPool6p64_pool64_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0025 : BasePool := (.leaf ⟨((1271, 7928, -1960), (8120,
    -1015, 1160), (872, -2104, -7945)), 1, 1, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0026 : BasePool := (.leaf ⟨((7871, -328, -2500), (680,
    -7615, 3140), (-2428, -3196, -7225)), 1, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0027 : BasePool := (.node gPool6p64_pool64_part_0025
    gPool6p64_pool64_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0028 : BasePool := (.node gPool6p64_pool64_part_0024
    gPool6p64_pool64_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0029 : BasePool := (.node gPool6p64_pool64_part_0021
    gPool6p64_pool64_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0030 : BasePool := (.node gPool6p64_pool64_part_0014
    gPool6p64_pool64_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0031 : BasePool := (.leaf ⟨((6599, -4732, -1540), (4900,
    6625, 640), (868, -1424, 8095)), 1,
    4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0032 : BasePool := (.leaf ⟨((3385, -1340, 7420), (-6020,
    4417, 3544), (-4540, -6856, 833)), 1, 6, 10,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0033 : BasePool := (.node gPool6p64_pool64_part_0031
    gPool6p64_pool64_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0034 : BasePool := (.leaf ⟨((127, -20, 8264), (2540,
    7865,
    -20), (-7864, 2540, 127)), 2, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0035 : BasePool := (.leaf ⟨((3415, -7160, -2320), (-6520,
    -4087, 3016), (-3760, 584, -7337)), 2, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0036 : BasePool := (.node gPool6p64_pool64_part_0034
    gPool6p64_pool64_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0037 : BasePool := (.node gPool6p64_pool64_part_0033
    gPool6p64_pool64_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0038 : BasePool := (.leaf ⟨((1015, -6440, -5080), (5800,
    4183, -4144), (5800, -3056, 5033)), 2, 6,
    16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0039 : BasePool := (.leaf ⟨((65, 7420, -3640), (4732,
    2951,
    6100), (6776, -2132, -4225)), 3, 1, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0040 : BasePool := (.node gPool6p64_pool64_part_0038
    gPool6p64_pool64_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0041 : BasePool := (.leaf ⟨((-2617, -4556, 6380), (-556,
    6817, 4640), (-7820, 1040, -2465)), 3, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0042 : BasePool := (.leaf ⟨((5879, -4280, 3928), (-328,
    5335, 6304), (-5800, -4640, 3625)), 4, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0043 : BasePool := (.node gPool6p64_pool64_part_0041
    gPool6p64_pool64_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0044 : BasePool := (.node gPool6p64_pool64_part_0040
    gPool6p64_pool64_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0045 : BasePool := (.node gPool6p64_pool64_part_0037
    gPool6p64_pool64_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0046 : BasePool := (.leaf ⟨((7155, -3210, 2610), (2190,
    -1485, -7830), (3510, 7470, -435)),
    0, 0, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0047 : BasePool := (.leaf ⟨((-4995, 6510, -990), (6462,
    5085, 834), (1266, -270, -8163)), 0, 3, 6,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0048 : BasePool := (.node gPool6p64_pool64_part_0046
    gPool6p64_pool64_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0049 : BasePool := (.leaf ⟨((6625, 1700, -4640), (2428,
    -7879, 580), (-4304, -1828, -6815)), 3, 4,
    18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0050 : BasePool := (.leaf ⟨((5613, 2250, -5634), (2934,
    -7725, -162), (-5310, -1890, -6045)), 0, 3, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0051 : BasePool := (.node gPool6p64_pool64_part_0049
    gPool6p64_pool64_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0052 : BasePool := (.node gPool6p64_pool64_part_0048
    gPool6p64_pool64_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0053 : BasePool := (.leaf ⟨((5975, -5200, 2360), (-272,
    -3671, -7400), (5704, 5272, -2825)),
    1, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0054 : BasePool := (.leaf ⟨((2495, -232, 7876), (6040,
    -5249, -2068), (5060, 6380, -1415)), 2, 6,
    17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0055 : BasePool := (.node gPool6p64_pool64_part_0053
    gPool6p64_pool64_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0056 : BasePool := (.leaf ⟨((-3415, -6920, 2960), (-2440,
    -2057, -7624), (7120, -4024, -1193)),
    3, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0057 : BasePool := (.leaf ⟨((1495, 6440, -4960), (-7976,
    2135, 368), (1568, 4720, 6601)), 4, 3, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0058 : BasePool := (.node gPool6p64_pool64_part_0056
    gPool6p64_pool64_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0059 : BasePool := (.node gPool6p64_pool64_part_0055
    gPool6p64_pool64_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0060 : BasePool := (.node gPool6p64_pool64_part_0052
    gPool6p64_pool64_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0061 : BasePool := (.node gPool6p64_pool64_part_0045
    gPool6p64_pool64_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0062 : BasePool := (.node gPool6p64_pool64_part_0030
    gPool6p64_pool64_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0063 : BasePool := (.leaf ⟨((6061, -1102, 5510), (4750,
    -3325,
    -5890), (3002, 7486, -1805)), 4, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0064 : BasePool := (.leaf ⟨((-3455, -5740, -4840), (4460,
    -5855,
    3760), (-6040, -1040, 5545)), 4, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0065 : BasePool := (.node gPool6p64_pool64_part_0063
    gPool6p64_pool64_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0066 : BasePool := (.leaf ⟨((3699, -1590, 7218), (-7290,
    -2115, 3270), (1218, -7830, -2349)), 0, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0067 : BasePool := (.leaf ⟨((-2643, 1674, 7650), (-7830,
    -435,
    -2610), (-126, -8082, 1725)), 0, 4, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0068 : BasePool := (.node gPool6p64_pool64_part_0066
    gPool6p64_pool64_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0069 : BasePool := (.node gPool6p64_pool64_part_0065
    gPool6p64_pool64_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0070 : BasePool := (.leaf ⟨((-3405, 2862, -6966),
    (-1890, -7725, -2250), (-7290, 666, 3837)), 0, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0071 : BasePool := (.leaf ⟨((-4703, -4304, 5260),
    (6304, -5153, 1420), (2540, 4820, 6215)), 1, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0072 : BasePool := (.node gPool6p64_pool64_part_0070
    gPool6p64_pool64_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0073 : BasePool := (.leaf ⟨((7481, 308, 3500),
    (3500, -1375, -7360), (308, 8144, -1375)), 1, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0074 : BasePool := (.leaf ⟨((-6913, -1960, -4084),
    (-4280, 385, 7060), (-1484, 8020, -1337)), 1, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0075 : BasePool := (.node gPool6p64_pool64_part_0073
    gPool6p64_pool64_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0076 : BasePool := (.node gPool6p64_pool64_part_0072
    gPool6p64_pool64_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0077 : BasePool := (.node gPool6p64_pool64_part_0069
    gPool6p64_pool64_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0078 : BasePool := (.leaf ⟨((-673, 7760, -2764), (160,
    2785,
    7780), (8236, 580, -377)), 1, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0079 : BasePool := (.leaf ⟨((2113,
    -5060, -6184), (-1660, -6535, 4780), (-7816, 20, -2687)), 2, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0080 : BasePool := (.node gPool6p64_pool64_part_0078
    gPool6p64_pool64_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0081 : BasePool := (.leaf ⟨((3935, -6220, 3760), (-4820,
    967, 6644), (-5440, -5356, -3167)), 2, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0082 : BasePool := (.leaf ⟨((65,
    -8260, 280), (-1540, 263, 8116), (-8120, -116, -1537)), 2, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0083 : BasePool := (.node gPool6p64_pool64_part_0081
    gPool6p64_pool64_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0084 : BasePool := (.node gPool6p64_pool64_part_0080
    gPool6p64_pool64_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0085 : BasePool := (.leaf ⟨((-2785, 1760, -7580), (3440,
    -6943, -2876), (-6980, -4124, 1607)), 2, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0086 : BasePool := (.leaf ⟨((6185, 5440, 680), (5440,
    -6217,
    256), (680, 256, -8233)), 3, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0087 : BasePool := (.node gPool6p64_pool64_part_0085
    gPool6p64_pool64_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0088 : BasePool := (.leaf ⟨((-7511, -2320, 2552), (1552,
    -7735, -2464), (3080, -1760, 7465)), 4, 2, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0089 : BasePool := (.leaf ⟨((5303, 3760, 5104), (-6320,
    2615, 4640), (496, -6880, 4553)), 4, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0090 : BasePool := (.node gPool6p64_pool64_part_0088
    gPool6p64_pool64_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0091 : BasePool := (.node gPool6p64_pool64_part_0087
    gPool6p64_pool64_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0092 : BasePool := (.node gPool6p64_pool64_part_0084
    gPool6p64_pool64_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0093 : BasePool := (.node gPool6p64_pool64_part_0077
    gPool6p64_pool64_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0094 : BasePool := (.leaf ⟨((-6919, 340, -4508), (-3892,
    3745, 6256), (2300, 7360, -2975)), 4, 3,
    13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0095 : BasePool := (.leaf ⟨((-3905, 5060, 5240), (-4924,
    -6215, 2332), (5368, -2020, 5951)), 4, 3, 13,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0096 : BasePool := (.node gPool6p64_pool64_part_0094
    gPool6p64_pool64_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0097 : BasePool := (.leaf ⟨((-7337, -3784, -400), (-3016,
    6313, -4400), (2320, -3760, -6985)), 4, 4,
    1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0098 : BasePool := (.leaf ⟨((-7615, -2180, -2360), (1340,
    -7673, 2764), (-2920, 2164, 7423)), 4, 6, 6,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0099 : BasePool := (.node gPool6p64_pool64_part_0097
    gPool6p64_pool64_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0100 : BasePool := (.node gPool6p64_pool64_part_0096
    gPool6p64_pool64_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0101 : BasePool := (.leaf ⟨((-2465, -2320, -7540),
    (-5792,
    -4831, 3380), (-5356, 6292,
    -185)), 4, 1, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0102 : BasePool := (.leaf ⟨((-4025, 3140, 6500), (2564,
    -6335, 4648), (6748, 4280, 2111)),
    4, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0103 : BasePool := (.node gPool6p64_pool64_part_0101
    gPool6p64_pool64_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0104 : BasePool := (.leaf ⟨((-1725, -7794, 2142), (-7650,
    867, -3006), (2610, -2610,
    -7395)), 0, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0105 : BasePool := (.leaf ⟨((1505, 1040, -8060), (-5824,
    5855, -332), (5668, 5740, 1799)),
    2, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0106 : BasePool := (.node gPool6p64_pool64_part_0104
    gPool6p64_pool64_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0107 : BasePool := (.node gPool6p64_pool64_part_0103
    gPool6p64_pool64_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0108 : BasePool := (.node gPool6p64_pool64_part_0100
    gPool6p64_pool64_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0109 : BasePool := (.leaf ⟨((-4295, -7052, -364), (-140,
    511, -8248),
    (7060, -4280, -385)), 2, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0110 : BasePool := (.leaf ⟨((-1193, 200, -8176), (-8120,
    -1015, 1160), (-976,
    8200, 343)), 4, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0111 : BasePool := (.node gPool6p64_pool64_part_0109
    gPool6p64_pool64_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0112 : BasePool := (.leaf ⟨((1033, -1144, 8120), (-56,
    8183,
    1160), (-8200,
    -200, 1015)), 4, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0113 : BasePool := (.leaf ⟨((-4365, 3270, 6210), (6534,
    4563, 2190), (-2562, 6066,
    -4995)), 0, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0114 : BasePool := (.node gPool6p64_pool64_part_0112
    gPool6p64_pool64_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0115 : BasePool := (.node gPool6p64_pool64_part_0111
    gPool6p64_pool64_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0116 : BasePool := (.leaf ⟨((2345, -3640, 7040), (-5576,
    -5975, -1232),
    (5632, -4400, -4151)), 1, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0117 : BasePool := (.leaf ⟨((-1375, -7636, 2848), (8140,
    -1145, 860), (-400,
    2948, 7711)), 2, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0118 : BasePool := (.node gPool6p64_pool64_part_0116
    gPool6p64_pool64_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0119 : BasePool := (.leaf ⟨((-6905, -2836, 3548), (2260,
    3455, 7160), (-3940,
    6952, -2111)), 4, 6, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0120 : BasePool := (.leaf ⟨((7295, 88, -3884), (-440,
    -8191,
    -1012), (-3860, 1100,
    -7225)), 4, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0121 : BasePool := (.node gPool6p64_pool64_part_0119
    gPool6p64_pool64_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0122 : BasePool := (.node gPool6p64_pool64_part_0118
    gPool6p64_pool64_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0123 : BasePool := (.node gPool6p64_pool64_part_0115
    gPool6p64_pool64_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0124 : BasePool := (.node gPool6p64_pool64_part_0108
    gPool6p64_pool64_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0125 : BasePool := (.node gPool6p64_pool64_part_0093
    gPool6p64_pool64_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0126 : BasePool := (.node gPool6p64_pool64_part_0062
    gPool6p64_pool64_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0127 : BasePool := (.leaf ⟨((-7105,
    -3364, -2552), (4060, -6815, -2320), (-1160, -3248, 7511)), 2, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0128 : BasePool := (.leaf ⟨((2717, 3230,
    -7106), (3230, -7315, -2090), (-7106, -2090, -3667)), 2, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0129 : BasePool := (.node gPool6p64_pool64_part_0127
    gPool6p64_pool64_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0130 : BasePool := (.leaf ⟨((-4579,
    4978, 4750), (-190, -5795, 5890), (6878, 3154, 3325)), 4, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0131 : BasePool := (.leaf ⟨((-1235, 190,
    8170), (4750, -6707, 874), (6650, 4826, 893)), 1, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0132 : BasePool := (.node gPool6p64_pool64_part_0130
    gPool6p64_pool64_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0133 : BasePool := (.node gPool6p64_pool64_part_0129
    gPool6p64_pool64_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0134 : BasePool := (.leaf ⟨((5795,
    -3154, 4978), (-5890, -3325, 4750), (190, -6878, -4579)), 2, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0135 : BasePool := (.leaf ⟨((-8225, -640,
    500), (640, -1975, 8000), (-500, 8000, 2015)), 4, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0136 : BasePool := (.node gPool6p64_pool64_part_0134
    gPool6p64_pool64_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0137 : BasePool := (.leaf ⟨((-4995, -4410,
    4890), (-4614, 6723, 1350), (-4698, -1914, -6525)), 0, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0138 : BasePool := (.leaf ⟨((2547, 5046,
    -6030), (1350, -6525, -4890), (-7746, 522, -2835)), 0, 1, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0139 : BasePool := (.node gPool6p64_pool64_part_0137
    gPool6p64_pool64_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0140 : BasePool := (.node gPool6p64_pool64_part_0136
    gPool6p64_pool64_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0141 : BasePool := (.node gPool6p64_pool64_part_0133
    gPool6p64_pool64_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0142 : BasePool := (.leaf ⟨((-4255, -4540, 5440), (5060,
    2495, 6040), (-4960, 6440, 1495)), 2, 0, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0143 : BasePool := (.leaf ⟨((-2695, -6860, -3740), (1540,
    -4345, 6860), (-7660, 1540, 2695)), 4, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0144 : BasePool := (.node gPool6p64_pool64_part_0142
    gPool6p64_pool64_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0145 : BasePool := (.leaf ⟨((-6905, -2260, -3940),
    (-4540,
    3655, 5860), (140, 7060, -4295)), 4, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0146 : BasePool := (.leaf ⟨((-2465, -7540, -2320), (7820,
    -2015, -1760), (1040, -2720, 7735)), 4, 0, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0147 : BasePool := (.node gPool6p64_pool64_part_0145
    gPool6p64_pool64_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0148 : BasePool := (.node gPool6p64_pool64_part_0144
    gPool6p64_pool64_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0149 : BasePool := (.leaf ⟨((6435, 4830, -1890), (5166,
    -6237, 1650), (-462, -2466, -7875)), 0, 1,
    16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0150 : BasePool := (.leaf ⟨((3123, 2250, -7314), (-186,
    -7875, -2502), (-7650, 1110, -2925)), 0, 3, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0151 : BasePool := (.node gPool6p64_pool64_part_0149
    gPool6p64_pool64_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0152 : BasePool := (.leaf ⟨((819, -6942, 4410), (7758,
    -819,
    -2730), (2730, 4410, 6435)), 0, 4, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0153 : BasePool := (.leaf ⟨((-4131, -1242, 7050), (7158,
    -819, 4050), (90, 8130, 1485)), 0, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0154 : BasePool := (.node gPool6p64_pool64_part_0152
    gPool6p64_pool64_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0155 : BasePool := (.node gPool6p64_pool64_part_0151
    gPool6p64_pool64_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0156 : BasePool := (.node gPool6p64_pool64_part_0148
    gPool6p64_pool64_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0157 : BasePool := (.node gPool6p64_pool64_part_0141
    gPool6p64_pool64_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0158 : BasePool := (.leaf ⟨((-4105, -6440, -3160),
    (-7160,
    3455, 2260), (-440, 3860,
    -7295)), 3, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0159 : BasePool := (.leaf ⟨((7965, 2178, 354), (-2190,
    7965,
    270), (-270, -354, 8253)), 0,
    5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0160 : BasePool := (.node gPool6p64_pool64_part_0158
    gPool6p64_pool64_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0161 : BasePool := (.leaf ⟨((-7875, 2502, 186), (1110,
    2925,
    7650), (2250, 7314, -3123)), 0,
    5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0162 : BasePool := (.leaf ⟨((8109, -162, -1590), (462,
    8109,
    1530), (1530, -1590, 7965)), 0, 4, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0163 : BasePool := (.node gPool6p64_pool64_part_0161
    gPool6p64_pool64_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0164 : BasePool := (.node gPool6p64_pool64_part_0160
    gPool6p64_pool64_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0165 : BasePool := (.leaf ⟨((-3555, 2106, 7158), (-1590,
    7533, -3006), (-7290, -2670,
    -2835)), 0, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0166 : BasePool := (.leaf ⟨((2975, 2300, -7360), (-7268,
    -1799, -3500), (-2576, 7732,
    1375)), 1, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0167 : BasePool := (.node gPool6p64_pool64_part_0165
    gPool6p64_pool64_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0168 : BasePool := (.leaf ⟨((3071, 140, -7672), (4172,
    6905,
    1796), (6440, -4540,
    2495)), 1, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0169 : BasePool := (.leaf ⟨((-7777, -1120, 2564), (2320,
    -6815, 4060), (1564, 4540, 6727)),
    1, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0170 : BasePool := (.node gPool6p64_pool64_part_0168
    gPool6p64_pool64_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0171 : BasePool := (.node gPool6p64_pool64_part_0167
    gPool6p64_pool64_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0172 : BasePool := (.node gPool6p64_pool64_part_0164
    gPool6p64_pool64_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0173 : BasePool := (.leaf ⟨((-2689, -7060, -3352), (7148,
    -3655, 1964),
    (-3160, -2260, 7295)), 1, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0174 : BasePool := (.leaf ⟨((-5825, -860, 5800), (-3676,
    6905, -2668),
    (-4568, -4460, -5249)), 1, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0175 : BasePool := (.node gPool6p64_pool64_part_0173
    gPool6p64_pool64_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0176 : BasePool := (.leaf ⟨((3625, 640, -7400), (-7424,
    55,
    -3632),
    (-232, 8240, 599)), 1, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0177 : BasePool := (.leaf ⟨((-4183, -5800, -4144), (6440,
    -1015, -5080),
    (3056, -5800, 5033)), 1, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0178 : BasePool := (.node gPool6p64_pool64_part_0176
    gPool6p64_pool64_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0179 : BasePool := (.node gPool6p64_pool64_part_0175
    gPool6p64_pool64_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0180 : BasePool := (.leaf ⟨((7105, -1160, 4060), (-1816,
    6335, 4988), (-3812, -5180, 5191)), 1, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0181 : BasePool := (.leaf ⟨((4193, -1180, -7024), (-4100,
    6265,
    -3500), (5824, 5260, 2593)), 1, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0182 : BasePool := (.node gPool6p64_pool64_part_0180
    gPool6p64_pool64_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0183 : BasePool := (.leaf ⟨((2825, 7640, 1400), (-4504,
    2825,
    -6328), (-6328, 1400, 5129)), 1, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0184 : BasePool := (.leaf ⟨((-3839, -5480, 4852), (-5048,
    -1985,
    -6236), (5300, -5860, -2425)), 1, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0185 : BasePool := (.node gPool6p64_pool64_part_0183
    gPool6p64_pool64_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0186 : BasePool := (.node gPool6p64_pool64_part_0182
    gPool6p64_pool64_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0187 : BasePool := (.node gPool6p64_pool64_part_0179
    gPool6p64_pool64_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0188 : BasePool := (.node gPool6p64_pool64_part_0172
    gPool6p64_pool64_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0189 : BasePool := (.node gPool6p64_pool64_part_0157
    gPool6p64_pool64_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0190 : BasePool := (.leaf ⟨((-7879, -580, -2428), (1828,
    -6815, -4304), (-1700, -4640, 6625)), 1, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0191 : BasePool := (.leaf ⟨((2687, 20, -7816), (-4780,
    -6535, -1660), (-6184, 5060, -2113)), 1, 3, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0192 : BasePool := (.node gPool6p64_pool64_part_0190
    gPool6p64_pool64_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0193 : BasePool := (.leaf ⟨((223, 2836, -7760), (6836,
    -4423, -1420), (-4640, -6380, -2465)), 1, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0194 : BasePool := (.leaf ⟨((-3913, -16, 7280), (-6416,
    3913, -3440), (-3440, -7280, -1865)), 1, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0195 : BasePool := (.node gPool6p64_pool64_part_0193
    gPool6p64_pool64_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0196 : BasePool := (.node gPool6p64_pool64_part_0192
    gPool6p64_pool64_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0197 : BasePool := (.leaf ⟨((-5641, 5288, -2920), (5800,
    3625, -4640), (-1688, -5216, -6185)), 1,
    4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0198 : BasePool := (.leaf ⟨((-991, -6412, 5120), (-6100,
    4025, 3860), (-5488, -3316, -5215)), 1, 4,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0199 : BasePool := (.node gPool6p64_pool64_part_0197
    gPool6p64_pool64_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0200 : BasePool := (.leaf ⟨((4991, -2488, -6100), (-6440,
    -3455, -3860), (-1388, 7084, -4025)),
    1, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0201 : BasePool := (.leaf ⟨((1633, 3556, -7280), (-2044,
    7367, 3140), (7840, 1180, 2335)), 1, 4,
    11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0202 : BasePool := (.node gPool6p64_pool64_part_0200
    gPool6p64_pool64_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0203 : BasePool := (.node gPool6p64_pool64_part_0199
    gPool6p64_pool64_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0204 : BasePool := (.node gPool6p64_pool64_part_0196
    gPool6p64_pool64_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0205 : BasePool := (.leaf ⟨((-5345, -1340, 6160), (28,
    8071,
    1780), (-6304,
    1172, -5215)), 1, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0206 : BasePool := (.leaf ⟨((-7969, 2192, 20), (2080,
    7585,
    -2540), (-692, -2444,
    -7865)), 1, 4, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0207 : BasePool := (.node gPool6p64_pool64_part_0205
    gPool6p64_pool64_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0208 : BasePool := (.leaf ⟨((5063, 5516, 3500), (-5684,
    1537, 5800), (3220,
    -5960, 4735)), 1, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0209 : BasePool := (.leaf ⟨((8183, -1144, 200), (-56,
    1033,
    8200), (-1160, -8120,
    1015)), 1, 4, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0210 : BasePool := (.node gPool6p64_pool64_part_0208
    gPool6p64_pool64_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0211 : BasePool := (.node gPool6p64_pool64_part_0207
    gPool6p64_pool64_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0212 : BasePool := (.leaf ⟨((7105, -2552, 3364), (3640,
    7039, -2348),
    (-2140, 3500, 7175)), 1, 5, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0213 : BasePool := (.leaf ⟨((7465, -2552, 2464), (3080,
    7511, -1552), (-1760,
    2320, 7735)), 1, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0214 : BasePool := (.node gPool6p64_pool64_part_0212
    gPool6p64_pool64_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0215 : BasePool := (.leaf ⟨((-5695, -1828, -5704), (5860,
    -71, -5828), (1240,
    -8060, 1345)), 1, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0216 : BasePool := (.leaf ⟨((3265, -1700, -7400), (-7580,
    -263, -3284), (440, 8084,
    -1663)), 1, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0217 : BasePool := (.node gPool6p64_pool64_part_0215
    gPool6p64_pool64_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0218 : BasePool := (.node gPool6p64_pool64_part_0214
    gPool6p64_pool64_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0219 : BasePool := (.node gPool6p64_pool64_part_0211
    gPool6p64_pool64_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0220 : BasePool := (.node gPool6p64_pool64_part_0204
    gPool6p64_pool64_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0221 : BasePool := (.leaf ⟨((7615, 3160, 580), (680,
    -127,
    -8236), (-3140, 7636, -377)), 1, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0222 : BasePool := (.leaf ⟨((575, 6044, -5608), (-5860,
    -3655,
    -4540), (-5800, 4292, 4031)), 1, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0223 : BasePool := (.node gPool6p64_pool64_part_0221
    gPool6p64_pool64_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0224 : BasePool := (.leaf ⟨((-2495, -1796, 7672), (4540,
    -6905, -140), (6440, 4172, 3071)), 1, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0225 : BasePool := (.leaf ⟨((1975, 6016, -5312), (-640,
    -5335,
    -6280), (-8000, 1912, -809)), 1, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0226 : BasePool := (.node gPool6p64_pool64_part_0224
    gPool6p64_pool64_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0227 : BasePool := (.node gPool6p64_pool64_part_0223
    gPool6p64_pool64_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0228 : BasePool := (.leaf ⟨((-7465, 3080, -1760),
    (-2552, -7511, -2320), (-2464, -1552, 7735)), 2, 1, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0229 : BasePool := (.leaf ⟨((-3905, -1340, 7160),
    (-7228, 1721, -3620), (-904, -7972, -1985)), 2, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0230 : BasePool := (.node gPool6p64_pool64_part_0228
    gPool6p64_pool64_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0231 : BasePool := (.leaf ⟨((-6391, -1288,
    5080), (-5240, 1705, -6160), (-88, -7984, -2135)), 2, 1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0232 : BasePool := (.leaf ⟨((-673, -1264, 8140),
    (4736, 6623, 1420), (-6740, 4780, 185)), 2, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0233 : BasePool := (.node gPool6p64_pool64_part_0231
    gPool6p64_pool64_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0234 : BasePool := (.node gPool6p64_pool64_part_0230
    gPool6p64_pool64_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0235 : BasePool := (.node gPool6p64_pool64_part_0227
    gPool6p64_pool64_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0236 : BasePool := (.leaf ⟨((2695,
    7660, -1540), (-7732, 2849, 640), (1124, 1232, 8095)), 2, 1, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0237 : BasePool := (.leaf ⟨((6919, -2708,
    3620), (-1420, -7585, -2960), (4292, 1856, -6815)), 2, 1, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0238 : BasePool := (.node gPool6p64_pool64_part_0236
    gPool6p64_pool64_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0239 : BasePool := (.leaf ⟨((-7753,
    896, -2720), (896, -6697, -4760), (-2720, -4760, 6185)), 2, 1, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0240 : BasePool := (.leaf ⟨((-2569,
    -5992, 5080), (-3160, -4105, -6440), (7192, -3944, -1015)), 2, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0241 : BasePool := (.node gPool6p64_pool64_part_0239
    gPool6p64_pool64_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0242 : BasePool := (.node gPool6p64_pool64_part_0238
    gPool6p64_pool64_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0243 : BasePool := (.leaf ⟨((1183, 6844, -4480), (-7844,
    2233, 1340), (2320, 4060, 6815)), 2, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0244 : BasePool := (.leaf ⟨((-1247, -8096, 1100), (5104,
    97,
    6500), (-6380, 1660, 4985)), 2, 1, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0245 : BasePool := (.node gPool6p64_pool64_part_0243
    gPool6p64_pool64_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0246 : BasePool := (.leaf ⟨((3497, -5104, -5480), (-6896,
    -4553, -160), (-2920, 4640, -6185)), 2, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0247 : BasePool := (.leaf ⟨((4537, 6700, -1684), (-6740,
    4735, 680), (1516, 1000, 8063)), 2, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0248 : BasePool := (.node gPool6p64_pool64_part_0246
    gPool6p64_pool64_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0249 : BasePool := (.node gPool6p64_pool64_part_0245
    gPool6p64_pool64_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0250 : BasePool := (.node gPool6p64_pool64_part_0242
    gPool6p64_pool64_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0251 : BasePool := (.node gPool6p64_pool64_part_0235
    gPool6p64_pool64_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0252 : BasePool := (.node gPool6p64_pool64_part_0220
    gPool6p64_pool64_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0253 : BasePool := (.node gPool6p64_pool64_part_0189
    gPool6p64_pool64_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0254 : BasePool := (.node gPool6p64_pool64_part_0126
    gPool6p64_pool64_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0255 : BasePool := (.leaf ⟨((-5761, -5080, 3052), (-3448,
    6335, 4036),
    (-4820, 1540, -6535)), 2, 2, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0256 : BasePool := (.leaf ⟨((-4025, -3140, 6500), (-7196,
    2335, -3328),
    (-572, -7280, -3871)), 2, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0257 : BasePool := (.node gPool6p64_pool64_part_0255
    gPool6p64_pool64_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0258 : BasePool := (.leaf ⟨((-6727, -4060, -2564), (4540,
    -6815,
    -1120), (-1564, -2320, 7777)), 2, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0259 : BasePool := (.leaf ⟨((2593, 5260, -5824), (3500,
    -6265,
    -4100), (-7024, -1180, -4193)), 2, 3, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0260 : BasePool := (.node gPool6p64_pool64_part_0258
    gPool6p64_pool64_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0261 : BasePool := (.node gPool6p64_pool64_part_0257
    gPool6p64_pool64_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0262 : BasePool := (.leaf ⟨((-3199, -6100, -4568),
    (-3668, 5575, -4876), (6680, 140, -4865)), 2, 3, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0263 : BasePool := (.leaf ⟨((-4735, -4984, 4588),
    (4760, 1535, 6580), (-4820, 6412, 1991)), 2, 5, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0264 : BasePool := (.node gPool6p64_pool64_part_0262
    gPool6p64_pool64_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0265 : BasePool := (.leaf ⟨((-5825, -4808,
    3356), (-5800, 4031, -4292), (860, -5380, -6215)), 2, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0266 : BasePool := (.leaf ⟨((2519, 7192, 3200),
    (-1000, 3625, -7360), (-7808, 1856, 1975)), 3, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0267 : BasePool := (.node gPool6p64_pool64_part_0265
    gPool6p64_pool64_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0268 : BasePool := (.node gPool6p64_pool64_part_0264
    gPool6p64_pool64_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0269 : BasePool := (.node gPool6p64_pool64_part_0261
    gPool6p64_pool64_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0270 : BasePool := (.leaf ⟨((6985, -2320, 3760), (-4112,
    -841, 7120), (-1616, -7888, -1865)), 3, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0271 : BasePool := (.leaf ⟨((3335, 4780, -5860), (2668,
    5249, 5800), (7076, -4232, 575)), 3, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0272 : BasePool := (.node gPool6p64_pool64_part_0270
    gPool6p64_pool64_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0273 : BasePool := (.leaf ⟨((2681, 5740, -5308), (-7508,
    3455, -56), (2180, 4840, 6335)), 3, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0274 : BasePool := (.leaf ⟨((-3361,
    3760, 6548), (6752, 4705, 764), (-3380, 5660, -4985)), 3, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0275 : BasePool := (.node gPool6p64_pool64_part_0273
    gPool6p64_pool64_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0276 : BasePool := (.node gPool6p64_pool64_part_0272
    gPool6p64_pool64_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0277 : BasePool := (.leaf ⟨((-3415, -2960, 6920), (4336,
    -6985, -848), (6152, 3280, 4439)), 3, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0278 : BasePool := (.leaf ⟨((385,
    -1960, 8020), (-7976, 1985, 868), (-2132, -7780, -1799)), 3, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0279 : BasePool := (.node gPool6p64_pool64_part_0277
    gPool6p64_pool64_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0280 : BasePool := (.leaf ⟨((-6647, -280, -4904), (1960,
    7415, -3080), (4504, -3640, -5897)), 3, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0281 : BasePool := (.leaf ⟨((-4985, -4540, 4780), (6556,
    -2785, 4192), (-692, 6320, 5281)), 3, 3, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0282 : BasePool := (.node gPool6p64_pool64_part_0280
    gPool6p64_pool64_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0283 : BasePool := (.node gPool6p64_pool64_part_0279
    gPool6p64_pool64_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0284 : BasePool := (.node gPool6p64_pool64_part_0276
    gPool6p64_pool64_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0285 : BasePool := (.node gPool6p64_pool64_part_0269
    gPool6p64_pool64_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0286 : BasePool := (.leaf ⟨((3319, 7400, -1592), (7192,
    -3625, -1856), (-2360, -640,
    -7895)), 3, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0287 : BasePool := (.leaf ⟨((6689, 160, -4852), (-848,
    -8095, -1436), (-4780, 1660,
    -6535)), 3, 3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0288 : BasePool := (.node gPool6p64_pool64_part_0286
    gPool6p64_pool64_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0289 : BasePool := (.leaf ⟨((-7415, -1960, -3080), (3416,
    -6185, -4288), (-1288,
    -5120, 6359)), 3, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0290 : BasePool := (.leaf ⟨((1991, 6580, -4588), (6412,
    1535, 4984), (4820, -4760,
    -4735)), 3, 3, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0291 : BasePool := (.node gPool6p64_pool64_part_0289
    gPool6p64_pool64_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0292 : BasePool := (.node gPool6p64_pool64_part_0288
    gPool6p64_pool64_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0293 : BasePool := (.leaf ⟨((7081, 680, -4208), (-2008,
    -6665, -4456),
    (-3760, 4840, -5545)), 3, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0294 : BasePool := (.leaf ⟨((673, 3020, -7664), (-6100,
    -4985, -2500),
    (-5536, 5860, 1823)), 3, 3, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0295 : BasePool := (.node gPool6p64_pool64_part_0293
    gPool6p64_pool64_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0296 : BasePool := (.leaf ⟨((4553, -3104, -6160), (-6496,
    553,
    -5080), (2320, 7640, -2135)), 3, 4, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0297 : BasePool := (.leaf ⟨((3487, 6884, -2960), (5884,
    -4537,
    -3620), (-4640, -580, -6815)), 3, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0298 : BasePool := (.node gPool6p64_pool64_part_0296
    gPool6p64_pool64_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0299 : BasePool := (.node gPool6p64_pool64_part_0295
    gPool6p64_pool64_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0300 : BasePool := (.node gPool6p64_pool64_part_0292
    gPool6p64_pool64_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0301 : BasePool := (.leaf ⟨((-3655, -1964,
    7148), (2260, 7295, 3160), (-7060, 3352, -2689)), 3, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0302 : BasePool := (.leaf ⟨((-4535, -640, 6880),
    (-640, 8233, 344), (-6880, -344, -4567)), 3, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0303 : BasePool := (.node gPool6p64_pool64_part_0301
    gPool6p64_pool64_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0304 : BasePool := (.leaf ⟨((-2615, 80, 7840),
    (7760, 1207, 2576), (-1120, 8176, -457)), 3, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0305 : BasePool := (.leaf ⟨((-2815, -7160, 3020), (7640,
    -3137, -316), (1420, 2684, 7687)), 3, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0306 : BasePool := (.node gPool6p64_pool64_part_0304
    gPool6p64_pool64_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0307 : BasePool := (.node gPool6p64_pool64_part_0303
    gPool6p64_pool64_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0308 : BasePool := (.leaf ⟨((6625, -2692, 4144),
    (4900, 2681, -6092), (640, 7340, 3745)), 3, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0309 : BasePool := (.leaf ⟨((4225, 2696, -6572), (-2360,
    7745, 1660), (6700, 1028, 4729)), 3, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0310 : BasePool := (.node gPool6p64_pool64_part_0308
    gPool6p64_pool64_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0311 : BasePool := (.leaf ⟨((3625, 4952, 5536), (5800,
    1961, -5552), (-4640, 6320, -2615)), 3, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0312 : BasePool := (.leaf ⟨((2465, -116, -7888), (-3860,
    -7225, -1100), (-6880, 4012, -2209)), 3, 5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0313 : BasePool := (.node gPool6p64_pool64_part_0311
    gPool6p64_pool64_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0314 : BasePool := (.node gPool6p64_pool64_part_0310
    gPool6p64_pool64_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0315 : BasePool := (.node gPool6p64_pool64_part_0307
    gPool6p64_pool64_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0316 : BasePool := (.node gPool6p64_pool64_part_0300
    gPool6p64_pool64_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0317 : BasePool := (.node gPool6p64_pool64_part_0285
    gPool6p64_pool64_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0318 : BasePool := (.leaf ⟨((4705, 6404, 2272), (5860,
    -2425, -5300), (-3440, 4628, -5921)), 3, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0319 : BasePool := (.leaf ⟨((-7945, 2104, 872), (1160,
    1015,
    8120), (1960, 7928, -1271)), 3, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0320 : BasePool := (.node gPool6p64_pool64_part_0318
    gPool6p64_pool64_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0321 : BasePool := (.leaf ⟨((5695, -2524, -5432), (-5660,
    185, -6020), (1960, 7868, -1601)), 3, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0322 : BasePool := (.leaf ⟨((3017, 6256, 4480), (-5744,
    5033, -3160), (-5120, -1960, 6185)), 4, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0323 : BasePool := (.node gPool6p64_pool64_part_0321
    gPool6p64_pool64_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0324 : BasePool := (.node gPool6p64_pool64_part_0320
    gPool6p64_pool64_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0325 : BasePool := (.leaf ⟨((3529, 7472, -160), (-7120,
    3415, 2440), (2272, -904, 7895)), 4, 1, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0326 : BasePool := (.leaf ⟨((55, -640, 8240), (-7424,
    -3625,
    -232), (3632, -7400, -599)), 4, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0327 : BasePool := (.node gPool6p64_pool64_part_0325
    gPool6p64_pool64_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0328 : BasePool := (.leaf ⟨((-6457, -2180, -4676), (1540,
    6335, -5080), (4924, -4840, -4543)), 4, 2, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0329 : BasePool := (.leaf ⟨((6689, 4780, -848), (4852,
    -6535, 1436), (160, -1660, -8095)), 4, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0330 : BasePool := (.node gPool6p64_pool64_part_0328
    gPool6p64_pool64_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0331 : BasePool := (.node gPool6p64_pool64_part_0327
    gPool6p64_pool64_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0332 : BasePool := (.node gPool6p64_pool64_part_0324
    gPool6p64_pool64_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0333 : BasePool := (.leaf ⟨((4985, -5660, -3380), (764,
    4705, -6752), (6548, 3760, 3361)),
    4, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0334 : BasePool := (.leaf ⟨((-5369, -2140, -5908), (1508,
    7105, -3944), (6100, -3640, -4225)), 4,
    3, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0335 : BasePool := (.node gPool6p64_pool64_part_0333
    gPool6p64_pool64_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0336 : BasePool := (.leaf ⟨((6497, -1760, -4796), (-4400,
    2015, -6700), (2596, 7820, 647)),
    4, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0337 : BasePool := (.leaf ⟨((7225, -2500, 3140), (-2428,
    -7871, -680), (3196, -328, -7615)), 4, 4,
    3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0338 : BasePool := (.node gPool6p64_pool64_part_0336
    gPool6p64_pool64_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0339 : BasePool := (.node gPool6p64_pool64_part_0335
    gPool6p64_pool64_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0340 : BasePool := (.leaf ⟨((3839, -2552, -6860), (1960,
    -7105, 3740), (-7052, -3364,
    -2695)), 4, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0341 : BasePool := (.leaf ⟨((6649, 1868, -4540), (4820,
    -3935, 5440), (-932, -7024,
    -4255)), 4, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0342 : BasePool := (.node gPool6p64_pool64_part_0340
    gPool6p64_pool64_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0343 : BasePool := (.leaf ⟨((-4031, -892, 7160), (-580,
    -8135, -1340), (7192,
    -1156, 3905)), 4, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0344 : BasePool := (.leaf ⟨((-4151, -5632, 4400), (-7040,
    2345, -3640), (1232,
    -5576, -5975)), 4, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0345 : BasePool := (.node gPool6p64_pool64_part_0343
    gPool6p64_pool64_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0346 : BasePool := (.node gPool6p64_pool64_part_0342
    gPool6p64_pool64_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0347 : BasePool := (.node gPool6p64_pool64_part_0339
    gPool6p64_pool64_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0348 : BasePool := (.node gPool6p64_pool64_part_0332
    gPool6p64_pool64_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0349 : BasePool := (.leaf ⟨((8063, -1784, 340),
    (1816, 7937, -1420), (-20, 1460, 8135)), 4, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0350 : BasePool := (.leaf ⟨((7841, 1312, 2260), (-80,
    7265, -3940), (-2612, 3716, 6905)), 4, 4, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0351 : BasePool := (.node gPool6p64_pool64_part_0349
    gPool6p64_pool64_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0352 : BasePool := (.leaf ⟨((5641, 5912, -1240),
    (6040, -5545, 1040), (-88, -1616, -8105)), 4, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0353 : BasePool := (.leaf ⟨((-7735, -2720, -1040),
    (2912, -7241, -2720), (-16, -2912, 7735)), 4, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0354 : BasePool := (.node gPool6p64_pool64_part_0352
    gPool6p64_pool64_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0355 : BasePool := (.node gPool6p64_pool64_part_0351
    gPool6p64_pool64_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0356 : BasePool := (.leaf ⟨((7895,
    -2360, 640), (-1592, -3319, 7400), (-1856, -7192, -3625)), 4, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0357 : BasePool := (.leaf ⟨((-2111,
    3548, 7160), (-3940, -6905, 2260), (6952, -2836, 3455)), 4, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0358 : BasePool := (.node gPool6p64_pool64_part_0356
    gPool6p64_pool64_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0359 : BasePool := (.leaf ⟨((5921, 2272, -5300), (-3440,
    -4705, -5860), (-4628, 6404, -2425)), 4, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0360 : BasePool := (.leaf ⟨((2689, 7148, -3160), (7060,
    -3655, -2260), (-3352, -1964, -7295)), 4, 4, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0361 : BasePool := (.node gPool6p64_pool64_part_0359
    gPool6p64_pool64_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0362 : BasePool := (.node gPool6p64_pool64_part_0358
    gPool6p64_pool64_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0363 : BasePool := (.node gPool6p64_pool64_part_0355
    gPool6p64_pool64_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0364 : BasePool := (.leaf ⟨((7415, 280, 3640), (-1960,
    -6647, 4504), (3080, -4904, -5897)), 4, 5,
    8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0365 : BasePool := (.leaf ⟨((-3655, -7412, -116), (2260,
    -991, -7888), (7060, -3520, 2465)), 4, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0366 : BasePool := (.node gPool6p64_pool64_part_0364
    gPool6p64_pool64_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0367 : BasePool := (.leaf ⟨((-1735, -5300, 6100), (6100,
    3233, 4544), (-5300, 5456, 3233)), 4, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0368 : BasePool := (.leaf ⟨((65, 5572, -6104), (5180,
    4729,
    4372), (6440, -3860, -3455)), 4, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0369 : BasePool := (.node gPool6p64_pool64_part_0367
    gPool6p64_pool64_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0370 : BasePool := (.node gPool6p64_pool64_part_0366
    gPool6p64_pool64_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0371 : BasePool := (.leaf ⟨((2465, 7888, -116), (3520,
    -991,
    7412), (7060, -2260, -3655)), 4, 5, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0372 : BasePool := (.leaf ⟨((-6985, -4112, -1616), (2320,
    -841, -7888), (3760, -7120, 1865)), 4, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0373 : BasePool := (.node gPool6p64_pool64_part_0371
    gPool6p64_pool64_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0374 : BasePool := (.leaf ⟨((1985, 4060, -6920), (7900,
    -2233, 956), (-1400, -6844, -4417)), 4, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0375 : BasePool := (.leaf ⟨((5215, -6160, -1780), (640,
    2783, -7756), (6380, 4756, 2233)), 4, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0376 : BasePool := (.node gPool6p64_pool64_part_0374
    gPool6p64_pool64_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0377 : BasePool := (.node gPool6p64_pool64_part_0373
    gPool6p64_pool64_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0378 : BasePool := (.node gPool6p64_pool64_part_0370
    gPool6p64_pool64_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0379 : BasePool := (.node gPool6p64_pool64_part_0363
    gPool6p64_pool64_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0380 : BasePool := (.node gPool6p64_pool64_part_0348
    gPool6p64_pool64_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0381 : BasePool := (.node gPool6p64_pool64_part_0317
    gPool6p64_pool64_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0382 : BasePool := (.leaf ⟨((2785, 6320, -4540), (-5120,
    -2143, -6124),
    (-5860, 4876, 3193)), 4, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0383 : BasePool := (.leaf ⟨((-1537, 3016, 7540), (3016,
    7337, -2320),
    (-7540, 2320, -2465)), 4, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0384 : BasePool := (.node gPool6p64_pool64_part_0382
    gPool6p64_pool64_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0385 : BasePool := (.leaf ⟨((-6973, -3686, 2470), (-3914,
    7277,
    -190), (-2090, -1330, -7885)), 4, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0386 : BasePool := (.leaf ⟨((3059, 7562, 1330), (-6650,
    3325,
    -3610), (-3838, 266, 7315)), 2, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0387 : BasePool := (.node gPool6p64_pool64_part_0385
    gPool6p64_pool64_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0388 : BasePool := (.node gPool6p64_pool64_part_0384
    gPool6p64_pool64_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0389 : BasePool := (.leaf ⟨((-893, 6650, -4826), (8170,
    1235, 190), (874, -4750, -6707)), 3, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0390 : BasePool := (.leaf ⟨((-3555, -7158, 2106), (-7290,
    2835,
    -2670), (1590, -3006, -7533)), 0, 5, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0391 : BasePool := (.node gPool6p64_pool64_part_0389
    gPool6p64_pool64_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0392 : BasePool := (.leaf ⟨((45, -1110, 8190), (7722,
    2925,
    354), (-2946, 7650, 1053)), 0, 3, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0393 : BasePool := (.leaf ⟨((-2815, 7160, 3020), (5720,
    -265, 5960),
    (5260, 4120, -4865)), 1, 0, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0394 : BasePool := (.node gPool6p64_pool64_part_0392
    gPool6p64_pool64_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0395 : BasePool := (.node gPool6p64_pool64_part_0391
    gPool6p64_pool64_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0396 : BasePool := (.node gPool6p64_pool64_part_0388
    gPool6p64_pool64_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0397 : BasePool := (.leaf ⟨((-6265, -5260, -1180),
    (-5380, 6215, 860), (340, 1420, -8135)), 1, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0398 : BasePool := (.leaf ⟨((1985, -5480, -5860), (1960,
    6185, -5120), (7780, -160, 2785)), 3, 0, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0399 : BasePool := (.node gPool6p64_pool64_part_0397
    gPool6p64_pool64_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0400 : BasePool := (.leaf ⟨((-4985, -4780, 4540),
    (-5660, 185, -6020), (3380, -6740, -3385)), 3, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0401 : BasePool := (.leaf ⟨((-1485, -2190, 7830),
    (7902, 1485, 1914), (-1914, 7830, 1827)), 0, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0402 : BasePool := (.node gPool6p64_pool64_part_0400
    gPool6p64_pool64_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0403 : BasePool := (.node gPool6p64_pool64_part_0399
    gPool6p64_pool64_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0404 : BasePool := (.leaf ⟨((-189, -7098,
    4230), (-3402, -3789, -6510), (7530, -1890, -2835)), 0, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0405 : BasePool := (.leaf ⟨((-6435, 4410,
    2730), (2730, -819, 7758), (4410, 6942, -819)), 0, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0406 : BasePool := (.node gPool6p64_pool64_part_0404
    gPool6p64_pool64_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0407 : BasePool := (.leaf ⟨((647, 4796,
    -6700), (-2596, 6497, 4400), (7820, 1760, 2015)), 1, 1, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0408 : BasePool := (.leaf ⟨((1375, -4640, 6700),
    (-1616, -6815, -4388), (7988, -580, -2041)), 1, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0409 : BasePool := (.node gPool6p64_pool64_part_0407
    gPool6p64_pool64_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0410 : BasePool := (.node gPool6p64_pool64_part_0406
    gPool6p64_pool64_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0411 : BasePool := (.node gPool6p64_pool64_part_0403
    gPool6p64_pool64_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0412 : BasePool := (.node gPool6p64_pool64_part_0396
    gPool6p64_pool64_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0413 : BasePool := (.leaf ⟨((-7967, 1180, -1856), (1340,
    8135, -580), (1744, -860, -8033)), 1, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0414 : BasePool := (.leaf ⟨((8183, 1160, 56), (-200,
    1015,
    8200), (1144, -8120, 1033)), 1, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0415 : BasePool := (.node gPool6p64_pool64_part_0413
    gPool6p64_pool64_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0416 : BasePool := (.leaf ⟨((-2143, 6320, -4876), (5120,
    -2785, -5860), (-6124, -4540, -3193)), 1, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0417 : BasePool := (.leaf ⟨((-641, 5740, -5912), (-812,
    -5945, -5684), (-8200, 140, 1025)), 1, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0418 : BasePool := (.node gPool6p64_pool64_part_0416
    gPool6p64_pool64_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0419 : BasePool := (.node gPool6p64_pool64_part_0415
    gPool6p64_pool64_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0420 : BasePool := (.leaf ⟨((-2887, 5684, 5260), (-4084,
    -5887, 4120), (6580, -1160, 4865)), 2, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0421 : BasePool := (.leaf ⟨((-7465, 440, 3520), (3256,
    4105,
    6392), (-1408, 7160, -3881)), 2, 3, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0422 : BasePool := (.node gPool6p64_pool64_part_0420
    gPool6p64_pool64_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0423 : BasePool := (.leaf ⟨((647, -6700, -4796), (-7820,
    -2015, 1760), (-2596, 4400, -6497)), 2, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0424 : BasePool := (.leaf ⟨((4417, 6920, -956), (-1400,
    1985, 7900), (6844, -4060, 2233)), 3, 3, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0425 : BasePool := (.node gPool6p64_pool64_part_0423
    gPool6p64_pool64_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0426 : BasePool := (.node gPool6p64_pool64_part_0422
    gPool6p64_pool64_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0427 : BasePool := (.node gPool6p64_pool64_part_0419
    gPool6p64_pool64_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0428 : BasePool := (.leaf ⟨((8225, -800, 140), (368,
    2401,
    -7900), (724, 7868, 2425)), 3, 4,
    2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0429 : BasePool := (.leaf ⟨((-673, 2764, 7760), (8236,
    377,
    580), (-160, 7780, -2785)), 3, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0430 : BasePool := (.node gPool6p64_pool64_part_0428
    gPool6p64_pool64_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0431 : BasePool := (.leaf ⟨((-809, 5312, 6280), (-8000,
    -1975, 640), (1912, -6016, 5335)), 3, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0432 : BasePool := (.leaf ⟨((-6815, -4060, 2320), (4540,
    -6727, 1564), (1120, 2564, 7777)), 3, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0433 : BasePool := (.node gPool6p64_pool64_part_0431
    gPool6p64_pool64_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0434 : BasePool := (.node gPool6p64_pool64_part_0430
    gPool6p64_pool64_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0435 : BasePool := (.leaf ⟨((5695, -1240, -5860), (3352,
    7361, 1700), (4964, -3548, 5575)), 4, 1,
    1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0436 : BasePool := (.leaf ⟨((-2807, 6680, -3976), (5800,
    -1015, -5800), (-5176, -4760, -4343)), 4, 2, 6,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0437 : BasePool := (.node gPool6p64_pool64_part_0435
    gPool6p64_pool64_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0438 : BasePool := (.leaf ⟨((-5215, -4340, 4720), (5996,
    -1145, 5572), (-2272, 6940, 3871)), 4, 3,
    10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0439 : BasePool := (.leaf ⟨((6199, -4432, 3200), (3760,
    -55,
    -7360), (3968, 6976, 1975)), 4, 4, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0440 : BasePool := (.node gPool6p64_pool64_part_0438
    gPool6p64_pool64_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0441 : BasePool := (.node gPool6p64_pool64_part_0437
    gPool6p64_pool64_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0442 : BasePool := (.node gPool6p64_pool64_part_0434
    gPool6p64_pool64_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0443 : BasePool := (.node gPool6p64_pool64_part_0427
    gPool6p64_pool64_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0444 : BasePool := (.node gPool6p64_pool64_part_0412
    gPool6p64_pool64_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0445 : BasePool := (.leaf ⟨((8105, 88, -1616), (-1240,
    5641,
    -5912),
    (1040, 6040, 5545)), 4, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0446 : BasePool := (.leaf ⟨((1235, 6650, 4750), (8170,
    -893,
    -874), (-190,
    4826, -6707)), 2, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0447 : BasePool := (.node gPool6p64_pool64_part_0445
    gPool6p64_pool64_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0448 : BasePool := (.leaf ⟨((3385, -20, 7540), (-1340,
    -8135, 580), (7420,
    -1460, -3335)), 1, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0449 : BasePool := (.leaf ⟨((-6045, 1422, -5454), (5310,
    -1245, -6210), (-1890,
    -8046, -3)), 0, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0450 : BasePool := (.node gPool6p64_pool64_part_0448
    gPool6p64_pool64_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0451 : BasePool := (.node gPool6p64_pool64_part_0447
    gPool6p64_pool64_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0452 : BasePool := (.leaf ⟨((3555, 2610, 6990), (-7290,
    -435, 3870),
    (1590, -7830, 2115)), 0, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0453 : BasePool := (.leaf ⟨((-5687, -5216, -2960),
    (-5984,
    4663, 3280), (-400,
    4400, -6985)), 1, 1, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0454 : BasePool := (.node gPool6p64_pool64_part_0452
    gPool6p64_pool64_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0455 : BasePool := (.leaf ⟨((-7255, -3760, -1240),
    (-3632,
    7351, -1040),
    (1576, -368, -8105)), 1, 4, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0456 : BasePool := (.leaf ⟨((-185, 7540, 3380), (-5356,
    2465, -5792),
    (-6292, -2320, 4831)), 2, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0457 : BasePool := (.node gPool6p64_pool64_part_0455
    gPool6p64_pool64_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0458 : BasePool := (.node gPool6p64_pool64_part_0454
    gPool6p64_pool64_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0459 : BasePool := (.node gPool6p64_pool64_part_0451
    gPool6p64_pool64_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0460 : BasePool := (.leaf ⟨((-185, -7868, -2524),
    (-6020, -1601, 5432), (-5660, 1960, -5695)), 2, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0461 : BasePool := (.leaf ⟨((5281, 5708, 2800), (6100,
    -5575, -140), (1792, 2156, -7775)), 3, 1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0462 : BasePool := (.node gPool6p64_pool64_part_0460
    gPool6p64_pool64_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0463 : BasePool := (.leaf ⟨((-647, 7820, 2596), (-6700,
    -2015, 4400), (4796, -1760, 6497)), 3, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0464 : BasePool := (.leaf ⟨((-4985, 5660, 3380), (-6500,
    -4927,
    -1336), (1100, -3464, 7423)), 4, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0465 : BasePool := (.node gPool6p64_pool64_part_0463
    gPool6p64_pool64_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0466 : BasePool := (.node gPool6p64_pool64_part_0462
    gPool6p64_pool64_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0467 : BasePool := (.leaf ⟨((-7225, 3884, 1012),
    (3860, 7295, -440), (-1100, 88, -8191)), 2, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0468 : BasePool := (.leaf ⟨((-8095, 1232, -1124), (640,
    -2849, -7732), (-1540, -7660, 2695)), 2, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0469 : BasePool := (.node gPool6p64_pool64_part_0467
    gPool6p64_pool64_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0470 : BasePool := (.leaf ⟨((1289, 7048, -4120),
    (-440, -4105, -7160), (-8152, 1336, -265)), 3, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0471 : BasePool := (.leaf ⟨((5129, 6328, 1400), (-1400,
    2825, -7640), (-6328, 4504, 2825)), 3, 4, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0472 : BasePool := (.node gPool6p64_pool64_part_0470
    gPool6p64_pool64_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0473 : BasePool := (.node gPool6p64_pool64_part_0469
    gPool6p64_pool64_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0474 : BasePool := (.node gPool6p64_pool64_part_0466
    gPool6p64_pool64_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0475 : BasePool := (.node gPool6p64_pool64_part_0459
    gPool6p64_pool64_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0476 : BasePool := (.leaf ⟨((2345, 3640, -7040), (-6968,
    -2551, -3640), (-3776, 6968, 2345)), 4, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0477 : BasePool := (.leaf ⟨((-3169, 1792, 7420), (6160,
    5345, 1340), (-4508, 6044, -3385)), 4, 4, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0478 : BasePool := (.node gPool6p64_pool64_part_0476
    gPool6p64_pool64_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0479 : BasePool := (.leaf ⟨((5715, 2730, -5310), (-4830,
    6435, -1890), (3510, 4410, 6045)), 0, 0, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0480 : BasePool := (.leaf ⟨((265, 8200, 1000), (1000,
    -1025,
    8140), (8200, -140, -1025)), 1, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0481 : BasePool := (.node gPool6p64_pool64_part_0479
    gPool6p64_pool64_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0482 : BasePool := (.node gPool6p64_pool64_part_0478
    gPool6p64_pool64_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0483 : BasePool := (.leaf ⟨((5335, 640, 6280), (-2080,
    -7585, 2540), (5960, -3220, -4735)), 1, 0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0484 : BasePool := (.leaf ⟨((-2465, 6380, -4640), (7060,
    -385, -4280), (-3520, -5240, -5335)), 3, 0, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0485 : BasePool := (.node gPool6p64_pool64_part_0483
    gPool6p64_pool64_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0486 : BasePool := (.leaf ⟨((-4749, -2682, -6210), (5418,
    -6051, -1530), (-4050, -4950, 5235)), 0, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0487 : BasePool := (.leaf ⟨((6003, 5670, 354), (-5046,
    5085,
    4122), (2610, -3210, 7155)), 0, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0488 : BasePool := (.node gPool6p64_pool64_part_0486
    gPool6p64_pool64_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0489 : BasePool := (.node gPool6p64_pool64_part_0485
    gPool6p64_pool64_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0490 : BasePool := (.node gPool6p64_pool64_part_0482
    gPool6p64_pool64_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0491 : BasePool := (.leaf ⟨((3837, -6966, 2250), (-7290,
    -3405, 1890), (-666, -2862,
    -7725)), 0, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0492 : BasePool := (.leaf ⟨((6237, -5166, 1650), (-4830,
    -6435, -1890), (2466, 462,
    -7875)), 0, 4, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0493 : BasePool := (.node gPool6p64_pool64_part_0491
    gPool6p64_pool64_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0494 : BasePool := (.leaf ⟨((-5503, -6100, -904), (4780,
    -4985, 4540), (-3896,
    2500, 6847)), 1, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0495 : BasePool := (.leaf ⟨((3745, 340, 7360), (3892,
    6919,
    -2300), (-6256, 4508,
    2975)), 1, 4, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0496 : BasePool := (.node gPool6p64_pool64_part_0494
    gPool6p64_pool64_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0497 : BasePool := (.node gPool6p64_pool64_part_0493
    gPool6p64_pool64_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0498 : BasePool := (.leaf ⟨((6985, 400, -4400), (-2960,
    -5687, -5216),
    (-3280, 5984, -4663)), 1, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0499 : BasePool := (.leaf ⟨((-3905, -1340, 7160), (1156,
    -8135, -892),
    (7192, 580, 4031)), 2, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0500 : BasePool := (.node gPool6p64_pool64_part_0498
    gPool6p64_pool64_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0501 : BasePool := (.leaf ⟨((-7721, 1120, -2728), (-2272,
    2615, 7504),
    (1880, 7760, -2135)), 2, 2, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0502 : BasePool := (.leaf ⟨((6649, 4540, 1868), (-932,
    4255,
    -7024), (-4820,
    5440, 3935)), 2, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0503 : BasePool := (.node gPool6p64_pool64_part_0501
    gPool6p64_pool64_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0504 : BasePool := (.node gPool6p64_pool64_part_0500
    gPool6p64_pool64_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0505 : BasePool := (.node gPool6p64_pool64_part_0497
    gPool6p64_pool64_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0506 : BasePool := (.node gPool6p64_pool64_part_0490
    gPool6p64_pool64_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0507 : BasePool := (.node gPool6p64_pool64_part_0475
    gPool6p64_pool64_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0508 : BasePool := (.node gPool6p64_pool64_part_0444
    gPool6p64_pool64_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0509 : BasePool := (.node gPool6p64_pool64_part_0381
    gPool6p64_pool64_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p64_pool64_part_0510 : BasePool := (.node gPool6p64_pool64_part_0254
    gPool6p64_pool64_part_0509)

/-- Generated certificate root. -/
noncomputable def pool64 : BasePool := gPool6p64_pool64_part_0510

theorem pool64_ok : poolValid 19 29 dirs19 dirs29 pool64 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
