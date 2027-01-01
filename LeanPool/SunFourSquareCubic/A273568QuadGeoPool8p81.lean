/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p81 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool81` for the quad geo pool8p81 case. -/
noncomputable abbrev gPool8p81_pool81_part_0000 : BasePool := (.leaf ⟨((235, -9920, -1280), (-4928,
    -1229, 8620), (-8704, 428, -4915)), 1, 1, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0001 : BasePool := (.leaf ⟨((-5837, 4684, 6640), (-8116,
    -3763, -4480), (400, -8000, 5995)), 1, 1, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0002 : BasePool := (.node gPool8p81_pool81_part_0000
    gPool8p81_pool81_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0003 : BasePool := (.leaf ⟨((5611, -8240, -848),
    (7952, 5645, -2236), (2320, 580, 9715)), 1, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0004 : BasePool := (.leaf ⟨((-6733, 7340, 944), (-6740,
    -5555, -4880), (-3056, -3920, 8683)), 1, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0005 : BasePool := (.node gPool8p81_pool81_part_0003
    gPool8p81_pool81_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0006 : BasePool := (.node gPool8p81_pool81_part_0002
    gPool8p81_pool81_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0007 : BasePool := (.leaf ⟨((-7501, 5600,
    -3532), (-3968, -8075, -4376), (-5300, -1880, 8275)), 1, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0008 : BasePool := (.leaf ⟨((1669, 9220,
    3508), (-5908, -1915, 7844), (7900, -3380, 5125)), 1, 3, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0009 : BasePool := (.node gPool8p81_pool81_part_0007
    gPool8p81_pool81_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0010 : BasePool := (.leaf ⟨((781, 9892,
    -1280), (-9380, 1165, 3280), (3392, 944, 9365)), 1, 4, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0011 : BasePool := (.leaf ⟨((-4757, -8624, -1760),
    (-176, -1907, 9820), (-8800, 4700, 755)), 1, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0012 : BasePool := (.node gPool8p81_pool81_part_0010
    gPool8p81_pool81_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0013 : BasePool := (.node gPool8p81_pool81_part_0009
    gPool8p81_pool81_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0014 : BasePool := (.node gPool8p81_pool81_part_0006
    gPool8p81_pool81_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0015 : BasePool := (.leaf ⟨((2675, 8000, -5380), (-9472,
    3221, 80), (1796, 5072, 8435)), 1, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0016 : BasePool := (.leaf ⟨((5755,
    -7340, -3620), (-7748, -3461, -5300), (2636, 5852, -7675)), 1, 4, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0017 : BasePool := (.node gPool8p81_pool81_part_0015
    gPool8p81_pool81_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0018 : BasePool := (.leaf ⟨((-1525, 8600, 4880), (6248,
    -2989, 7220), (7664, 4148, -4915)), 1, 4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0019 : BasePool := (.leaf ⟨((-5075, -8600, -620), (-2552,
    811, 9640), (-8236, 5048, -2605)), 1, 4, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0020 : BasePool := (.node gPool8p81_pool81_part_0018
    gPool8p81_pool81_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0021 : BasePool := (.node gPool8p81_pool81_part_0017
    gPool8p81_pool81_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0022 : BasePool := (.leaf ⟨((-3091, -9412, 1400), (260,
    -1555, -9880), (9512, -3016, 725)), 1, 4, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0023 : BasePool := (.leaf ⟨((-2765, -3764, 8848), (-8780,
    -2765, -3920), (3920, -8848, -2539)), 1, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0024 : BasePool := (.node gPool8p81_pool81_part_0022
    gPool8p81_pool81_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0025 : BasePool := (.leaf ⟨((595, 9076, 4168), (-3980,
    4045,
    -8240), (-9160, -1168, 3851)), 1, 5, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0026 : BasePool := (.leaf ⟨((-3445, 7160, 6080), (-4040,
    4717, -7844), (-8480, -5156, 1267)), 1, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0027 : BasePool := (.node gPool8p81_pool81_part_0025
    gPool8p81_pool81_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0028 : BasePool := (.node gPool8p81_pool81_part_0024
    gPool8p81_pool81_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0029 : BasePool := (.node gPool8p81_pool81_part_0021
    gPool8p81_pool81_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0030 : BasePool := (.node gPool8p81_pool81_part_0014
    gPool8p81_pool81_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0031 : BasePool := (.leaf ⟨((5365, 8392, -944), (-8120,
    4819, -3308), (-2320, 2540,
    9395)), 1, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0032 : BasePool := (.leaf ⟨((-3115, 1064, -9448), (-5320,
    8045, 2660), (7880, 5852,
    -1939)), 1, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0033 : BasePool := (.node gPool8p81_pool81_part_0031
    gPool8p81_pool81_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0034 : BasePool := (.leaf ⟨((2005, 7960, -5720), (-9800,
    1747, -1004), (200, 5804,
    8147)), 1, 5, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0035 : BasePool := (.leaf ⟨((7315, -5528, -4004), (280,
    -5621, 8272), (-6820, -6160,
    -3955)), 1, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0036 : BasePool := (.node gPool8p81_pool81_part_0034
    gPool8p81_pool81_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0037 : BasePool := (.node gPool8p81_pool81_part_0033
    gPool8p81_pool81_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0038 : BasePool := (.leaf ⟨((7795, -2948, 5536), (-1540,
    7661, 6248),
    (-6080, -5720, 5515)), 1, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0039 : BasePool := (.leaf ⟨((4915, -6128, 6196), (-4880,
    -7829, -3872),
    (7220, -1120, -6835)), 1, 5, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0040 : BasePool := (.node gPool8p81_pool81_part_0038
    gPool8p81_pool81_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0041 : BasePool := (.leaf ⟨((6355, -4820, 6040), (-340,
    -7987,
    -6016), (7720, 3616, -5237)), 1, 5, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0042 : BasePool := (.leaf ⟨((-5645, 580, -8240), (-8260,
    -493,
    5624), (-80, 9976, 757)), 1, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0043 : BasePool := (.node gPool8p81_pool81_part_0041
    gPool8p81_pool81_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0044 : BasePool := (.node gPool8p81_pool81_part_0040
    gPool8p81_pool81_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0045 : BasePool := (.node gPool8p81_pool81_part_0037
    gPool8p81_pool81_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0046 : BasePool := (.leaf ⟨((1165, 9472, 3004),
    (8480, 629, -5272), (-5180, 3160, -7955)), 1, 6, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0047 : BasePool := (.leaf ⟨((7795, -6080, 1540),
    (-1280, -3947, -9104), (6140, 6896, -3853)), 1, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0048 : BasePool := (.node gPool8p81_pool81_part_0046
    gPool8p81_pool81_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0049 : BasePool := (.leaf ⟨((-9275, 3748,
    -164), (-3700, -9211, -1252), (-620, -1100, 9925)), 1, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0050 : BasePool := (.leaf ⟨((-8435, 3292,
    -4256), (-2980, 3731, 8792), (4480, 8680, -2165)), 1, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0051 : BasePool := (.node gPool8p81_pool81_part_0049
    gPool8p81_pool81_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0052 : BasePool := (.node gPool8p81_pool81_part_0048
    gPool8p81_pool81_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0053 : BasePool := (.leaf ⟨((-1165, -8284, -5488), (9820,
    -1805, 640), (-1520, -5312, 8341)), 1, 6, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0054 : BasePool := (.leaf ⟨((-7685, 5452, 3364), (-4220,
    -8261, 3748), (4820, 1460, 8645)), 1, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0055 : BasePool := (.node gPool8p81_pool81_part_0053
    gPool8p81_pool81_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0056 : BasePool := (.leaf ⟨((-755, 9820, -1760), (-4700,
    -1907, -8624), (-8800, 176, 4757)), 1, 6, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0057 : BasePool := (.leaf ⟨((-7853, 1396, -6040), (-6196,
    -1453, 7720), (200, 9800, 2005)), 2, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0058 : BasePool := (.node gPool8p81_pool81_part_0056
    gPool8p81_pool81_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0059 : BasePool := (.node gPool8p81_pool81_part_0055
    gPool8p81_pool81_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0060 : BasePool := (.node gPool8p81_pool81_part_0052
    gPool8p81_pool81_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0061 : BasePool := (.node gPool8p81_pool81_part_0045
    gPool8p81_pool81_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0062 : BasePool := (.node gPool8p81_pool81_part_0030
    gPool8p81_pool81_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0063 : BasePool := (.leaf ⟨((8491, -2312, 4760), (-4760,
    595, 8780), (-2312,
    -9716, -595)), 2, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0064 : BasePool := (.leaf ⟨((6733, -3056, 6740), (944,
    -8683, -4880), (7340, 3920,
    -5555)), 2, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0065 : BasePool := (.node gPool8p81_pool81_part_0063
    gPool8p81_pool81_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0066 : BasePool := (.leaf ⟨((6293, -6976, -3440), (7424,
    6707, -20), (2320, -2540,
    9395)), 2, 1, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0067 : BasePool := (.leaf ⟨((-1715, 9580, -2320), (-8852,
    -461, 4640), (4336, 2848,
    8555)), 2, 1, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0068 : BasePool := (.node gPool8p81_pool81_part_0066
    gPool8p81_pool81_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0069 : BasePool := (.node gPool8p81_pool81_part_0065
    gPool8p81_pool81_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0070 : BasePool := (.leaf ⟨((-3115, 7880, 5320), (9448,
    1939, 2660), (1064,
    5852, -8045)), 2, 1, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0071 : BasePool := (.leaf ⟨((965, -8380, 5380), (-8788,
    -3259, -3500), (4684,
    -4388, -7675)), 2, 1, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0072 : BasePool := (.node gPool8p81_pool81_part_0070
    gPool8p81_pool81_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0073 : BasePool := (.leaf ⟨((-725, -8120, -5800), (4376,
    -5485, 7132),
    (-8968, -2020, 3949)), 2, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0074 : BasePool := (.leaf ⟨((205, -7280, 6860), (8624,
    3605,
    3568), (-5068,
    5840, 6349)), 2, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0075 : BasePool := (.node gPool8p81_pool81_part_0073
    gPool8p81_pool81_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0076 : BasePool := (.node gPool8p81_pool81_part_0072
    gPool8p81_pool81_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0077 : BasePool := (.node gPool8p81_pool81_part_0069
    gPool8p81_pool81_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0078 : BasePool := (.leaf ⟨((3763, -8000, -4684), (-4480,
    -5995, 6640), (-8116, -400, -5837)), 2, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0079 : BasePool := (.leaf ⟨((365, 3620, -9320), (-356,
    9325,
    3608), (9992, 200, 469)), 2, 3, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0080 : BasePool := (.node gPool8p81_pool81_part_0078
    gPool8p81_pool81_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0081 : BasePool := (.leaf ⟨((-2821, 6380, -7172), (-1628,
    -7685,
    -6196), (-9460, -580, 3205)), 2, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0082 : BasePool := (.leaf ⟨((109, 9820, -1912), (-7588,
    -1165,
    -6416), (-6520, 1520, 7435)), 2, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0083 : BasePool := (.node gPool8p81_pool81_part_0081
    gPool8p81_pool81_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0084 : BasePool := (.node gPool8p81_pool81_part_0080
    gPool8p81_pool81_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0085 : BasePool := (.leaf ⟨((-827, 9580, -2764),
    (2020, -2555, -9460), (-9764, -1340, -1723)), 2, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0086 : BasePool := (.leaf ⟨((1067, -9640, -2456),
    (-5240, 1555, -8380), (8456, 2180, -4883)), 2, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0087 : BasePool := (.node gPool8p81_pool81_part_0085
    gPool8p81_pool81_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0088 : BasePool := (.leaf ⟨((-685, 8180,
    -5720), (7052, -3661, -6080), (-7064, -4448, -5515)), 2, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0089 : BasePool := (.leaf ⟨((2059, 7888,
    -5800), (-8240, -1805, -5380), (-5288, 5884, 6125)), 2, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0090 : BasePool := (.node gPool8p81_pool81_part_0088
    gPool8p81_pool81_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0091 : BasePool := (.node gPool8p81_pool81_part_0087
    gPool8p81_pool81_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0092 : BasePool := (.node gPool8p81_pool81_part_0084
    gPool8p81_pool81_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0093 : BasePool := (.node gPool8p81_pool81_part_0077
    gPool8p81_pool81_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0094 : BasePool := (.leaf ⟨((-5165, -6380, 5720), (748,
    -6989, -7120), (8536, -3248, 4085)), 2, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0095 : BasePool := (.leaf ⟨((6971, -1828, 6940), (6700,
    5125, -5380), (-2572, 8396, 4795)), 2, 4, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0096 : BasePool := (.node gPool8p81_pool81_part_0094
    gPool8p81_pool81_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0097 : BasePool := (.leaf ⟨((-9901, 1268, -680), (140,
    5555,
    8320), (1432, 8224, -5515)), 2, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0098 : BasePool := (.leaf ⟨((7547, -6196, -2180), (6404,
    6203, 4540), (-1460, -4820, 8645)), 2, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0099 : BasePool := (.node gPool8p81_pool81_part_0097
    gPool8p81_pool81_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0100 : BasePool := (.node gPool8p81_pool81_part_0096
    gPool8p81_pool81_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0101 : BasePool := (.leaf ⟨((6227, 7064, -3380), (7336,
    -6773, -640), (-2740, -2080, -9395)), 2, 4, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0102 : BasePool := (.leaf ⟨((4403, -7504, -4940), (1904,
    -4597, 8680), (-8780, -4760, -595)), 2, 4, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0103 : BasePool := (.node gPool8p81_pool81_part_0101
    gPool8p81_pool81_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0104 : BasePool := (.leaf ⟨((2605, -6740, 6920), (-1772,
    -7379, -6520), (9496, 472, -3115)), 2, 4,
    16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0105 : BasePool := (.leaf ⟨((-4235, 7480, 5120), (-8312,
    -5459, 1100), (3616, -3788, 8525)), 2, 4, 20,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0106 : BasePool := (.node gPool8p81_pool81_part_0104
    gPool8p81_pool81_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0107 : BasePool := (.node gPool8p81_pool81_part_0103
    gPool8p81_pool81_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0108 : BasePool := (.node gPool8p81_pool81_part_0100
    gPool8p81_pool81_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0109 : BasePool := (.leaf ⟨((-3973, 9164, 580), (3164,
    773,
    9460), (8620, 3940,
    -3205)), 2, 4, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0110 : BasePool := (.leaf ⟨((395, 3968, -9176), (-4960,
    8051, 3268), (8680, 4420, 2285)),
    2, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0111 : BasePool := (.node gPool8p81_pool81_part_0109
    gPool8p81_pool81_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0112 : BasePool := (.leaf ⟨((8555, -4192, -3056), (-4640,
    -8819, -892), (-2320, 2180,
    -9485)), 2, 5, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0113 : BasePool := (.leaf ⟨((-5755, 5972, 5596), (260,
    6971,
    -7172), (-8180, -3980,
    -4165)), 2, 5, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0114 : BasePool := (.node gPool8p81_pool81_part_0112
    gPool8p81_pool81_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0115 : BasePool := (.node gPool8p81_pool81_part_0111
    gPool8p81_pool81_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0116 : BasePool := (.leaf ⟨((-2285, -9176, -3268), (8680,
    -395, -4960),
    (4420, -3968, 8051)), 2, 5, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0117 : BasePool := (.leaf ⟨((3245, 7400, -5900), (-4760,
    6667, 5744), (8180,
    944, 5683)), 2, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0118 : BasePool := (.node gPool8p81_pool81_part_0116
    gPool8p81_pool81_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0119 : BasePool := (.leaf ⟨((-5125, 6548, -5564), (7900,
    6139, -52), (3380,
    -4420, -8315)), 2, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0120 : BasePool := (.leaf ⟨((-1165, -5488, 8284), (-1520,
    8341, 5312), (-9820,
    -640, -1805)), 2, 6, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0121 : BasePool := (.node gPool8p81_pool81_part_0119
    gPool8p81_pool81_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0122 : BasePool := (.node gPool8p81_pool81_part_0118
    gPool8p81_pool81_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0123 : BasePool := (.node gPool8p81_pool81_part_0115
    gPool8p81_pool81_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0124 : BasePool := (.node gPool8p81_pool81_part_0108
    gPool8p81_pool81_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0125 : BasePool := (.node gPool8p81_pool81_part_0093
    gPool8p81_pool81_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0126 : BasePool := (.node gPool8p81_pool81_part_0062
    gPool8p81_pool81_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0127 : BasePool := (.leaf ⟨((7085,
    -4684, -5288), (-5620, -8275, -200), (-4280, 3112, -8491)), 2, 6, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0128 : BasePool := (.leaf ⟨((5075,
    -2900, 8120), (5332, -6349, -5600), (6776, 7168, -1675)), 3, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0129 : BasePool := (.node gPool8p81_pool81_part_0127
    gPool8p81_pool81_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0130 : BasePool := (.leaf ⟨((7685,
    -4820, 4220), (-4292, 1019, 8980), (-4756, -8708, -1285)), 3, 1, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0131 : BasePool := (.leaf ⟨((9901, -232,
    1420), (-1400, 725, 9880), (-332, -9976, 685)), 3, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0132 : BasePool := (.node gPool8p81_pool81_part_0130
    gPool8p81_pool81_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0133 : BasePool := (.node gPool8p81_pool81_part_0129
    gPool8p81_pool81_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0134 : BasePool := (.leaf ⟨((-9997,
    304, 260), (304, 1547, 9880), (260, 9880, -1555)), 3, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0135 : BasePool := (.leaf ⟨((-109, -9512,
    -3100), (9800, -725, 1880), (-2012, -3016, 9325)), 3, 1, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0136 : BasePool := (.node gPool8p81_pool81_part_0134
    gPool8p81_pool81_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0137 : BasePool := (.leaf ⟨((-133, 4156,
    -9100), (-5644, 7483, 3500), (8260, 5180, 2245)), 3, 1, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0138 : BasePool := (.leaf ⟨((-7021, -6428, 3080),
    (6820, -7315, 280), (2072, 2296, 9515)), 3, 1, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0139 : BasePool := (.node gPool8p81_pool81_part_0137
    gPool8p81_pool81_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0140 : BasePool := (.node gPool8p81_pool81_part_0136
    gPool8p81_pool81_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0141 : BasePool := (.node gPool8p81_pool81_part_0133
    gPool8p81_pool81_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0142 : BasePool := (.leaf ⟨((-3661, -4448, 8180), (6080,
    5515, 5720), (-7052, 7064, 685)), 3, 1, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0143 : BasePool := (.leaf ⟨((-8077, 5764, 1280), (-5636,
    -8173, 1240), (1760, 280, 9845)), 3, 1, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0144 : BasePool := (.node gPool8p81_pool81_part_0142
    gPool8p81_pool81_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0145 : BasePool := (.leaf ⟨((4909, -8680, -812), (4088,
    3115, -8584), (7700, 3880, 5075)), 3, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0146 : BasePool := (.leaf ⟨((-4883,
    -8380, -2456), (-2180, -1555, 9640), (-8456, 5240, -1067)), 3, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0147 : BasePool := (.node gPool8p81_pool81_part_0145
    gPool8p81_pool81_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0148 : BasePool := (.node gPool8p81_pool81_part_0144
    gPool8p81_pool81_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0149 : BasePool := (.leaf ⟨((5075, -6380, -5800), (-4204,
    4045, -8128), (7528, 6560, -629)), 3, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0150 : BasePool := (.leaf ⟨((-6931, 580, -7192), (7108,
    -1165, -6944), (-1240, -9920, 395)), 3, 3, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0151 : BasePool := (.node gPool8p81_pool81_part_0149
    gPool8p81_pool81_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0152 : BasePool := (.leaf ⟨((-1477, -8780, -4564), (2980,
    -4795, 8260), (-9436, -140, 3323)), 3, 3, 23,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0153 : BasePool := (.leaf ⟨((6643, -6724, 3280), (-6724,
    -3443, 6560), (-3280, -6560, -6805)), 3, 4, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0154 : BasePool := (.node gPool8p81_pool81_part_0152
    gPool8p81_pool81_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0155 : BasePool := (.node gPool8p81_pool81_part_0151
    gPool8p81_pool81_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0156 : BasePool := (.node gPool8p81_pool81_part_0148
    gPool8p81_pool81_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0157 : BasePool := (.node gPool8p81_pool81_part_0141
    gPool8p81_pool81_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0158 : BasePool := (.leaf ⟨((4915, -8620, -1280), (428,
    -1229, 9920),
    (-8704, -4928, -235)), 3, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0159 : BasePool := (.leaf ⟨((-5459, 8312, -1100), (-7480,
    -4235, 5120),
    (3788, 3616, 8525)), 3, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0160 : BasePool := (.node gPool8p81_pool81_part_0158
    gPool8p81_pool81_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0161 : BasePool := (.leaf ⟨((-3245, 7400, -5900), (-6520,
    2773, 7064),
    (6860, 6136, 3923)), 3, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0162 : BasePool := (.leaf ⟨((-1555, 9724, -1768), (4420,
    2285, 8680), (8840,
    568, -4651)), 3, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0163 : BasePool := (.node gPool8p81_pool81_part_0161
    gPool8p81_pool81_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0164 : BasePool := (.node gPool8p81_pool81_part_0160
    gPool8p81_pool81_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0165 : BasePool := (.leaf ⟨((365, 5284, -8488), (-7780,
    5485, 3080),
    (6280, 6488, 4309)), 3, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0166 : BasePool := (.leaf ⟨((2885, -7676, 5732), (4180,
    6395, 6460), (-8620,
    532, 5051)), 3, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0167 : BasePool := (.node gPool8p81_pool81_part_0165
    gPool8p81_pool81_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0168 : BasePool := (.leaf ⟨((-4805, -7780, 4060), (-5620,
    -827, -8236),
    (6740, -6236, -3973)), 3, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0169 : BasePool := (.leaf ⟨((8845, -4060, 2320), (3620,
    2803, -8896), (2960,
    8704, 3947)), 3, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0170 : BasePool := (.node gPool8p81_pool81_part_0168
    gPool8p81_pool81_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0171 : BasePool := (.node gPool8p81_pool81_part_0167
    gPool8p81_pool81_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0172 : BasePool := (.node gPool8p81_pool81_part_0164
    gPool8p81_pool81_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0173 : BasePool := (.leaf ⟨((-4205, 8120, 4060), (-8680,
    -4907, 824), (2660, -3176, 9107)), 3, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0174 : BasePool := (.leaf ⟨((1925, -9716, 1412), (9380,
    2245,
    2660), (-2900, 812, 9541)), 3, 5, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0175 : BasePool := (.node gPool8p81_pool81_part_0173
    gPool8p81_pool81_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0176 : BasePool := (.leaf ⟨((965, 9748, 2036), (5380,
    1211,
    -8348), (-8380, 1900, -5125)), 3, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0177 : BasePool := (.leaf ⟨((5075, -6776, -5332), (8120,
    1675,
    5600), (-2900, -7168, 6349)), 3, 6, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0178 : BasePool := (.node gPool8p81_pool81_part_0176
    gPool8p81_pool81_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0179 : BasePool := (.node gPool8p81_pool81_part_0175
    gPool8p81_pool81_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0180 : BasePool := (.leaf ⟨((1165, -9892, -944),
    (9380, 781, 3392), (-3280, -1280, 9365)), 3, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0181 : BasePool := (.leaf ⟨((-9365, 944, -3392), (-3280,
    1165, 9380), (1280, 9892, -781)), 3, 6, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0182 : BasePool := (.node gPool8p81_pool81_part_0180
    gPool8p81_pool81_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0183 : BasePool := (.leaf ⟨((9205, -3112, -2384), (3160,
    9491, -188), (2320, -580, 9715)), 3, 6, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0184 : BasePool := (.leaf ⟨((-1555, -9656, 2108), (7480,
    245,
    6640), (-6460, 2608, 7181)), 3, 6, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0185 : BasePool := (.node gPool8p81_pool81_part_0183
    gPool8p81_pool81_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0186 : BasePool := (.node gPool8p81_pool81_part_0182
    gPool8p81_pool81_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0187 : BasePool := (.node gPool8p81_pool81_part_0179
    gPool8p81_pool81_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0188 : BasePool := (.node gPool8p81_pool81_part_0172
    gPool8p81_pool81_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0189 : BasePool := (.node gPool8p81_pool81_part_0157
    gPool8p81_pool81_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0190 : BasePool := (.leaf ⟨((-4165, -8180, -3980), (5596,
    -5755, 5972), (-7172, 260, 6971)), 4, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0191 : BasePool := (.leaf ⟨((3923, -6860, 6136), (5900,
    -3245, -7400), (7064, 6520, 2773)), 4, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0192 : BasePool := (.node gPool8p81_pool81_part_0190
    gPool8p81_pool81_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0193 : BasePool := (.leaf ⟨((3323, -140, 9436), (-8260,
    4795, 2980), (-4564, -8780, 1477)), 4, 3, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0194 : BasePool := (.leaf ⟨((8845, -4480, 1340), (-1856,
    -5995, -7792), (4292, 6640, -6131)), 4, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0195 : BasePool := (.node gPool8p81_pool81_part_0193
    gPool8p81_pool81_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0196 : BasePool := (.node gPool8p81_pool81_part_0192
    gPool8p81_pool81_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0197 : BasePool := (.leaf ⟨((7955, -4220, 4360), (4484,
    -755, -8912), (4088, 9040, 1291)), 4, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0198 : BasePool := (.leaf ⟨((-6835, 1120, -7220), (-4864,
    -8075, 3352), (-5452, 5800, 6061)), 4, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0199 : BasePool := (.node gPool8p81_pool81_part_0197
    gPool8p81_pool81_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0200 : BasePool := (.leaf ⟨((1613, 7216, -6740), (-4816,
    -5387, -6920), (-8620, 4360, 2605)), 4, 4, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0201 : BasePool := (.leaf ⟨((-563, -8716, 4880), (-9716,
    1613, 1760), (-2320, -4640, -8555)), 4, 4, 5,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0202 : BasePool := (.node gPool8p81_pool81_part_0200
    gPool8p81_pool81_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0203 : BasePool := (.node gPool8p81_pool81_part_0199
    gPool8p81_pool81_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0204 : BasePool := (.node gPool8p81_pool81_part_0196
    gPool8p81_pool81_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0205 : BasePool := (.leaf ⟨((2797, 4904, -8260), (4696,
    -8203, -3280), (-8380,
    -2960, -4595)), 4, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0206 : BasePool := (.leaf ⟨((4717, 7844, 4040), (-5156,
    -1267, 8480), (7160, -6080,
    3445)), 4, 4, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0207 : BasePool := (.node gPool8p81_pool81_part_0205
    gPool8p81_pool81_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0208 : BasePool := (.leaf ⟨((-3149, 9332, 1760), (9460,
    3245, -280), (-832, 1576,
    -9845)), 4, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0209 : BasePool := (.leaf ⟨((7885, -5680, -2380), (4432,
    2549, 8600), (-4276, -7832,
    4525)), 4, 4, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0210 : BasePool := (.node gPool8p81_pool81_part_0208
    gPool8p81_pool81_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0211 : BasePool := (.node gPool8p81_pool81_part_0207
    gPool8p81_pool81_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0212 : BasePool := (.leaf ⟨((-7181, 608, -6940), (4960,
    7445, -4480),
    (4892, -6656, -5645)), 4, 4, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0213 : BasePool := (.leaf ⟨((5125, -1828, 8396), (-6700,
    -6971, 2572),
    (5380, -6940, -4795)), 4, 5, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0214 : BasePool := (.node gPool8p81_pool81_part_0212
    gPool8p81_pool81_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0215 : BasePool := (.leaf ⟨((5645, -6560, 5020), (-4480,
    2677,
    8536), (-6940, -7064, -1427)), 4, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0216 : BasePool := (.leaf ⟨((-3245, 2600, -9100), (5720,
    8203, 304),
    (7540, -5104, -4147)), 4, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0217 : BasePool := (.node gPool8p81_pool81_part_0215
    gPool8p81_pool81_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0218 : BasePool := (.node gPool8p81_pool81_part_0214
    gPool8p81_pool81_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0219 : BasePool := (.node gPool8p81_pool81_part_0211
    gPool8p81_pool81_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0220 : BasePool := (.node gPool8p81_pool81_part_0204
    gPool8p81_pool81_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0221 : BasePool := (.leaf ⟨((9005, -3500,
    -2600), (-20, 5933, -8056), (4360, 7256, 5333)), 4, 5, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0222 : BasePool := (.leaf ⟨((-9605, 452, -2764),
    (-340, -9989, -452), (-2780, -340, 9605)), 4, 5, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0223 : BasePool := (.node gPool8p81_pool81_part_0221
    gPool8p81_pool81_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0224 : BasePool := (.leaf ⟨((-5075, -8236,
    2552), (8620, -4915, 1280), (200, 2848, 9589)), 4, 5, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0225 : BasePool := (.leaf ⟨((7445, -6656, -608),
    (4480, 5645, -6940), (4960, 4892, 7181)), 4, 5, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0226 : BasePool := (.node gPool8p81_pool81_part_0224
    gPool8p81_pool81_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0227 : BasePool := (.node gPool8p81_pool81_part_0223
    gPool8p81_pool81_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0228 : BasePool := (.leaf ⟨((-8645,
    2180, -4540), (1460, -7547, -6404), (-4820, -6196, 6203)), 4, 6, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0229 : BasePool := (.leaf ⟨((8645, -4940,
    -980), (2980, 6587, -6916), (4060, 5684, 7163)), 4, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0230 : BasePool := (.node gPool8p81_pool81_part_0228
    gPool8p81_pool81_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0231 : BasePool := (.leaf ⟨((4885, 6752,
    -5536), (2080, 5261, 8252), (8480, -5180, 1165)), 4, 6, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0232 : BasePool := (.leaf ⟨((8845, -4480, 1340),
    (-4640, -8053, 3704), (-580, -3896, -9197)), 4, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0233 : BasePool := (.node gPool8p81_pool81_part_0231
    gPool8p81_pool81_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0234 : BasePool := (.node gPool8p81_pool81_part_0230
    gPool8p81_pool81_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0235 : BasePool := (.node gPool8p81_pool81_part_0227
    gPool8p81_pool81_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0236 : BasePool := (.leaf ⟨((-1555, 9724, 1768), (4420,
    2285, -8680), (-8840, -568, -4651)), 4, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0237 : BasePool := (.leaf ⟨((4205, 4060, -8120), (-4060,
    -7163, -5684), (-8120, 5684, -1363)), 4, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0238 : BasePool := (.node gPool8p81_pool81_part_0236
    gPool8p81_pool81_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0239 : BasePool := (.leaf ⟨((-5165, 7480, 4180), (7480,
    1555, 6460), (4180, 6460, -6395)), 1, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0240 : BasePool := (.leaf ⟨((5577, -3150, -7686), (1386,
    -8775, 4602), (-8190, -3630, -4455)), 0, 3, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0241 : BasePool := (.node gPool8p81_pool81_part_0239
    gPool8p81_pool81_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0242 : BasePool := (.node gPool8p81_pool81_part_0238
    gPool8p81_pool81_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0243 : BasePool := (.leaf ⟨((-2199, -7218, 6570), (6282,
    -6201, -4710), (7470, 3090, 5895)), 0, 4, 24,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0244 : BasePool := (.leaf ⟨((-4597, 5096, 7280), (-5096,
    5203, -6860), (-7280, -6860, 205)), 1, 4, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0245 : BasePool := (.node gPool8p81_pool81_part_0243
    gPool8p81_pool81_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0246 : BasePool := (.leaf ⟨((2059, 8488, -4880), (-5800,
    5075, 6380), (7888, 1516, 5965)), 1, 4, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0247 : BasePool := (.leaf ⟨((-6989, 5452, -4640), (2380,
    7885, 5680), (6752, 2864, -6805)), 1, 4, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0248 : BasePool := (.node gPool8p81_pool81_part_0246
    gPool8p81_pool81_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0249 : BasePool := (.node gPool8p81_pool81_part_0245
    gPool8p81_pool81_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0250 : BasePool := (.node gPool8p81_pool81_part_0242
    gPool8p81_pool81_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0251 : BasePool := (.node gPool8p81_pool81_part_0235
    gPool8p81_pool81_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0252 : BasePool := (.node gPool8p81_pool81_part_0220
    gPool8p81_pool81_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0253 : BasePool := (.node gPool8p81_pool81_part_0189
    gPool8p81_pool81_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0254 : BasePool := (.node gPool8p81_pool81_part_0126
    gPool8p81_pool81_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0255 : BasePool := (.leaf ⟨((2165, 8792, 4256), (-8680,
    3731,
    -3292), (-4480, -2980, 8435)), 1, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0256 : BasePool := (.leaf ⟨((955, -620, 9940), (9820,
    1723,
    -836),
    (-1660, 9836, 773)), 1, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0257 : BasePool := (.node gPool8p81_pool81_part_0255
    gPool8p81_pool81_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0258 : BasePool := (.leaf ⟨((2995, 8800, 3700), (-9440,
    3307, -224),
    (-1420, -3424, 9293)), 1, 5, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0259 : BasePool := (.leaf ⟨((1915, -2828, -9404), (9820,
    571, 1828), (20,
    -9580, 2885)), 1, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0260 : BasePool := (.node gPool8p81_pool81_part_0258
    gPool8p81_pool81_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0261 : BasePool := (.node gPool8p81_pool81_part_0257
    gPool8p81_pool81_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0262 : BasePool := (.leaf ⟨((4795, -8780, -140), (2980,
    1477,
    9436), (-8260, -4564, 3323)), 1, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0263 : BasePool := (.leaf ⟨((3245, -2380, -9160), (-1100,
    9523,
    -2864), (9400, 1936, 2827)), 1, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0264 : BasePool := (.node gPool8p81_pool81_part_0262
    gPool8p81_pool81_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0265 : BasePool := (.leaf ⟨((1915, -9404, -2828), (20,
    2885,
    -9580), (9820, 1828, 571)), 1, 6, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0266 : BasePool := (.leaf ⟨((-955, 6860, 7220), (-6460,
    -5947, 4796),
    (7580, -4204, 4997)), 1, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0267 : BasePool := (.node gPool8p81_pool81_part_0265
    gPool8p81_pool81_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0268 : BasePool := (.node gPool8p81_pool81_part_0264
    gPool8p81_pool81_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0269 : BasePool := (.node gPool8p81_pool81_part_0261
    gPool8p81_pool81_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0270 : BasePool := (.leaf ⟨((-6131, 7708, 1760),
    (7780, 5485, 3080), (1408, 3256, -9355)), 2, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0271 : BasePool := (.leaf ⟨((-6149, -7868, 620), (-3380,
    1915, -9220), (7132, -5876, -3835)), 2, 4, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0272 : BasePool := (.node gPool8p81_pool81_part_0270
    gPool8p81_pool81_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0273 : BasePool := (.leaf ⟨((-3451, -8932, -2900),
    (2900, 1925, -9380), (8932, -4076, 1925)), 2, 4, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0274 : BasePool := (.leaf ⟨((-3445, 4040, -8480),
    (-7160, 4717, 5156), (6080, 7844, 1267)), 2, 5, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0275 : BasePool := (.node gPool8p81_pool81_part_0273
    gPool8p81_pool81_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0276 : BasePool := (.node gPool8p81_pool81_part_0272
    gPool8p81_pool81_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0277 : BasePool := (.leaf ⟨((7795, -2204,
    -5872), (1180, 9715, -2080), (6160, 928, 7829)), 2, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0278 : BasePool := (.leaf ⟨((-3341, 5600, 7588),
    (8512, -1675, 4984), (4060, 8120, -4205)), 3, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0279 : BasePool := (.node gPool8p81_pool81_part_0277
    gPool8p81_pool81_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0280 : BasePool := (.leaf ⟨((-1453, 7720,
    -6196), (9800, 2005, 200), (1396, -6040, -7853)), 3, 3, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0281 : BasePool := (.leaf ⟨((-8315, -5380, 1420),
    (5524, -7675, 3268), (-668, 3500, 9349)), 3, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0282 : BasePool := (.node gPool8p81_pool81_part_0280
    gPool8p81_pool81_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0283 : BasePool := (.node gPool8p81_pool81_part_0279
    gPool8p81_pool81_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0284 : BasePool := (.node gPool8p81_pool81_part_0276
    gPool8p81_pool81_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0285 : BasePool := (.node gPool8p81_pool81_part_0269
    gPool8p81_pool81_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0286 : BasePool := (.leaf ⟨((-5075, -8620, -200), (-4756,
    2605, 8408), (-7192, 4360, -5419)), 3, 3, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0287 : BasePool := (.leaf ⟨((-251, 9068, -4220), (1180,
    -4165, -9020), (-9932, -724, -965)), 3, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0288 : BasePool := (.node gPool8p81_pool81_part_0286
    gPool8p81_pool81_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0289 : BasePool := (.leaf ⟨((5755, 8060, 1420), (-6388,
    5509, -5380), (-5116, 2188, 8315)), 3, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0290 : BasePool := (.leaf ⟨((5365, -7888, 3016), (3920,
    5491, 7388), (-7480, -2780, 6035)), 3, 5, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0291 : BasePool := (.node gPool8p81_pool81_part_0289
    gPool8p81_pool81_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0292 : BasePool := (.node gPool8p81_pool81_part_0288
    gPool8p81_pool81_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0293 : BasePool := (.leaf ⟨((-5555, 6740, 4880), (-1708,
    4819, -8600), (-8144, -5608, -1525)), 4,
    4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0294 : BasePool := (.leaf ⟨((6541, -5788, 4880), (2660,
    7795, 5680), (-7088, -2416, 6635)), 4, 4, 20,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0295 : BasePool := (.node gPool8p81_pool81_part_0293
    gPool8p81_pool81_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0296 : BasePool := (.leaf ⟨((6355, 6380, -4360), (1940,
    4147, 8896), (7480, -6496, 1397)), 4, 5, 22,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0297 : BasePool := (.leaf ⟨((-1065, 9846, -1422), (7470,
    -153, -6654), (-6570, -1770, -7335)), 0, 5, 2,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0298 : BasePool := (.node gPool8p81_pool81_part_0296
    gPool8p81_pool81_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0299 : BasePool := (.node gPool8p81_pool81_part_0295
    gPool8p81_pool81_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0300 : BasePool := (.node gPool8p81_pool81_part_0292
    gPool8p81_pool81_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0301 : BasePool := (.leaf ⟨((8725, -3664, 3248), (-4880,
    -5965, 6380), (-400, -7148,
    -6989)), 4, 5, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0302 : BasePool := (.leaf ⟨((8645, 4468, -2324), (4060,
    -3451, 8468), (2980, -8260,
    -4795)), 4, 6, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0303 : BasePool := (.node gPool8p81_pool81_part_0301
    gPool8p81_pool81_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0304 : BasePool := (.leaf ⟨((-9715, -580, -2320), (-188,
    -9491, 3160), (-2384,
    3112, 9205)), 1, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0305 : BasePool := (.leaf ⟨((-1069, -1708, 9800), (-9940,
    -205, -1120), (392, -9856,
    -1675)), 1, 4, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0306 : BasePool := (.node gPool8p81_pool81_part_0304
    gPool8p81_pool81_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0307 : BasePool := (.node gPool8p81_pool81_part_0303
    gPool8p81_pool81_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0308 : BasePool := (.leaf ⟨((-6157, -4924, 6160), (-7876,
    3443, -5120),
    (400, -8000, -5995)), 2, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0309 : BasePool := (.leaf ⟨((1555, 8060, -5720), (7748,
    -4589, -4360),
    (-6136, -3752, -6955)), 3, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0310 : BasePool := (.node gPool8p81_pool81_part_0308
    gPool8p81_pool81_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0311 : BasePool := (.leaf ⟨((-2675, 1796, -9472), (5380,
    8435,
    80), (8000, -5072, -3221)), 4, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0312 : BasePool := (.leaf ⟨((595, -8680, 4940), (4760,
    4597,
    7504),
    (-8780, 1904, 4403)), 4, 6, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0313 : BasePool := (.node gPool8p81_pool81_part_0311
    gPool8p81_pool81_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0314 : BasePool := (.node gPool8p81_pool81_part_0310
    gPool8p81_pool81_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0315 : BasePool := (.node gPool8p81_pool81_part_0307
    gPool8p81_pool81_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0316 : BasePool := (.node gPool8p81_pool81_part_0300
    gPool8p81_pool81_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0317 : BasePool := (.node gPool8p81_pool81_part_0285
    gPool8p81_pool81_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0318 : BasePool := (.leaf ⟨((-1593,
    2874, 9450), (7710, 6345, -630), (-6174, 7182, -3225)), 0, 4, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0319 : BasePool := (.leaf ⟨((3255, -9342,
    1494), (-9270, -3465, -1470), (1890, -906, -9783)), 0, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0320 : BasePool := (.node gPool8p81_pool81_part_0318
    gPool8p81_pool81_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0321 : BasePool := (.leaf ⟨((-5611,
    -3952, 7280), (-5200, 8525, 620), (-6448, -3436, -6835)), 1, 4, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0322 : BasePool := (.leaf ⟨((-763,
    -1516, -9860), (6884, -7237, 580), (-7220, -6740, 1595)), 2, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0323 : BasePool := (.node gPool8p81_pool81_part_0321
    gPool8p81_pool81_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0324 : BasePool := (.node gPool8p81_pool81_part_0320
    gPool8p81_pool81_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0325 : BasePool := (.leaf ⟨((-4235, -1144, -8992),
    (-7480,
    -5165, 4180), (-5120, 8492, 1331)), 4, 5, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0326 : BasePool := (.leaf ⟨((-7955, 4088, 4484), (-4360,
    1291, -8912), (-4220, -9040, 755)), 4, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0327 : BasePool := (.node gPool8p81_pool81_part_0325
    gPool8p81_pool81_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0328 : BasePool := (.leaf ⟨((-3115, 8584, -4088), (3880,
    5075, 7700), (8680, 812, -4909)), 4, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0329 : BasePool := (.leaf ⟨((-6085, 7924, 532), (6020,
    4165,
    6820), (5180, 4468, -7301)), 4, 5, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0330 : BasePool := (.node gPool8p81_pool81_part_0328
    gPool8p81_pool81_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0331 : BasePool := (.node gPool8p81_pool81_part_0327
    gPool8p81_pool81_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0332 : BasePool := (.node gPool8p81_pool81_part_0324
    gPool8p81_pool81_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0333 : BasePool := (.leaf ⟨((-441, -9270, 3738), (4050,
    3255, 8550), (-9138, 1890, 3609)), 0, 3, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0334 : BasePool := (.leaf ⟨((-7405, -4, 6728), (4220,
    -7795,
    4640), (5240, 6272, 5771)), 1, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0335 : BasePool := (.node gPool8p81_pool81_part_0333
    gPool8p81_pool81_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0336 : BasePool := (.leaf ⟨((7685, -6388, -484), (580,
    -59,
    9988), (-6380, -7700, 325)), 1, 5, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0337 : BasePool := (.leaf ⟨((-3451, -2900, -8932),
    (-8932,
    -1925, 4076), (-2900, 9380, -1925)), 3, 3, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0338 : BasePool := (.node gPool8p81_pool81_part_0336
    gPool8p81_pool81_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0339 : BasePool := (.node gPool8p81_pool81_part_0335
    gPool8p81_pool81_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0340 : BasePool := (.leaf ⟨((9365, -80, -3520), (-2864,
    5645, -7748), (2048, 8260, 5261)), 3, 3,
    24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0341 : BasePool := (.leaf ⟨((-2675, -5380, 8000), (-9596,
    2285, -1672), (-928, -8120, -5771)), 4, 3, 24,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0342 : BasePool := (.node gPool8p81_pool81_part_0340
    gPool8p81_pool81_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0343 : BasePool := (.leaf ⟨((595, 8780, 4760), (4940,
    -4403,
    7504), (8680, 1904, -4597)), 4, 6, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0344 : BasePool := (.leaf ⟨((-1555, 6136, -7748), (-5720,
    -6955, -4360), (-8060, 3752, 4589)), 4, 6, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0345 : BasePool := (.node gPool8p81_pool81_part_0343
    gPool8p81_pool81_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0346 : BasePool := (.node gPool8p81_pool81_part_0342
    gPool8p81_pool81_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0347 : BasePool := (.node gPool8p81_pool81_part_0339
    gPool8p81_pool81_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0348 : BasePool := (.node gPool8p81_pool81_part_0332
    gPool8p81_pool81_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0349 : BasePool := (.leaf ⟨((855, -1770, -9810), (9330,
    3609, 162), (3510,
    -9162, 1959)), 0, 5, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0350 : BasePool := (.leaf ⟨((5415, -342, 8406), (-3870,
    8775, 2850), (-7470, -4794,
    4617)), 0, 6, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0351 : BasePool := (.node gPool8p81_pool81_part_0349
    gPool8p81_pool81_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0352 : BasePool := (.leaf ⟨((-5965, -3520, 7220), (8032,
    -2699, 5320), (76, 8968,
    4435)), 1, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0353 : BasePool := (.leaf ⟨((-4205, 4060, -8120), (7588,
    -3341, -5600), (-4984, -8512,
    -1675)), 1, 1, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0354 : BasePool := (.node gPool8p81_pool81_part_0352
    gPool8p81_pool81_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0355 : BasePool := (.node gPool8p81_pool81_part_0351
    gPool8p81_pool81_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0356 : BasePool := (.leaf ⟨((-7283, -6656, 1660), (4256,
    -6283, -6520),
    (5380, -4040, 7405)), 1, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0357 : BasePool := (.leaf ⟨((3149, -832, -9460), (1760,
    9845, -280), (9332,
    -1576, 3245)), 1, 4, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0358 : BasePool := (.node gPool8p81_pool81_part_0356
    gPool8p81_pool81_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0359 : BasePool := (.leaf ⟨((2995, 6700, -6800), (-4820,
    7213, 4984),
    (8240, 1784, 5387)), 1, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0360 : BasePool := (.leaf ⟨((-5243, -3476, -7780),
    (-7676,
    5893, 2540), (3700,
    7300, -5755)), 2, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0361 : BasePool := (.node gPool8p81_pool81_part_0359
    gPool8p81_pool81_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0362 : BasePool := (.node gPool8p81_pool81_part_0358
    gPool8p81_pool81_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0363 : BasePool := (.node gPool8p81_pool81_part_0355
    gPool8p81_pool81_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0364 : BasePool := (.leaf ⟨((-2957, -7424, 6020), (8576,
    -4843, -1760), (4220, 4640, 7795)), 2, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0365 : BasePool := (.leaf ⟨((4525, 8308, -3256), (-3700,
    5069,
    7792), (8120, -2320, 5365)), 2, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0366 : BasePool := (.node gPool8p81_pool81_part_0364
    gPool8p81_pool81_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0367 : BasePool := (.leaf ⟨((6125, -6724, 4168), (-5380,
    -7405, -4040), (5800, 232, -8149)), 2, 5, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0368 : BasePool := (.leaf ⟨((3245, 9160, -2380), (-3688,
    3541,
    8600), (8716, -1912, 4525)), 3, 1, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0369 : BasePool := (.node gPool8p81_pool81_part_0367
    gPool8p81_pool81_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0370 : BasePool := (.node gPool8p81_pool81_part_0366
    gPool8p81_pool81_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0371 : BasePool := (.leaf ⟨((2605, -7624, 5932),
    (6280, 6005, 4960), (-7340, 2432, 6349)), 3, 6, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0372 : BasePool := (.leaf ⟨((205, -9940, 1120), (9940,
    77, -1136), (1120, 1136, 9877)), 3, 6, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0373 : BasePool := (.node gPool8p81_pool81_part_0371
    gPool8p81_pool81_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0374 : BasePool := (.leaf ⟨((365, -9992, -356), (9320,
    469, -3608), (3620, -200, 9325)), 4, 5, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0375 : BasePool := (.leaf ⟨((-1805, 8240, -5380), (-3440,
    -5653,
    -7504), (-9220, 496, 3853)), 4, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0376 : BasePool := (.node gPool8p81_pool81_part_0374
    gPool8p81_pool81_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0377 : BasePool := (.node gPool8p81_pool81_part_0373
    gPool8p81_pool81_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0378 : BasePool := (.node gPool8p81_pool81_part_0370
    gPool8p81_pool81_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0379 : BasePool := (.node gPool8p81_pool81_part_0363
    gPool8p81_pool81_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0380 : BasePool := (.node gPool8p81_pool81_part_0348
    gPool8p81_pool81_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0381 : BasePool := (.node gPool8p81_pool81_part_0317
    gPool8p81_pool81_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0382 : BasePool := (.leaf ⟨((1287, 5034, 8550), (3630,
    7785,
    -5130), (-9234, 3762, -825)), 0, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0383 : BasePool := (.leaf ⟨((5515, 6248, -5536), (5720,
    -7661, -2948), (-6080, -1540, -7795)), 4, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0384 : BasePool := (.node gPool8p81_pool81_part_0382
    gPool8p81_pool81_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0385 : BasePool := (.leaf ⟨((1925, -1412, -9716), (2900,
    9541, -812), (9380, -2660, 2245)), 4, 5, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0386 : BasePool := (.leaf ⟨((-3335, 1334, -9338), (230,
    9913, 1334), (9430, 230, -3335)), 3, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0387 : BasePool := (.node gPool8p81_pool81_part_0385
    gPool8p81_pool81_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0388 : BasePool := (.node gPool8p81_pool81_part_0384
    gPool8p81_pool81_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0389 : BasePool := (.leaf ⟨((6345, 630, 7710), (-4770,
    8169,
    3258), (-6090, -5742, 5481)), 0, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0390 : BasePool := (.leaf ⟨((8315, -52, 5564), (-4420,
    -6139, 6548), (3380, -7900, -5125)), 1, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0391 : BasePool := (.node gPool8p81_pool81_part_0389
    gPool8p81_pool81_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0392 : BasePool := (.leaf ⟨((6395, -6460, -4180), (7220,
    6917, 356), (2660, -3244, 9083)), 1, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0393 : BasePool := (.leaf ⟨((9995,
    -328, -304), (-440, -8429, -5372), (-80, 5380, -8435)), 1, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0394 : BasePool := (.node gPool8p81_pool81_part_0392
    gPool8p81_pool81_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0395 : BasePool := (.node gPool8p81_pool81_part_0391
    gPool8p81_pool81_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0396 : BasePool := (.node gPool8p81_pool81_part_0388
    gPool8p81_pool81_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0397 : BasePool := (.leaf ⟨((2363, -340, 9716), (2780,
    9605,
    -340), (-9316, 2780, 2363)), 1, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0398 : BasePool := (.leaf ⟨((-8051, 2320, 5468), (3632,
    -5365, 7624), (4700, 8120, 3475)), 2, 3, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0399 : BasePool := (.node gPool8p81_pool81_part_0397
    gPool8p81_pool81_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0400 : BasePool := (.leaf ⟨((-5965, 7220, 3520), (-7732,
    -6349, -80), (2176, -2768, 9365)), 2, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0401 : BasePool := (.leaf ⟨((7795, 5680, 2660), (-4880,
    2827, 8264), (3940, -7736, 4973)), 2, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0402 : BasePool := (.node gPool8p81_pool81_part_0400
    gPool8p81_pool81_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0403 : BasePool := (.node gPool8p81_pool81_part_0399
    gPool8p81_pool81_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0404 : BasePool := (.leaf ⟨((9677, 1036, -2320), (-2036,
    8627, -4640), (1520, 4960, 8555)), 3, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0405 : BasePool := (.leaf ⟨((3443, 9376, -580), (8224,
    -3307, -4640), (-4540, 1120, -8845)), 3, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0406 : BasePool := (.node gPool8p81_pool81_part_0404
    gPool8p81_pool81_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0407 : BasePool := (.leaf ⟨((-9211, 3748, -1100), (3700,
    9275, 620), (1252, 164, -9925)), 4, 4, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0408 : BasePool := (.leaf ⟨((-7795, -592, -6244), (3760,
    7531, -5408), (5020, -6560, -5645)), 1, 6, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0409 : BasePool := (.node gPool8p81_pool81_part_0407
    gPool8p81_pool81_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0410 : BasePool := (.node gPool8p81_pool81_part_0406
    gPool8p81_pool81_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0411 : BasePool := (.node gPool8p81_pool81_part_0403
    gPool8p81_pool81_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0412 : BasePool := (.node gPool8p81_pool81_part_0396
    gPool8p81_pool81_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0413 : BasePool := (.leaf ⟨((-9605, -1844, -2108), (1180,
    4165, -9020), (2540, -8908,
    -3781)), 1, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0414 : BasePool := (.leaf ⟨((1067, -2456, 9640), (-8456,
    4883, 2180), (-5240, -8380,
    -1555)), 4, 4, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0415 : BasePool := (.node gPool8p81_pool81_part_0413
    gPool8p81_pool81_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0416 : BasePool := (.leaf ⟨((7015, -6854, -1978), (-7130,
    -6647, -2254), (230,
    2990, -9545)), 2, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0417 : BasePool := (.leaf ⟨((-8203, -3280, -4696),
    (-2960,
    -4595, 8380), (-4904,
    8260, 2797)), 1, 3, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0418 : BasePool := (.node gPool8p81_pool81_part_0416
    gPool8p81_pool81_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0419 : BasePool := (.node gPool8p81_pool81_part_0415
    gPool8p81_pool81_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0420 : BasePool := (.leaf ⟨((7675, 892, -6356), (-5300,
    6469,
    -5492), (3620, 7580, 5435)), 1, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0421 : BasePool := (.leaf ⟨((-499, -2660, 9632), (8932,
    4205, 1624),
    (-4480, 8680, 2165)), 3, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0422 : BasePool := (.node gPool8p81_pool81_part_0420
    gPool8p81_pool81_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0423 : BasePool := (.leaf ⟨((7445, -6560, 1280), (4960,
    6707, 5524),
    (-4480, -3476, 8243)), 3, 6, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0424 : BasePool := (.leaf ⟨((4883, 2180, 8456), (-8380,
    -1555, 5240), (2456,
    -9640, 1067)), 1, 3, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0425 : BasePool := (.node gPool8p81_pool81_part_0423
    gPool8p81_pool81_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0426 : BasePool := (.node gPool8p81_pool81_part_0422
    gPool8p81_pool81_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0427 : BasePool := (.node gPool8p81_pool81_part_0419
    gPool8p81_pool81_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0428 : BasePool := (.leaf ⟨((6355, -7148, -2936), (-340,
    3539, -9352), (7720, 6040, 2005)), 1, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0429 : BasePool := (.leaf ⟨((403, 4360, 8996), (-9160,
    -3445,
    2080), (4004, -8320, 3853)), 2, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0430 : BasePool := (.node gPool8p81_pool81_part_0428
    gPool8p81_pool81_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0431 : BasePool := (.leaf ⟨((-8845, -2320, 4060), (-1616,
    -6635, -7312), (4388, -7120, 5491)), 2, 3, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0432 : BasePool := (.leaf ⟨((-6349, 5600, 5332), (7168,
    1675,
    6776), (2900, 8120, -5075)), 2, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0433 : BasePool := (.node gPool8p81_pool81_part_0431
    gPool8p81_pool81_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0434 : BasePool := (.node gPool8p81_pool81_part_0430
    gPool8p81_pool81_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0435 : BasePool := (.leaf ⟨((-1067, -5240, 8456),
    (9640, 1555, 2180), (-2456, 8380, 4883)), 2, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0436 : BasePool := (.leaf ⟨((1331, -4180, 8992), (8492,
    5165, 1144), (-5120, 7480, 4235)), 2, 3, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0437 : BasePool := (.node gPool8p81_pool81_part_0435
    gPool8p81_pool81_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0438 : BasePool := (.leaf ⟨((5075, -5800, -6380),
    (-7528, 629, -6560), (4204, 8128, -4045)), 2, 4, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0439 : BasePool := (.leaf ⟨((-7403, 1760, -6496),
    (6560, 4045, -6380), (1504, -8980, -4147)), 4, 3, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0440 : BasePool := (.node gPool8p81_pool81_part_0438
    gPool8p81_pool81_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0441 : BasePool := (.node gPool8p81_pool81_part_0437
    gPool8p81_pool81_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0442 : BasePool := (.node gPool8p81_pool81_part_0434
    gPool8p81_pool81_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0443 : BasePool := (.node gPool8p81_pool81_part_0427
    gPool8p81_pool81_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0444 : BasePool := (.node gPool8p81_pool81_part_0412
    gPool8p81_pool81_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0445 : BasePool := (.leaf ⟨((9203, 196, -3920), (196,
    -10003, -40), (-3920, -40, -9205)), 4, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0446 : BasePool := (.leaf ⟨((7445, -1280, -6560), (4480,
    8243, 3476), (4960, -5524, 6707)), 4, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0447 : BasePool := (.node gPool8p81_pool81_part_0445
    gPool8p81_pool81_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0448 : BasePool := (.leaf ⟨((-9595, 1540, 2380), (2380,
    -187, 9716), (1540, 9884, -187)), 4, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0449 : BasePool := (.leaf ⟨((5415, -7470, -3870), (-8406,
    -4617, -2850), (342, 4794, -8775)), 0, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0450 : BasePool := (.node gPool8p81_pool81_part_0448
    gPool8p81_pool81_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0451 : BasePool := (.node gPool8p81_pool81_part_0447
    gPool8p81_pool81_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0452 : BasePool := (.leaf ⟨((7829, -2080, -5872), (-928,
    -9715, 2204), (-6160, -1180, -7795)), 1, 3, 13,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0453 : BasePool := (.leaf ⟨((43, -9880, 1576), (-9160,
    595,
    3980), (-4024, -1460, -9043)), 3, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0454 : BasePool := (.node gPool8p81_pool81_part_0452
    gPool8p81_pool81_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0455 : BasePool := (.leaf ⟨((4795, -2980, -8260), (2324,
    -8645, 4468), (-8468, -4060, -3451)), 4, 3, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0456 : BasePool := (.leaf ⟨((725, -9512, -3016), (-5800,
    2059, -7888), (8120, 2320, -5365)), 3, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0457 : BasePool := (.node gPool8p81_pool81_part_0455
    gPool8p81_pool81_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0458 : BasePool := (.node gPool8p81_pool81_part_0454
    gPool8p81_pool81_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0459 : BasePool := (.node gPool8p81_pool81_part_0451
    gPool8p81_pool81_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0460 : BasePool := (.leaf ⟨((8845, -4292, -1856), (-4060,
    -9019, 1508), (-2320, -580,
    -9715)), 1, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0461 : BasePool := (.leaf ⟨((-8119, -1058, 5750), (5842,
    -1081, 8050), (-230, 9890, 1495)),
    3, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0462 : BasePool := (.node gPool8p81_pool81_part_0460
    gPool8p81_pool81_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0463 : BasePool := (.leaf ⟨((1595, -7220, -6740), (-6380,
    -5965, 4880), (-7540, 3520,
    -5555)), 4, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0464 : BasePool := (.leaf ⟨((4045, -6380, -6560), (3980,
    7685, -5020), (8240, -580,
    5645)), 1, 0, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0465 : BasePool := (.node gPool8p81_pool81_part_0463
    gPool8p81_pool81_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0466 : BasePool := (.node gPool8p81_pool81_part_0462
    gPool8p81_pool81_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0467 : BasePool := (.leaf ⟨((-5515, 8320, 680), (6080,
    3445,
    7160), (5720,
    4360, -6955)), 3, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0468 : BasePool := (.leaf ⟨((5675, -1400, -8120), (-8120,
    725, -5800), (1400, 9880,
    -725)), 4, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0469 : BasePool := (.node gPool8p81_pool81_part_0467
    gPool8p81_pool81_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0470 : BasePool := (.leaf ⟨((-1285, 9820, 1420), (-4220,
    755, -9040), (-8980,
    -1760, 4045)), 4, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0471 : BasePool := (.leaf ⟨((-567, -3630, -9306), (-7194,
    6615, -2142), (6930,
    6570, -2985)), 0, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0472 : BasePool := (.node gPool8p81_pool81_part_0470
    gPool8p81_pool81_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0473 : BasePool := (.node gPool8p81_pool81_part_0469
    gPool8p81_pool81_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0474 : BasePool := (.node gPool8p81_pool81_part_0466
    gPool8p81_pool81_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0475 : BasePool := (.node gPool8p81_pool81_part_0459
    gPool8p81_pool81_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0476 : BasePool := (.leaf ⟨((-4551, -8910, 18),
    (-8730, 4455, -2010), (1782, -930, -9801)), 0, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0477 : BasePool := (.leaf ⟨((1929, -4122, -8910),
    (8478, -3879, 3630), (-4950, -8250, 2745)), 0, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0478 : BasePool := (.node gPool8p81_pool81_part_0476
    gPool8p81_pool81_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0479 : BasePool := (.leaf ⟨((585, -6630,
    -7470), (-8814, 3177, -3510), (4698, 6786, -5655)), 0, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0480 : BasePool := (.leaf ⟨((5415, 7578,
    -3654), (4770, -6345, -6090), (-6930, 1554, -7047)), 0, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0481 : BasePool := (.node gPool8p81_pool81_part_0479
    gPool8p81_pool81_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0482 : BasePool := (.node gPool8p81_pool81_part_0478
    gPool8p81_pool81_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0483 : BasePool := (.leaf ⟨((855, 8922, -4446), (-9330,
    -855, -3510), (-3510, 4446, 8247)), 0, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0484 : BasePool := (.leaf ⟨((-3205, -8620, -3940), (9244,
    -1925, -3308), (2092, -4700, 8581)), 1, 2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0485 : BasePool := (.node gPool8p81_pool81_part_0483
    gPool8p81_pool81_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0486 : BasePool := (.leaf ⟨((5075, -8620, 200), (8236,
    4915,
    2848), (-2552, -1280, 9589)), 1, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0487 : BasePool := (.leaf ⟨((827, -7780, 6236), (5620,
    -4805, -6740), (8236, 4060, 3973)), 1, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0488 : BasePool := (.node gPool8p81_pool81_part_0486
    gPool8p81_pool81_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0489 : BasePool := (.node gPool8p81_pool81_part_0485
    gPool8p81_pool81_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0490 : BasePool := (.node gPool8p81_pool81_part_0482
    gPool8p81_pool81_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0491 : BasePool := (.leaf ⟨((4027, 9100, 1036), (2660,
    -2245, 9380), (8764, -3500, -3323)), 1, 2,
    10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0492 : BasePool := (.leaf ⟨((-4619, -8600, -2192), (7192,
    -5075, 4756), (-5200, 620, 8525)), 1, 2, 12,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0493 : BasePool := (.node gPool8p81_pool81_part_0491
    gPool8p81_pool81_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0494 : BasePool := (.leaf ⟨((6125, -5380, -5800), (6724,
    7405, 232), (4168, -4040, 8149)), 1, 2, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0495 : BasePool := (.leaf ⟨((4589, 8060, 3752), (7748,
    -1555, -6136), (-4360, 5720, -6955)), 1, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0496 : BasePool := (.node gPool8p81_pool81_part_0494
    gPool8p81_pool81_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0497 : BasePool := (.node gPool8p81_pool81_part_0493
    gPool8p81_pool81_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0498 : BasePool := (.leaf ⟨((8075, -1120, -5800), (4864,
    6835, 5452), (3352, -7220, 6061)), 1, 2,
    18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0499 : BasePool := (.leaf ⟨((1805, 2780, 9440), (3364,
    8845,
    -3248), (-9248, 3760, 661)), 1, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0500 : BasePool := (.node gPool8p81_pool81_part_0498
    gPool8p81_pool81_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0501 : BasePool := (.leaf ⟨((-6635, 7120, 2320), (-496,
    2675, -9628), (-7472, -6500, -1421)), 1, 2, 24,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0502 : BasePool := (.leaf ⟨((-3853, -9220, -496), (-5380,
    1805, 8240), (-7504, 3440, -5653)), 1, 3, 3,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0503 : BasePool := (.node gPool8p81_pool81_part_0501
    gPool8p81_pool81_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0504 : BasePool := (.node gPool8p81_pool81_part_0500
    gPool8p81_pool81_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0505 : BasePool := (.node gPool8p81_pool81_part_0497
    gPool8p81_pool81_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0506 : BasePool := (.node gPool8p81_pool81_part_0490
    gPool8p81_pool81_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0507 : BasePool := (.node gPool8p81_pool81_part_0475
    gPool8p81_pool81_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0508 : BasePool := (.node gPool8p81_pool81_part_0444
    gPool8p81_pool81_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0509 : BasePool := (.node gPool8p81_pool81_part_0381
    gPool8p81_pool81_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p81_pool81_part_0510 : BasePool := (.node gPool8p81_pool81_part_0254
    gPool8p81_pool81_part_0509)

/-- Generated certificate root. -/
noncomputable def pool81 : BasePool := gPool8p81_pool81_part_0510

theorem pool81_ok : poolValid 23 29 dirs23 dirs29 pool81 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
