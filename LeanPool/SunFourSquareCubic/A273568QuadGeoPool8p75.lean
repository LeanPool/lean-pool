/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p75 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool75` for the quad geo pool8p75 case. -/
noncomputable abbrev gPool8p75_pool75Part0000 : BasePool := (.leaf ⟨((-3083, -6160, -7256), (3760,
    -7795, 5020), (-8744, -1180, 4717)), 3, 3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0001 : BasePool := (.leaf ⟨((-8435, -4480, 2980), (4256,
    -2165, 8792), (-3292, 8680, 3731)), 3, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0002 : BasePool := (.node gPool8p75_pool75Part0000
    gPool8p75_pool75Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0003 : BasePool := (.leaf ⟨((571, 6740, 7372), (-9628,
    -1595, 2204), (2660, -7220, 6395)), 3, 3, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0004 : BasePool := (.leaf ⟨((-4421, -8572, -2660), (6700,
    -5125, 5380), (-5972, 596, 8005)), 3, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0005 : BasePool := (.node gPool8p75_pool75Part0003
    gPool8p75_pool75Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0006 : BasePool := (.node gPool8p75_pool75Part0002
    gPool8p75_pool75Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0007 : BasePool := (.leaf ⟨((-9797, 596, -1940),
    (196, 9797, 2020), (2020, 1940, -9605)), 3, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0008 : BasePool := (.leaf ⟨((8389, 5348, 1060), (20,
    1915,
    -9820), (-5452, 8236, 1595)), 3, 4, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0009 : BasePool := (.node gPool8p75_pool75Part0007
    gPool8p75_pool75Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0010 : BasePool := (.leaf ⟨((-6773, 7064, 2080), (7336,
    6227,
    2740), (640, 3380, -9395)), 3, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0011 : BasePool := (.leaf ⟨((9275, -2900, -2380), (2588,
    9541, -1540),
    (2716, 812, 9595)), 3, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0012 : BasePool := (.node gPool8p75_pool75Part0010
    gPool8p75_pool75Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0013 : BasePool := (.node gPool8p75_pool75Part0009
    gPool8p75_pool75Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0014 : BasePool := (.node gPool8p75_pool75Part0006
    gPool8p75_pool75Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0015 : BasePool := (.leaf ⟨((8939, -4352, -1120), (4480,
    8435, 2980), (-352, -3164, 9485)), 3, 4, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0016 : BasePool := (.leaf ⟨((-7867, -1844, 5900), (-3044,
    9467,
    -1100), (-5380, -2660, -8005)), 3, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0017 : BasePool := (.node gPool8p75_pool75Part0015
    gPool8p75_pool75Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0018 : BasePool := (.leaf ⟨((-59, -9988, 580), (-7700,
    -325, -6380), (6388, -484, -7685)), 3, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0019 : BasePool := (.leaf ⟨((3091, 9512, -260), (1400,
    -725,
    -9880), (-9412, 3016, -1555)), 3, 4, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0020 : BasePool := (.node gPool8p75_pool75Part0018
    gPool8p75_pool75Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0021 : BasePool := (.node gPool8p75_pool75Part0017
    gPool8p75_pool75Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0022 : BasePool := (.leaf ⟨((4147, 9104, -140),
    (5104, -2197, 8320), (7540, -3520, -5555)), 3, 4, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0023 : BasePool := (.leaf ⟨((-6133, -5456, 5720),
    (5456, 2317, 8060), (-5720, 8060, 1555)), 3, 4, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0024 : BasePool := (.node gPool8p75_pool75Part0022
    gPool8p75_pool75Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0025 : BasePool := (.leaf ⟨((-9605, 1844,
    -2108), (-1180, 4165, 9020), (2540, 8908, -3781)), 3, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0026 : BasePool := (.leaf ⟨((-8845, -1856,
    4292), (4480, -5995, 6640), (1340, 7792, 6131)), 3, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0027 : BasePool := (.node gPool8p75_pool75Part0025
    gPool8p75_pool75Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0028 : BasePool := (.node gPool8p75_pool75Part0024
    gPool8p75_pool75Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0029 : BasePool := (.node gPool8p75_pool75Part0021
    gPool8p75_pool75Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0030 : BasePool := (.node gPool8p75_pool75Part0014
    gPool8p75_pool75Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0031 : BasePool := (.leaf ⟨((8555, 5104, -928), (-1520,
    755,
    -9860), (-4960, 8572, 1421)), 3, 5, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0032 : BasePool := (.leaf ⟨((9995, 304, -328), (80,
    -8435,
    -5380), (-440, 5372, -8429)), 3, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0033 : BasePool := (.node gPool8p75_pool75Part0031
    gPool8p75_pool75Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0034 : BasePool := (.leaf ⟨((7315, -2296, -6428), (-280,
    -9515, 3080), (-6820, -2072, -7021)), 3, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0035 : BasePool := (.leaf ⟨((-3205, -7172, -6196),
    (-9460,
    2821, 1628), (580, 6380, -7685)), 3, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0036 : BasePool := (.node gPool8p75_pool75Part0034
    gPool8p75_pool75Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0037 : BasePool := (.node gPool8p75_pool75Part0033
    gPool8p75_pool75Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0038 : BasePool := (.leaf ⟨((-7955, -3160, -5180),
    (-4360,
    8917, 1256), (4220, 3256, -8467)), 3, 5, 17,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0039 : BasePool := (.leaf ⟨((8845, -1120, 4540), (4640,
    3307, -8224), (-580, 9376, 3443)), 3, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0040 : BasePool := (.node gPool8p75_pool75Part0038
    gPool8p75_pool75Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0041 : BasePool := (.leaf ⟨((-725, -7048, -7064), (-5800,
    6061, -5452), (8120, 3700, -4525)), 3, 5, 17,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0042 : BasePool := (.leaf ⟨((3445, 1856, 9208), (-2080,
    9715, -1180), (-9160, -1508, 3731)), 3, 5, 20,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0043 : BasePool := (.node gPool8p75_pool75Part0041
    gPool8p75_pool75Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0044 : BasePool := (.node gPool8p75_pool75Part0040
    gPool8p75_pool75Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0045 : BasePool := (.node gPool8p75_pool75Part0037
    gPool8p75_pool75Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0046 : BasePool := (.leaf ⟨((-4045, 1168, -9076), (8240,
    -3851, -4168), (-3980,
    -9160, 595)), 3, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0047 : BasePool := (.leaf ⟨((7795, -3760, 5020), (6160,
    3083, -7256), (1180, 8744,
    4717)), 3, 5, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0048 : BasePool := (.node gPool8p75_pool75Part0046
    gPool8p75_pool75Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0049 : BasePool := (.leaf ⟨((3595, 9296, -872), (7120,
    -2125, 6700), (6040, -3028,
    -7379)), 3, 5, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0050 : BasePool := (.leaf ⟨((9715, 2384, -188), (2320,
    -9205, 3160), (580, -3112,
    -9491)), 3, 5, 21, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0051 : BasePool := (.node gPool8p75_pool75Part0049
    gPool8p75_pool75Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0052 : BasePool := (.node gPool8p75_pool75Part0048
    gPool8p75_pool75Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0053 : BasePool := (.leaf ⟨((-7315, -5288, 4316), (-6520,
    3541, -6712),
    (2020, -7720, -6035)), 3, 5, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0054 : BasePool := (.leaf ⟨((8045, -2660, -5320), (-2660,
    -9613, 784),
    (-5320, 784, -8437)), 3, 6, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0055 : BasePool := (.node gPool8p75_pool75Part0053
    gPool8p75_pool75Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0056 : BasePool := (.leaf ⟨((8275, 3212, -4616), (-5300,
    1709,
    -8312), (-1880, 9320, 3115)), 3, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0057 : BasePool := (.leaf ⟨((4205, 8680, 2660), (8120,
    -4907, 3176),
    (4060, 824, -9107)), 3, 6, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0058 : BasePool := (.node gPool8p75_pool75Part0056
    gPool8p75_pool75Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0059 : BasePool := (.node gPool8p75_pool75Part0055
    gPool8p75_pool75Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0060 : BasePool := (.node gPool8p75_pool75Part0052
    gPool8p75_pool75Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0061 : BasePool := (.node gPool8p75_pool75Part0045
    gPool8p75_pool75Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0062 : BasePool := (.node gPool8p75_pool75Part0030
    gPool8p75_pool75Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0063 : BasePool := (.leaf ⟨((5845,
    7784, -2312), (7880, -6125, -700), (-1960, -1412, -9709)), 3, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0064 : BasePool := (.leaf ⟨((-2995,
    -9260, -2320), (-6700, 307, 7424), (-6800, 3776, -6293)), 3, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0065 : BasePool := (.node gPool8p75_pool75Part0063
    gPool8p75_pool75Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0066 : BasePool := (.leaf ⟨((4795, 8780, -140), (-2980,
    1477, -9436), (-8260, 4564, 3323)), 3, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0067 : BasePool := (.leaf ⟨((6355, 1940, 7480), (6380,
    4147,
    -6496), (-4360, 8896, 1397)), 3, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0068 : BasePool := (.node gPool8p75_pool75Part0066
    gPool8p75_pool75Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0069 : BasePool := (.node gPool8p75_pool75Part0065
    gPool8p75_pool75Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0070 : BasePool := (.leaf ⟨((3605, 9040, -2320), (-2320,
    3277, 9164), (9040, -2764, 3277)), 3, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0071 : BasePool := (.leaf ⟨((-3445, -8576, -3832), (8480,
    -4595, 2660), (-4040, -2332, 8851)), 3, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0072 : BasePool := (.node gPool8p75_pool75Part0070
    gPool8p75_pool75Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0073 : BasePool := (.leaf ⟨((-7685, -172, -6404), (-580,
    9979, 428), (6380, 700, -7675)), 3, 6, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0074 : BasePool := (.leaf ⟨((-2605, -8408, -4756), (4360,
    -5419, 7192), (-8620, -200, 5075)), 3, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0075 : BasePool := (.node gPool8p75_pool75Part0073
    gPool8p75_pool75Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0076 : BasePool := (.node gPool8p75_pool75Part0072
    gPool8p75_pool75Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0077 : BasePool := (.node gPool8p75_pool75Part0069
    gPool8p75_pool75Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0078 : BasePool := (.leaf ⟨((-4795, -8396, -2572),
    (-5380,
    5125, -6700), (6940, -1828,
    -6971)), 3, 6, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0079 : BasePool := (.leaf ⟨((-8645, -3748, 3364), (1460,
    -8261, -5452), (4820, -4220,
    7685)), 3, 6, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0080 : BasePool := (.node gPool8p75_pool75Part0078
    gPool8p75_pool75Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0081 : BasePool := (.leaf ⟨((-9941, 1112, 200), (200,
    3475,
    -9380), (-1112, -9316,
    -3475)), 4, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0082 : BasePool := (.leaf ⟨((-4165, -9020, 1180), (8908,
    -3781, 2540), (-1844, 2108,
    9605)), 4, 1, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0083 : BasePool := (.node gPool8p75_pool75Part0081
    gPool8p75_pool75Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0084 : BasePool := (.node gPool8p75_pool75Part0080
    gPool8p75_pool75Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0085 : BasePool := (.leaf ⟨((-3221, -4528, -8320), (8240,
    2995, -4820),
    (4672, -8404, 2765)), 4, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0086 : BasePool := (.leaf ⟨((-4525, 3700, -8120), (8308,
    5069, -2320), (3256,
    -7792, -5365)), 4, 1, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0087 : BasePool := (.node gPool8p75_pool75Part0085
    gPool8p75_pool75Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0088 : BasePool := (.leaf ⟨((-3595, -560, -9320), (9008,
    2419, -3620),
    (2456, -9692, -365)), 4, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0089 : BasePool := (.leaf ⟨((-493, 9976, 580), (-5624,
    -757,
    8240), (8260,
    80, 5645)), 4, 1, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0090 : BasePool := (.node gPool8p75_pool75Part0088
    gPool8p75_pool75Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0091 : BasePool := (.node gPool8p75_pool75Part0087
    gPool8p75_pool75Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0092 : BasePool := (.node gPool8p75_pool75Part0084
    gPool8p75_pool75Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0093 : BasePool := (.node gPool8p75_pool75Part0077
    gPool8p75_pool75Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0094 : BasePool := (.leaf ⟨((-2989, -3752, -8780),
    (40, -9205, 3920), (-9548, 1136, 2765)), 4, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0095 : BasePool := (.leaf ⟨((8747, 2296, -4280), (-4696,
    1747, -8660), (-1240, 9580, 2605)), 4, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0096 : BasePool := (.node gPool8p75_pool75Part0094
    gPool8p75_pool75Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0097 : BasePool := (.leaf ⟨((-6443, 4376, -6280),
    (6776, -557, -7340), (-3560, -8980, -2605)), 4, 1, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0098 : BasePool := (.leaf ⟨((-493, 580, 9976),
    (-8260, -5645, -80), (5624, -8240, 757)), 4, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0099 : BasePool := (.node gPool8p75_pool75Part0097
    gPool8p75_pool75Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0100 : BasePool := (.node gPool8p75_pool75Part0096
    gPool8p75_pool75Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0101 : BasePool := (.leaf ⟨((9275, -620,
    3700), (-164, -9925, -1252), (3748, 1100, -9211)), 4, 2, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0102 : BasePool := (.leaf ⟨((-3595, -9320,
    -560), (2456, -365, -9692), (9008, -3620, 2419)), 4, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0103 : BasePool := (.node gPool8p75_pool75Part0101
    gPool8p75_pool75Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0104 : BasePool := (.leaf ⟨((-1363,
    -8120, -5684), (1960, -5845, 7880), (-9716, -40, 2387)), 4, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0105 : BasePool := (.leaf ⟨((-4525,
    -8120, 3700), (3256, -5365, -7792), (8308, -2320, 5069)), 4, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0106 : BasePool := (.node gPool8p75_pool75Part0104
    gPool8p75_pool75Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0107 : BasePool := (.node gPool8p75_pool75Part0103
    gPool8p75_pool75Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0108 : BasePool := (.node gPool8p75_pool75Part0100
    gPool8p75_pool75Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0109 : BasePool := (.leaf ⟨((-9941, 200, 1112), (-1112,
    -3475, -9316), (200, -9380, 3475)), 4, 2, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0110 : BasePool := (.leaf ⟨((-3221, -8320, -4528), (4672,
    2765, -8404), (8240, -4820, 2995)), 4, 2, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0111 : BasePool := (.node gPool8p75_pool75Part0109
    gPool8p75_pool75Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0112 : BasePool := (.leaf ⟨((8627, -4880, -1364), (-560,
    -3595, 9320), (-5036, -7960, -3373)), 4, 2, 22,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0113 : BasePool := (.leaf ⟨((-4165, 1180, -9020), (-1844,
    9605, 2108), (8908, 2540, -3781)), 4, 2, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0114 : BasePool := (.node gPool8p75_pool75Part0112
    gPool8p75_pool75Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0115 : BasePool := (.node gPool8p75_pool75Part0111
    gPool8p75_pool75Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0116 : BasePool := (.leaf ⟨((6637, 200, 7484), (-7480,
    -245,
    6640), (316, -10000, -13)), 4, 3, 2,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0117 : BasePool := (.leaf ⟨((4411, 4700, 7652), (-7948,
    -1925, 5764), (4180, -8620, 2885)), 4, 3, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0118 : BasePool := (.node gPool8p75_pool75Part0116
    gPool8p75_pool75Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0119 : BasePool := (.leaf ⟨((-7853, -6040, -1396), (-200,
    -2005, 9800), (-6196, 7720, 1453)), 4, 3, 6,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0120 : BasePool := (.leaf ⟨((-827, -9580, -2764), (-2020,
    -2555, 9460), (-9764, 1340, -1723)), 4, 3, 9,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0121 : BasePool := (.node gPool8p75_pool75Part0119
    gPool8p75_pool75Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0122 : BasePool := (.node gPool8p75_pool75Part0118
    gPool8p75_pool75Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0123 : BasePool := (.node gPool8p75_pool75Part0115
    gPool8p75_pool75Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0124 : BasePool := (.node gPool8p75_pool75Part0108
    gPool8p75_pool75Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0125 : BasePool := (.node gPool8p75_pool75Part0093
    gPool8p75_pool75Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0126 : BasePool := (.node gPool8p75_pool75Part0062
    gPool8p75_pool75Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0127 : BasePool := (.leaf ⟨((883, 9920, 956), (4960, 395,
    -8680), (-8644, 1240, -4883)), 4, 3, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0128 : BasePool := (.leaf ⟨((1555, 5720, 8060), (-6136,
    6955,
    -3752), (-7748, -4360, 4589)), 4, 3, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0129 : BasePool := (.node gPool8p75_pool75Part0127
    gPool8p75_pool75Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0130 : BasePool := (.leaf ⟨((-9221, 2660, 2828), (-2828,
    -9595, -196), (2660, -980, 9595)), 4, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0131 : BasePool := (.leaf ⟨((7685, 5020, -3980), (-4756,
    8635,
    1708), (4292, 580, 9019)), 4, 3, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0132 : BasePool := (.node gPool8p75_pool75Part0130
    gPool8p75_pool75Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0133 : BasePool := (.node gPool8p75_pool75Part0129
    gPool8p75_pool75Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0134 : BasePool := (.leaf ⟨((5771, 6520, -4928), (6728,
    -365, 7396), (4640, -7580, -4595)), 4, 3, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0135 : BasePool := (.leaf ⟨((-4997, 4820, -7204), (-5380,
    4795, 6940), (6796, 7340, 197)), 4, 3, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0136 : BasePool := (.node gPool8p75_pool75Part0134
    gPool8p75_pool75Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0137 : BasePool := (.leaf ⟨((-6971, -2572, -6700),
    (-6940, 4795, 5380), (1828, 8396, -5125)), 4, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0138 : BasePool := (.leaf ⟨((4045, 8240, 3980), (-1168,
    -3851, 9160), (9076, -4168, -595)), 4, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0139 : BasePool := (.node gPool8p75_pool75Part0137
    gPool8p75_pool75Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0140 : BasePool := (.node gPool8p75_pool75Part0136
    gPool8p75_pool75Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0141 : BasePool := (.node gPool8p75_pool75Part0133
    gPool8p75_pool75Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0142 : BasePool := (.leaf ⟨((-4997,
    -7204, 4820), (-6796, -197, -7340), (5380, -6940, -4795)), 4, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0143 : BasePool := (.leaf ⟨((3451, 3332,
    8780), (2900, -9275, 2380), (8932, 1724, -4165)), 4, 4, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0144 : BasePool := (.node gPool8p75_pool75Part0142
    gPool8p75_pool75Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0145 : BasePool := (.leaf ⟨((7685, -3980,
    5020), (-4292, -9019, -580), (4756, -1708, -8635)), 4, 4, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0146 : BasePool := (.leaf ⟨((-9221, 2828,
    2660), (-2660, -9595, 980), (2828, 196, 9595)), 4, 4, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0147 : BasePool := (.node gPool8p75_pool75Part0145
    gPool8p75_pool75Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0148 : BasePool := (.node gPool8p75_pool75Part0144
    gPool8p75_pool75Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0149 : BasePool := (.leaf ⟨((3091,
    9512, 260), (1400, -725, 9880), (9412, -3016, -1555)), 4, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0150 : BasePool := (.leaf ⟨((1555, 8060,
    5720), (7748, -4589, 4360), (6136, 3752, -6955)), 4, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0151 : BasePool := (.node gPool8p75_pool75Part0149
    gPool8p75_pool75Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0152 : BasePool := (.leaf ⟨((965, -4220,
    -9020), (9932, -251, 1180), (-724, -9068, 4165)), 4, 4, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0153 : BasePool := (.leaf ⟨((-827, -2764,
    -9580), (9764, 1723, -1340), (2020, -9460, 2555)), 4, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0154 : BasePool := (.node gPool8p75_pool75Part0152
    gPool8p75_pool75Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0155 : BasePool := (.node gPool8p75_pool75Part0151
    gPool8p75_pool75Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0156 : BasePool := (.node gPool8p75_pool75Part0148
    gPool8p75_pool75Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0157 : BasePool := (.node gPool8p75_pool75Part0141
    gPool8p75_pool75Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0158 : BasePool := (.leaf ⟨((-7853, -1396, -6040), (6196,
    -1453, -7720), (200, -9800, 2005)), 4, 4, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0159 : BasePool := (.leaf ⟨((6637, 7484, 200), (-316, 13,
    10000), (7480, -6640, 245)), 4, 4, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0160 : BasePool := (.node gPool8p75_pool75Part0158
    gPool8p75_pool75Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0161 : BasePool := (.leaf ⟨((4411, 7652, 4700), (-4180,
    -2885, 8620), (7948, -5764, 1925)), 4, 4, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0162 : BasePool := (.leaf ⟨((-9845, -1240, 1280), (-1768,
    7699, -6140), (-224, -6268, -7795)), 4, 4, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0163 : BasePool := (.node gPool8p75_pool75Part0161
    gPool8p75_pool75Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0164 : BasePool := (.node gPool8p75_pool75Part0160
    gPool8p75_pool75Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0165 : BasePool := (.leaf ⟨((-1165, -8480, -5180), (9472,
    629, -3160), (3004, -5272, 7955)), 4, 4, 22,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0166 : BasePool := (.leaf ⟨((-4165, 5596, -7172), (8180,
    5755, -260), (3980, -5972, -6971)), 4, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0167 : BasePool := (.node gPool8p75_pool75Part0165
    gPool8p75_pool75Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0168 : BasePool := (.leaf ⟨((-4205, 5348, -7336), (4060,
    8339, 3752), (8120, -1400, -5675)), 4, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0169 : BasePool := (.leaf ⟨((-325, 9988, 484), (-7700,
    59,
    -6388), (-6380, -580, 7685)), 4, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0170 : BasePool := (.node gPool8p75_pool75Part0168
    gPool8p75_pool75Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0171 : BasePool := (.node gPool8p75_pool75Part0167
    gPool8p75_pool75Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0172 : BasePool := (.node gPool8p75_pool75Part0164
    gPool8p75_pool75Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0173 : BasePool := (.leaf ⟨((-9325, 3016, -2012), (1880,
    -725, -9800), (-3100, -9512, 109)), 4, 5,
    5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0174 : BasePool := (.leaf ⟨((2005, 9464, 2552), (-5720,
    3245, -7540), (-7960, 52, 6061)), 4, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0175 : BasePool := (.node gPool8p75_pool75Part0173
    gPool8p75_pool75Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0176 : BasePool := (.leaf ⟨((-7435, -4304, 5128), (2320,
    -8845, -4060), (6280, -1828, 7571)), 4, 5, 12,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0177 : BasePool := (.leaf ⟨((8725, -2608, -4144), (-400,
    -8819, 4708), (-4880, -3940, -7795)), 4, 5, 16,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0178 : BasePool := (.node gPool8p75_pool75Part0176
    gPool8p75_pool75Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0179 : BasePool := (.node gPool8p75_pool75Part0175
    gPool8p75_pool75Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0180 : BasePool := (.leaf ⟨((-8525, 2624, 4532), (-5120,
    -5995, -6160), (1100, -7568,
    6451)), 4, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0181 : BasePool := (.leaf ⟨((1805, 640, 9820), (9440,
    -2933,
    -1544), (2780, 9544, -1133)),
    4, 5, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0182 : BasePool := (.node gPool8p75_pool75Part0180
    gPool8p75_pool75Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0183 : BasePool := (.leaf ⟨((8525, 1408, 5044), (-4000,
    -4469, 8008), (3380, -8840,
    -3245)), 4, 5, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0184 : BasePool := (.leaf ⟨((1805, 9820, 640), (2780,
    -1133,
    9544), (9440, -1544,
    -2933)), 4, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0185 : BasePool := (.node gPool8p75_pool75Part0183
    gPool8p75_pool75Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0186 : BasePool := (.node gPool8p75_pool75Part0182
    gPool8p75_pool75Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0187 : BasePool := (.node gPool8p75_pool75Part0179
    gPool8p75_pool75Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0188 : BasePool := (.node gPool8p75_pool75Part0172
    gPool8p75_pool75Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0189 : BasePool := (.node gPool8p75_pool75Part0157
    gPool8p75_pool75Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0190 : BasePool := (.leaf ⟨((8525, 5044, 1408),
    (3380, -3245, -8840), (-4000, 8008, -4469)), 4, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0191 : BasePool := (.leaf ⟨((8725, -4144, -2608),
    (-4880, -7795, -3940), (-400, 4708, -8819)), 4, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0192 : BasePool := (.node gPool8p75_pool75Part0190
    gPool8p75_pool75Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0193 : BasePool := (.leaf ⟨((5995, -400,
    8000), (-6160, 6157, 4924), (-5120, -7876, 3443)), 4, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0194 : BasePool := (.leaf ⟨((-7795, 1180,
    6160), (-5020, 4717, -7256), (-3760, -8744, -3083)), 4, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0195 : BasePool := (.node gPool8p75_pool75Part0193
    gPool8p75_pool75Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0196 : BasePool := (.node gPool8p75_pool75Part0192
    gPool8p75_pool75Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0197 : BasePool := (.leaf ⟨((2005, 2552, 9464), (-7960,
    6061, 52), (-5720, -7540, 3245)), 4, 6, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0198 : BasePool := (.leaf ⟨((-9325,
    -2012, 3016), (-3100, 109, -9512), (1880, -9800, -725)), 4, 6, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0199 : BasePool := (.node gPool8p75_pool75Part0197
    gPool8p75_pool75Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0200 : BasePool := (.leaf ⟨((9965,
    -872, 196), (680, 8821, 4672), (-580, -4640, 8845)), 4, 6, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0201 : BasePool := (.leaf ⟨((-9715, 580,
    -2320), (2204, -1595, -9628), (-928, -9860, 1421)), 3, 2, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0202 : BasePool := (.node gPool8p75_pool75Part0200
    gPool8p75_pool75Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0203 : BasePool := (.node gPool8p75_pool75Part0199
    gPool8p75_pool75Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0204 : BasePool := (.node gPool8p75_pool75Part0196
    gPool8p75_pool75Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0205 : BasePool := (.leaf ⟨((5075, 8120, -2900), (-1624,
    4205, 8932), (8468, -4060, 3451)), 2, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0206 : BasePool := (.leaf ⟨((-8555, -4640, -2320), (4640,
    -4843, -7424), (2320, -7424, 6293)), 2, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0207 : BasePool := (.node gPool8p75_pool75Part0205
    gPool8p75_pool75Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0208 : BasePool := (.leaf ⟨((-4595, -2660, -8480),
    (-8260,
    -2245, 5180), (-3280, 9380, -1165)), 1, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0209 : BasePool := (.leaf ⟨((6955, -6920, 1960), (-5320,
    -3115, 7880), (-4840, -6520, -5845)), 1, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0210 : BasePool := (.node gPool8p75_pool75Part0208
    gPool8p75_pool75Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0211 : BasePool := (.node gPool8p75_pool75Part0207
    gPool8p75_pool75Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0212 : BasePool := (.leaf ⟨((7675, -3620, -5300), (-3100,
    -9325, 1880), (-5620, 200, -8275)), 1, 0,
    22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0213 : BasePool := (.leaf ⟨((-5075, -6380, -5800), (3500,
    -7675, 5380), (-7880, 700, 6125)), 2, 0, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0214 : BasePool := (.node gPool8p75_pool75Part0212
    gPool8p75_pool75Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0215 : BasePool := (.leaf ⟨((9395, -3380, -640), (-20,
    -1915, 9820), (-3440, -9220, -1805)), 3, 0, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0216 : BasePool := (.leaf ⟨((-5075, -5800, -6380), (7880,
    -6125, -700), (-3500, -5380, 7675)), 3, 0, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0217 : BasePool := (.node gPool8p75_pool75Part0215
    gPool8p75_pool75Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0218 : BasePool := (.node gPool8p75_pool75Part0214
    gPool8p75_pool75Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0219 : BasePool := (.node gPool8p75_pool75Part0211
    gPool8p75_pool75Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0220 : BasePool := (.node gPool8p75_pool75Part0204
    gPool8p75_pool75Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0221 : BasePool := (.leaf ⟨((-9801, -18, 2010), (1782,
    4551,
    8730), (-930,
    8910, -4455)), 0, 1, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0222 : BasePool := (.leaf ⟨((-8247, 3510, -4446), (-4446,
    855, 8922), (3510, 9330,
    855)), 0, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0223 : BasePool := (.node gPool8p75_pool75Part0221
    gPool8p75_pool75Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0224 : BasePool := (.leaf ⟨((-6873, 6714, 2790), (-2610,
    1305, -9570), (-6786,
    -7302, 855)), 0, 4, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0225 : BasePool := (.leaf ⟨((3321, 4122, 8490), (-1422,
    -8679, 4770), (9330, -2790,
    -2295)), 0, 4, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0226 : BasePool := (.node gPool8p75_pool75Part0224
    gPool8p75_pool75Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0227 : BasePool := (.node gPool8p75_pool75Part0223
    gPool8p75_pool75Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0228 : BasePool := (.leaf ⟨((-7545, 3870, 5310), (6390,
    2439, 7302),
    (1530, 8898, -4311)), 0, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0229 : BasePool := (.leaf ⟨((-3255, -7830, -5310),
    (-9198,
    1305, 3714),
    (-2214, 6090, -7623)), 0, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0230 : BasePool := (.node gPool8p75_pool75Part0228
    gPool8p75_pool75Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0231 : BasePool := (.leaf ⟨((-5337, -6570, -5334), (8334,
    -2985,
    -4662), (1470, -6930, 7065)), 0, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0232 : BasePool := (.leaf ⟨((567, 6930, 7194), (9306,
    -2985,
    2142),
    (3630, 6570, -6615)), 0, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0233 : BasePool := (.node gPool8p75_pool75Part0231
    gPool8p75_pool75Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0234 : BasePool := (.node gPool8p75_pool75Part0230
    gPool8p75_pool75Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0235 : BasePool := (.node gPool8p75_pool75Part0227
    gPool8p75_pool75Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0236 : BasePool := (.leaf ⟨((1593, -6174, 7710),
    (9450, 3225, 630), (-2874, 7182, 6345)), 0, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0237 : BasePool := (.leaf ⟨((-7335, -6570, 1770), (-6786,
    6873, -2610), (498, -3114, -9495)), 0, 4, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0238 : BasePool := (.node gPool8p75_pool75Part0236
    gPool8p75_pool75Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0239 : BasePool := (.leaf ⟨((-8793, 1674, 4470),
    (4050, 7575, 5130), (-2526, 6318, -7335)), 0, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0240 : BasePool := (.leaf ⟨((-6345, -6090, -4770),
    (1554, -7047, 6930), (-7578, 3654, 5415)), 0, 4, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0241 : BasePool := (.node gPool8p75_pool75Part0239
    gPool8p75_pool75Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0242 : BasePool := (.node gPool8p75_pool75Part0238
    gPool8p75_pool75Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0243 : BasePool := (.leaf ⟨((1929,
    -4122, 8910), (8478, -3879, -3630), (4950, 8250, 2745)), 0, 4, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0244 : BasePool := (.leaf ⟨((9495, -2010,
    2430), (-2094, -9783, 90), (2358, -594, -9705)), 0, 4, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0245 : BasePool := (.node gPool8p75_pool75Part0243
    gPool8p75_pool75Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0246 : BasePool := (.leaf ⟨((-9495, 2010,
    2430), (2850, 2169, 9342), (1350, 9558, -2631)), 0, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0247 : BasePool := (.leaf ⟨((-9495, -630, -3090),
    (-3150, 2361, 9198), (150, 9702, -2439)), 0, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0248 : BasePool := (.node gPool8p75_pool75Part0246
    gPool8p75_pool75Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0249 : BasePool := (.node gPool8p75_pool75Part0245
    gPool8p75_pool75Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0250 : BasePool := (.node gPool8p75_pool75Part0242
    gPool8p75_pool75Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0251 : BasePool := (.node gPool8p75_pool75Part0235
    gPool8p75_pool75Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0252 : BasePool := (.node gPool8p75_pool75Part0220
    gPool8p75_pool75Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0253 : BasePool := (.node gPool8p75_pool75Part0189
    gPool8p75_pool75Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0254 : BasePool := (.node gPool8p75_pool75Part0126
    gPool8p75_pool75Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0255 : BasePool := (.leaf ⟨((-9495, 2430, 2010), (-1350,
    2631, -9558), (-2850, -9342,
    -2169)), 0, 6, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0256 : BasePool := (.leaf ⟨((7795, 3760, 5020), (592,
    7531,
    -6560), (-6244, 5408, 5645)),
    1, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0257 : BasePool := (.node gPool8p75_pool75Part0255
    gPool8p75_pool75Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0258 : BasePool := (.leaf ⟨((-725, 5800, -8120), (8968,
    3949, 2020), (4376, -7132, -5485)),
    1, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0259 : BasePool := (.leaf ⟨((-7987, 1484, 5840), (5684,
    -1363, 8120), (2000, 9800, 245)), 1, 1, 22,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0260 : BasePool := (.node gPool8p75_pool75Part0258
    gPool8p75_pool75Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0261 : BasePool := (.node gPool8p75_pool75Part0257
    gPool8p75_pool75Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0262 : BasePool := (.leaf ⟨((-7987, 5840, 1484), (-2000,
    -245, -9800), (-5684, -8120,
    1363)), 1, 2, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0263 : BasePool := (.leaf ⟨((7795, 5020, 3760), (6244,
    -5645, -5408), (-592, 6560, -7531)),
    1, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0264 : BasePool := (.node gPool8p75_pool75Part0262
    gPool8p75_pool75Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0265 : BasePool := (.leaf ⟨((-725, -8120, 5800), (4376,
    -5485, -7132), (8968, 2020,
    3949)), 1, 2, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0266 : BasePool := (.leaf ⟨((-4213, 1280, 8984), (8800,
    2995, 3700), (-2216, 9460,
    -2387)), 1, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0267 : BasePool := (.node gPool8p75_pool75Part0265
    gPool8p75_pool75Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0268 : BasePool := (.node gPool8p75_pool75Part0264
    gPool8p75_pool75Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0269 : BasePool := (.node gPool8p75_pool75Part0261
    gPool8p75_pool75Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0270 : BasePool := (.leaf ⟨((-9523, 1100, 2864), (2380,
    -3245,
    9160), (1936, 9400, 2827)), 1, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0271 : BasePool := (.leaf ⟨((5237, -7720, -3616), (-6040,
    -6355,
    4820), (-6016, -340, -7987)), 1, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0272 : BasePool := (.node gPool8p75_pool75Part0270
    gPool8p75_pool75Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0273 : BasePool := (.leaf ⟨((-4885, -2080, 8480), (3424,
    -9395, -332), (8032, 2740, 5299)), 1, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0274 : BasePool := (.leaf ⟨((1301, 9920, 32), (-8768,
    1165,
    -4676), (-4640, 580, 8845)), 1, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0275 : BasePool := (.node gPool8p75_pool75Part0273
    gPool8p75_pool75Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0276 : BasePool := (.node gPool8p75_pool75Part0272
    gPool8p75_pool75Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0277 : BasePool := (.leaf ⟨((-6643, 7280, 1724),
    (-5840, -3605, -7280), (-4676, -5840, 6643)), 1, 3, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0278 : BasePool := (.leaf ⟨((-7493, -4700, -4676),
    (-1420, -5755, 8060), (-6476, 6700, 3643)), 1, 3, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0279 : BasePool := (.node gPool8p75_pool75Part0277
    gPool8p75_pool75Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0280 : BasePool := (.leaf ⟨((-7493, -4676,
    -4700), (-6476, 3643, 6700), (-1420, 8060, -5755)), 1, 4, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0281 : BasePool := (.leaf ⟨((-4597, -7504,
    4760), (1904, 4403, 8780), (-8680, 4940, -595)), 1, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0282 : BasePool := (.node gPool8p75_pool75Part0280
    gPool8p75_pool75Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0283 : BasePool := (.node gPool8p75_pool75Part0279
    gPool8p75_pool75Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0284 : BasePool := (.node gPool8p75_pool75Part0276
    gPool8p75_pool75Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0285 : BasePool := (.node gPool8p75_pool75Part0269
    gPool8p75_pool75Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0286 : BasePool := (.leaf ⟨((1861, 8452, 5020), (-8180,
    4165, -3980), (-5452, -3364, 7685)), 1, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0287 : BasePool := (.leaf ⟨((-9523, 2864, 1100), (1936,
    2827, 9400), (2380, 9160, -3245)), 1, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0288 : BasePool := (.node gPool8p75_pool75Part0286
    gPool8p75_pool75Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0289 : BasePool := (.leaf ⟨((-4213, 8984, 1280), (-2216,
    -2387, 9460), (8800, 3700, 2995)), 1, 4, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0290 : BasePool := (.leaf ⟨((-7795, 6272, -4), (-4640,
    -5771, -6728), (-4220, -5240, 7405)), 1, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0291 : BasePool := (.node gPool8p75_pool75Part0289
    gPool8p75_pool75Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0292 : BasePool := (.node gPool8p75_pool75Part0288
    gPool8p75_pool75Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0293 : BasePool := (.leaf ⟨((9395, -2764, 2048), (-3380,
    -8525, 4000), (640, -4448, -8939)), 1, 5, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0294 : BasePool := (.leaf ⟨((-245, 10000, -200), (-9040,
    -307, -4276), (-4280, 76, 9043)), 1, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0295 : BasePool := (.node gPool8p75_pool75Part0293
    gPool8p75_pool75Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0296 : BasePool := (.leaf ⟨((-9605, 340, -2780), (2780,
    2363, -9316), (340, -9716, -2363)), 1, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0297 : BasePool := (.leaf ⟨((5755, -8060, 1420), (6700,
    3643, -6476), (4700, 4676, 7493)), 1, 5, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0298 : BasePool := (.node gPool8p75_pool75Part0296
    gPool8p75_pool75Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0299 : BasePool := (.node gPool8p75_pool75Part0295
    gPool8p75_pool75Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0300 : BasePool := (.node gPool8p75_pool75Part0292
    gPool8p75_pool75Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0301 : BasePool := (.leaf ⟨((7435, -3632, -5624), (1520,
    9101, -3868), (6520, 2020, 7315)), 1, 6,
    1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0302 : BasePool := (.leaf ⟨((-2765, -9548, -1136),
    (-8780,
    2989, -3752), (3920, -40, -9205)), 1, 6, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0303 : BasePool := (.node gPool8p75_pool75Part0301
    gPool8p75_pool75Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0304 : BasePool := (.leaf ⟨((3835, 7132, -5876), (620,
    6149,
    7868), (9220, -3380, 1915)), 1, 6, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0305 : BasePool := (.leaf ⟨((-7795, -4, 6272), (-4220,
    7405,
    -5240), (-4640, -6728, -5771)), 1, 6, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0306 : BasePool := (.node gPool8p75_pool75Part0304
    gPool8p75_pool75Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0307 : BasePool := (.node gPool8p75_pool75Part0303
    gPool8p75_pool75Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0308 : BasePool := (.leaf ⟨((-9365, 2176, -2768), (3520,
    5965, -7220), (80, -7732, -6349)), 1, 6,
    23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0309 : BasePool := (.leaf ⟨((8845, -4676, -32), (580,
    1165,
    -9920), (4640, 8768, 1301)), 1, 6, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0310 : BasePool := (.node gPool8p75_pool75Part0308
    gPool8p75_pool75Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0311 : BasePool := (.leaf ⟨((4403, 1904, -8780), (-7504,
    -4597, -4760), (-4940, 8680, -595)), 2, 1, 9,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0312 : BasePool := (.leaf ⟨((5075, 7700, 3880), (-812,
    4909,
    -8680), (-8584, 4088, 3115)), 2, 1, 18,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0313 : BasePool := (.node gPool8p75_pool75Part0311
    gPool8p75_pool75Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0314 : BasePool := (.node gPool8p75_pool75Part0310
    gPool8p75_pool75Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0315 : BasePool := (.node gPool8p75_pool75Part0307
    gPool8p75_pool75Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0316 : BasePool := (.node gPool8p75_pool75Part0300
    gPool8p75_pool75Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0317 : BasePool := (.node gPool8p75_pool75Part0285
    gPool8p75_pool75Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0318 : BasePool := (.leaf ⟨((8845, -3620, 2960), (-3364,
    -9325,
    -1352), (3248, 200, -9461)), 2, 2, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0319 : BasePool := (.leaf ⟨((3835, 8980, 2180), (7004,
    -1285, -7028),
    (-6028, 4220, -6779)), 2, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0320 : BasePool := (.node gPool8p75_pool75Part0318
    gPool8p75_pool75Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0321 : BasePool := (.leaf ⟨((-4435, 7220, 5320), (-76,
    -5965, 8032),
    (8968, 3520, 2699)), 2, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0322 : BasePool := (.leaf ⟨((6931, -7160, -892), (-7192,
    -6955, -56), (-580,
    680, -9965)), 2, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0323 : BasePool := (.node gPool8p75_pool75Part0321
    gPool8p75_pool75Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0324 : BasePool := (.node gPool8p75_pool75Part0320
    gPool8p75_pool75Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0325 : BasePool := (.leaf ⟨((-7987, 4820, 3616), (340,
    6355,
    -7720),
    (-6016, -6040, -5237)), 2, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0326 : BasePool := (.leaf ⟨((-3853, -5380, 7504), (9220,
    -1805, 3440),
    (-496, 8240, 5653)), 2, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0327 : BasePool := (.node gPool8p75_pool75Part0325
    gPool8p75_pool75Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0328 : BasePool := (.leaf ⟨((-1595, 5044, 8492), (-580,
    -8635, 5020),
    (9860, 308, 1669)), 2, 5, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0329 : BasePool := (.leaf ⟨((9355, -3080, 1760), (440,
    5933,
    8044), (-3520,
    -7444, 5683)), 2, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0330 : BasePool := (.node gPool8p75_pool75Part0328
    gPool8p75_pool75Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0331 : BasePool := (.node gPool8p75_pool75Part0327
    gPool8p75_pool75Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0332 : BasePool := (.node gPool8p75_pool75Part0324
    gPool8p75_pool75Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0333 : BasePool := (.leaf ⟨((6931, -892, -7160), (-580,
    -9965, 680), (-7192, -56, -6955)), 3, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0334 : BasePool := (.leaf ⟨((5771, 928, 8120), (8000,
    -2675,
    -5380), (1672, 9596, -2285)), 3, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0335 : BasePool := (.node gPool8p75_pool75Part0333
    gPool8p75_pool75Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0336 : BasePool := (.leaf ⟨((3835, 2180, 8980), (-6028,
    -6779, 4220), (7004, -7028, -1285)), 3, 1, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0337 : BasePool := (.leaf ⟨((8845, 2960, -3620), (3248,
    -9461, 200), (-3364, -1352, -9325)), 3, 1, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0338 : BasePool := (.node gPool8p75_pool75Part0336
    gPool8p75_pool75Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0339 : BasePool := (.node gPool8p75_pool75Part0335
    gPool8p75_pool75Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0340 : BasePool := (.leaf ⟨((-5621, -280,
    8272), (5528, 7315, 4004), (-6160, 6820, -3955)), 3, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0341 : BasePool := (.leaf ⟨((1165, 8480, -5180),
    (-5536, 4885, 6752), (8252, 2080, 5261)), 3, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0342 : BasePool := (.node gPool8p75_pool75Part0340
    gPool8p75_pool75Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0343 : BasePool := (.leaf ⟨((5075, 3880, 7700),
    (8584, -3115, -4088), (812, 8680, -4909)), 3, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0344 : BasePool := (.leaf ⟨((4403, -8780, 1904), (4940,
    595, -8680), (7504, 4760, 4597)), 3, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0345 : BasePool := (.node gPool8p75_pool75Part0343
    gPool8p75_pool75Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0346 : BasePool := (.node gPool8p75_pool75Part0342
    gPool8p75_pool75Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0347 : BasePool := (.node gPool8p75_pool75Part0339
    gPool8p75_pool75Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0348 : BasePool := (.node gPool8p75_pool75Part0332
    gPool8p75_pool75Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0349 : BasePool := (.leaf ⟨((-9107, 3176, -2660), (824,
    -4907, -8680), (-4060, -8120, 4205)), 3, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0350 : BasePool := (.leaf ⟨((-7987, 3616, 4820), (6016,
    5237, 6040), (-340, 7720, -6355)), 3, 4, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0351 : BasePool := (.node gPool8p75_pool75Part0349
    gPool8p75_pool75Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0352 : BasePool := (.leaf ⟨((-9275, 1724, -3332), (2380,
    -4165, -8780), (-2900, -8932, 3451)), 3, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0353 : BasePool := (.leaf ⟨((-3115, -9272, -2104),
    (-1880,
    2771, -9428), (9320, -2540, -2605)), 3, 6, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0354 : BasePool := (.node gPool8p75_pool75Part0352
    gPool8p75_pool75Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0355 : BasePool := (.node gPool8p75_pool75Part0351
    gPool8p75_pool75Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0356 : BasePool := (.leaf ⟨((8275, 4376, 3532), (1880,
    -8075, 5600), (5300, -3968, -7501)), 3, 6, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0357 : BasePool := (.leaf ⟨((-1595, 8492, 5044), (9860,
    1669, 308), (-580, 5020, -8635)), 3, 6, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0358 : BasePool := (.node gPool8p75_pool75Part0356
    gPool8p75_pool75Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0359 : BasePool := (.leaf ⟨((5365, -8120, 2320), (-8120,
    -4205, 4060), (-2320, -4060, -8845)), 1, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0360 : BasePool := (.leaf ⟨((7685, -3364, -5452), (-580,
    -8845, 4640), (-6380, -3248, -6989)), 1, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0361 : BasePool := (.node gPool8p75_pool75Part0359
    gPool8p75_pool75Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0362 : BasePool := (.node gPool8p75_pool75Part0358
    gPool8p75_pool75Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0363 : BasePool := (.node gPool8p75_pool75Part0355
    gPool8p75_pool75Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0364 : BasePool := (.leaf ⟨((1595, -580, -9860), (2204,
    -9715, 928), (-9628, -2320, -1421)),
    2, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0365 : BasePool := (.leaf ⟨((3335, -230, -9430), (1334,
    9913, 230), (9338, -1334, 3335)), 3, 4, 0,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0366 : BasePool := (.node gPool8p75_pool75Part0364
    gPool8p75_pool75Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0367 : BasePool := (.leaf ⟨((-8645, -4820, 1460), (-980,
    -1235, -9880), (4940, -8680, 595)), 2, 0,
    9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0368 : BasePool := (.leaf ⟨((3595, -9320, 560), (8680,
    3115,
    -3880), (3440, 1880, 9205)), 2, 0, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0369 : BasePool := (.node gPool8p75_pool75Part0367
    gPool8p75_pool75Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0370 : BasePool := (.node gPool8p75_pool75Part0366
    gPool8p75_pool75Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0371 : BasePool := (.leaf ⟨((-6125, -7880, -700), (5800,
    -5075, 6380), (-5380, 3500, 7675)),
    2, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0372 : BasePool := (.leaf ⟨((-8169, -4770, -3258), (630,
    -6345, 7710), (-5742, 6090, 5481)), 0, 3,
    1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0373 : BasePool := (.node gPool8p75_pool75Part0371
    gPool8p75_pool75Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0374 : BasePool := (.leaf ⟨((-903, 9810, -1746), (3654,
    -1305, -9222), (-9270, -1470, -3465)), 0,
    3, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0375 : BasePool := (.leaf ⟨((-903, -1746, 9810), (-9270,
    -3465, -1470), (3654, -9222, -1305)), 0, 4,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0376 : BasePool := (.node gPool8p75_pool75Part0374
    gPool8p75_pool75Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0377 : BasePool := (.node gPool8p75_pool75Part0373
    gPool8p75_pool75Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0378 : BasePool := (.node gPool8p75_pool75Part0370
    gPool8p75_pool75Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0379 : BasePool := (.node gPool8p75_pool75Part0363
    gPool8p75_pool75Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0380 : BasePool := (.node gPool8p75_pool75Part0348
    gPool8p75_pool75Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0381 : BasePool := (.node gPool8p75_pool75Part0317
    gPool8p75_pool75Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0382 : BasePool := (.leaf ⟨((-3465, 4386, 8298), (-6330,
    -7623, 1386), (6930, -4770, 5415)), 0, 5, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0383 : BasePool := (.leaf ⟨((7065, -4662, 5334), (6930,
    2985,
    -6570), (1470, 8334, 5337)), 0, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0384 : BasePool := (.node gPool8p75_pool75Part0382
    gPool8p75_pool75Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0385 : BasePool := (.leaf ⟨((-3465, 8298, 4386), (-6930,
    -5415, 4770), (6330, -1386, 7623)), 0, 6, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0386 : BasePool := (.leaf ⟨((9037, 3916, -1760), (-3916,
    5837,
    -7120), (-1760, 7120, 6805)), 1, 1, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0387 : BasePool := (.node gPool8p75_pool75Part0385
    gPool8p75_pool75Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0388 : BasePool := (.node gPool8p75_pool75Part0384
    gPool8p75_pool75Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0389 : BasePool := (.leaf ⟨((9037, -1760, 3916),
    (1760, -6805, -7120), (3916, 7120, -5837)), 1, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0390 : BasePool := (.leaf ⟨((-9139, -400, 4052), (3952,
    1525, 9064), (-980, 9880, -1235)), 1, 3, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0391 : BasePool := (.node gPool8p75_pool75Part0389
    gPool8p75_pool75Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0392 : BasePool := (.leaf ⟨((7571, -5128, -4060),
    (6280, 7435, 2320), (1828, -4304, 8845)), 1, 4, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0393 : BasePool := (.leaf ⟨((-4045, 1760, 8980), (-6560,
    -7403, -1504), (6380, -6496, 4147)), 2, 5, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0394 : BasePool := (.node gPool8p75_pool75Part0392
    gPool8p75_pool75Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0395 : BasePool := (.node gPool8p75_pool75Part0391
    gPool8p75_pool75Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0396 : BasePool := (.node gPool8p75_pool75Part0388
    gPool8p75_pool75Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0397 : BasePool := (.leaf ⟨((-4045,
    8980, 1760), (6380, 4147, -6496), (-6560, -1504, -7403)), 3, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0398 : BasePool := (.leaf ⟨((-5655,
    7830, -2610), (4698, 5655, 6786), (6786, 2610, -6873)), 0, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0399 : BasePool := (.node gPool8p75_pool75Part0397
    gPool8p75_pool75Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0400 : BasePool := (.leaf ⟨((-9495,
    -1470, -2790), (2610, 1305, -9570), (1770, -9810, -855)), 0, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0401 : BasePool := (.leaf ⟨((4045,
    -3980, 8240), (6380, 7685, 580), (-6560, 5020, 5645)), 2, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0402 : BasePool := (.node gPool8p75_pool75Part0400
    gPool8p75_pool75Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0403 : BasePool := (.node gPool8p75_pool75Part0399
    gPool8p75_pool75Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0404 : BasePool := (.leaf ⟨((-1065, -4770, -8730), (9738,
    -2295, 66), (-2034, -8490, 4887)), 0, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0405 : BasePool := (.leaf ⟨((7335, 5130, 4470), (-6318,
    7575, 1674), (-2526, -4050, 8793)), 0, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0406 : BasePool := (.node gPool8p75_pool75Part0404
    gPool8p75_pool75Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0407 : BasePool := (.leaf ⟨((9369, -3510, -42), (-1890,
    -5145, 8370), (-2958, -7830, -5481)), 0, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0408 : BasePool := (.leaf ⟨((8845, 3760, -2780), (3248,
    -661, 9440), (3364, -9248, -1805)), 1, 1, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0409 : BasePool := (.node gPool8p75_pool75Part0407
    gPool8p75_pool75Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0410 : BasePool := (.node gPool8p75_pool75Part0406
    gPool8p75_pool75Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0411 : BasePool := (.node gPool8p75_pool75Part0403
    gPool8p75_pool75Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0412 : BasePool := (.node gPool8p75_pool75Part0396
    gPool8p75_pool75Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0413 : BasePool := (.leaf ⟨((9485, -1120, -2980), (-352,
    8939, -4480), (3164, 4352, 8435)),
    1, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0414 : BasePool := (.leaf ⟨((7637, -3784, 5240), (6184,
    6637, -4220), (-1880, 6460, 7405)), 1, 1,
    9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0415 : BasePool := (.node gPool8p75_pool75Part0413
    gPool8p75_pool75Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0416 : BasePool := (.leaf ⟨((9485, -2980, -1120), (-3164,
    -8435, -4352), (352, 4480, -8939)), 1,
    2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0417 : BasePool := (.leaf ⟨((7637, 5240, -3784), (1880,
    -7405, -6460), (-6184, 4220, -6637)), 1, 2,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0418 : BasePool := (.node gPool8p75_pool75Part0416
    gPool8p75_pool75Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0419 : BasePool := (.node gPool8p75_pool75Part0415
    gPool8p75_pool75Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0420 : BasePool := (.leaf ⟨((8845, -2780, 3760), (-3364,
    1805, 9248), (-3248, -9440,
    661)), 1, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0421 : BasePool := (.leaf ⟨((4147, 9100, 304), (-7540,
    3245,
    5720), (5104, -2600, 8203)),
    1, 3, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0422 : BasePool := (.node gPool8p75_pool75Part0420
    gPool8p75_pool75Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0423 : BasePool := (.leaf ⟨((-1525, -9880, -400), (9064,
    -1235, -4052), (3952, -980,
    9139)), 1, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0424 : BasePool := (.leaf ⟨((8557, -4376, -2780), (-3224,
    -8693, 3760), (-4060, -2320,
    -8845)), 1, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0425 : BasePool := (.node gPool8p75_pool75Part0423
    gPool8p75_pool75Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0426 : BasePool := (.node gPool8p75_pool75Part0422
    gPool8p75_pool75Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0427 : BasePool := (.node gPool8p75_pool75Part0419
    gPool8p75_pool75Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0428 : BasePool := (.leaf ⟨((-1525, -400, -9880), (3952,
    9139,
    -980), (9064, -4052, -1235)), 1, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0429 : BasePool := (.leaf ⟨((4147, 304, 9100), (5104,
    8203,
    -2600),
    (-7540, 5720, 3245)), 1, 4, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0430 : BasePool := (.node gPool8p75_pool75Part0428
    gPool8p75_pool75Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0431 : BasePool := (.leaf ⟨((3335, -9430, 230), (-9338,
    -3335,
    -1334), (1334, 230, -9913)), 1, 2, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0432 : BasePool := (.leaf ⟨((-5771, -928, -8120), (4640,
    -8555,
    -2320), (-6728, -5104, 5365)), 3, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0433 : BasePool := (.node gPool8p75_pool75Part0431
    gPool8p75_pool75Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0434 : BasePool := (.node gPool8p75_pool75Part0430
    gPool8p75_pool75Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0435 : BasePool := (.leaf ⟨((1595, 7540, 6380),
    (-6380, -4147, 6496), (7540, -5104, 4147)), 3, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0436 : BasePool := (.leaf ⟨((8439, -4698, 2610),
    (-5202, -8361, 1770), (1350, -2850, -9495)), 0, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0437 : BasePool := (.node gPool8p75_pool75Part0435
    gPool8p75_pool75Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0438 : BasePool := (.leaf ⟨((5481, -3630,
    7542), (6090, -4455, -6570), (5742, 8190, -231)), 0, 3, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0439 : BasePool := (.leaf ⟨((9331, 2020, 2992),
    (1508, -9715, 1856), (3280, -1280, -9365)), 1, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0440 : BasePool := (.node gPool8p75_pool75Part0438
    gPool8p75_pool75Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0441 : BasePool := (.node gPool8p75_pool75Part0437
    gPool8p75_pool75Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0442 : BasePool := (.node gPool8p75_pool75Part0434
    gPool8p75_pool75Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0443 : BasePool := (.node gPool8p75_pool75Part0427
    gPool8p75_pool75Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0444 : BasePool := (.node gPool8p75_pool75Part0412
    gPool8p75_pool75Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0445 : BasePool := (.leaf ⟨((1477, 7564, -6380), (836,
    -6523, -7540), (-9860, 580, -1595)), 1, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0446 : BasePool := (.leaf ⟨((3461, 5852, 7340), (5300,
    -7675, 3620), (7748, 2636, -5755)), 1, 4, 24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0447 : BasePool := (.node gPool8p75_pool75Part0445
    gPool8p75_pool75Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0448 : BasePool := (.leaf ⟨((-3667, 8756, -3160), (6644,
    83,
    -7480), (-6520, -4840, -5845)), 1, 4, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0449 : BasePool := (.leaf ⟨((-4525, -8716, -1912), (2380,
    -3245, 9160), (-8600, 3688, 3541)), 1, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0450 : BasePool := (.node gPool8p75_pool75Part0448
    gPool8p75_pool75Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0451 : BasePool := (.node gPool8p75_pool75Part0447
    gPool8p75_pool75Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0452 : BasePool := (.leaf ⟨((-1555, -836, 9848), (-9020,
    -3955, -1760), (4040, -9152, -139)), 3, 6,
    3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0453 : BasePool := (.leaf ⟨((7685, -580, -6380), (4220,
    7955, 4360), (4820, -6040, 6355)), 2, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0454 : BasePool := (.node gPool8p75_pool75Part0452
    gPool8p75_pool75Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0455 : BasePool := (.leaf ⟨((9639, 1902, -1890), (2202,
    -9639, 1530), (-1530, -1890, -9705)), 0, 1, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0456 : BasePool := (.leaf ⟨((8505, 450, 5250), (3510,
    6951,
    -6282), (-3930, 7182, 5751)), 0, 5, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0457 : BasePool := (.node gPool8p75_pool75Part0455
    gPool8p75_pool75Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0458 : BasePool := (.node gPool8p75_pool75Part0454
    gPool8p75_pool75Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0459 : BasePool := (.node gPool8p75_pool75Part0451
    gPool8p75_pool75Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0460 : BasePool := (.leaf ⟨((-3667, -3160, 8756), (-6520,
    -5845, -4840), (6644, -7480, 83)),
    1, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0461 : BasePool := (.leaf ⟨((3461, 7340, 5852), (7748,
    -5755, 2636), (5300, 3620, -7675)), 1, 3, 3,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0462 : BasePool := (.node gPool8p75_pool75Part0460
    gPool8p75_pool75Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0463 : BasePool := (.leaf ⟨((1477, -6380, 7564), (-9860,
    -1595, 580), (836, -7540, -6523)), 1, 3,
    12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0464 : BasePool := (.leaf ⟨((3605, -9040, -2320), (2320,
    3277, -9164), (9040, 2764, 3277)), 1, 5, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0465 : BasePool := (.node gPool8p75_pool75Part0463
    gPool8p75_pool75Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0466 : BasePool := (.node gPool8p75_pool75Part0462
    gPool8p75_pool75Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0467 : BasePool := (.leaf ⟨((-9019, 2708, -3380), (4060,
    8005, -4420), (1508, -5356, -8315)),
    2, 1, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0468 : BasePool := (.leaf ⟨((-1555, 9848, -836), (4040,
    -139, -9152), (-9020, -1760, -3955)), 2,
    5, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0469 : BasePool := (.node gPool8p75_pool75Part0467
    gPool8p75_pool75Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0470 : BasePool := (.leaf ⟨((3335, -9430, -230), (-6670,
    -2185, -7130), (6670, 2530, -7015)),
    2, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0471 : BasePool := (.leaf ⟨((1421, -9628, -2320), (9860,
    1595, -580), (928, -2204, 9715)), 1, 4,
    12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0472 : BasePool := (.node gPool8p75_pool75Part0470
    gPool8p75_pool75Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0473 : BasePool := (.node gPool8p75_pool75Part0469
    gPool8p75_pool75Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0474 : BasePool := (.node gPool8p75_pool75Part0466
    gPool8p75_pool75Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0475 : BasePool := (.node gPool8p75_pool75Part0459
    gPool8p75_pool75Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0476 : BasePool := (.leaf ⟨((4843, -4640, -7424), (4640,
    8555, -2320),
    (7424, -2320, 6293)), 1, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0477 : BasePool := (.leaf ⟨((-6233, 7406, 2530), (-6670,
    -3335, -6670),
    (-4094, -5842, 7015)), 3, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0478 : BasePool := (.node gPool8p75_pool75Part0476
    gPool8p75_pool75Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0479 : BasePool := (.leaf ⟨((-5515, -8320, 680), (-6080,
    3445,
    -7160), (5720, -4360, -6955)), 1, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0480 : BasePool := (.leaf ⟨((9705, -90, 2430), (-1530,
    7545,
    6390),
    (-1890, -6570, 7305)), 0, 0, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0481 : BasePool := (.node gPool8p75_pool75Part0479
    gPool8p75_pool75Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0482 : BasePool := (.node gPool8p75_pool75Part0478
    gPool8p75_pool75Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0483 : BasePool := (.leaf ⟨((-8045, -2660, -5320),
    (-2660,
    -6395, 7220), (-5320, 7220, 4435)), 2, 0, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0484 : BasePool := (.leaf ⟨((2005, 5720, 7960), (7720,
    4085,
    -4880), (-6040, 7120, -3595)), 3, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0485 : BasePool := (.node gPool8p75_pool75Part0483
    gPool8p75_pool75Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0486 : BasePool := (.leaf ⟨((2985, -6570, -6930), (8334,
    5337, -1470), (4662, -5334, 7065)), 0, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0487 : BasePool := (.leaf ⟨((2985, -6930, -6570), (4662,
    7065,
    -5334), (8334, -1470, 5337)), 0, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0488 : BasePool := (.node gPool8p75_pool75Part0486
    gPool8p75_pool75Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0489 : BasePool := (.node gPool8p75_pool75Part0485
    gPool8p75_pool75Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0490 : BasePool := (.node gPool8p75_pool75Part0482
    gPool8p75_pool75Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0491 : BasePool := (.leaf ⟨((-5481, -8370,
    42), (7830, -5145, -3510), (2958, -1890, 9369)), 0, 2, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0492 : BasePool := (.leaf ⟨((-8169, -3258, 4770),
    (-5742, 5481, -6090), (-630, -7710, -6345)), 0, 4, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0493 : BasePool := (.node gPool8p75_pool75Part0491
    gPool8p75_pool75Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0494 : BasePool := (.leaf ⟨((1675, -5600,
    -8120), (-7168, -6349, 2900), (-6776, 5332, -5075)), 1, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0495 : BasePool := (.leaf ⟨((7435, -1520,
    6520), (3632, 9101, -2020), (-5624, 3868, 7315)), 1, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0496 : BasePool := (.node gPool8p75_pool75Part0494
    gPool8p75_pool75Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0497 : BasePool := (.node gPool8p75_pool75Part0493
    gPool8p75_pool75Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0498 : BasePool := (.leaf ⟨((3725, -4000, -8380), (3392,
    -7819, 5240), (-8644, -4792, -1555)), 1, 1, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0499 : BasePool := (.leaf ⟨((7435, 6520, -1520), (5624,
    -7315, -3868), (-3632, 2020, -9101)), 1, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0500 : BasePool := (.node gPool8p75_pool75Part0498
    gPool8p75_pool75Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0501 : BasePool := (.leaf ⟨((-3539, 340, 9352), (7148,
    -6355, 2936), (6040, 7720, 2005)), 1, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0502 : BasePool := (.leaf ⟨((-8243, 4480, -3476), (-1280,
    -7445, -6560), (-5524, -4960, 6707)), 1, 3, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0503 : BasePool := (.node gPool8p75_pool75Part0501
    gPool8p75_pool75Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0504 : BasePool := (.node gPool8p75_pool75Part0500
    gPool8p75_pool75Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0505 : BasePool := (.node gPool8p75_pool75Part0497
    gPool8p75_pool75Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0506 : BasePool := (.node gPool8p75_pool75Part0490
    gPool8p75_pool75Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0507 : BasePool := (.node gPool8p75_pool75Part0475
    gPool8p75_pool75Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0508 : BasePool := (.node gPool8p75_pool75Part0444
    gPool8p75_pool75Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0509 : BasePool := (.node gPool8p75_pool75Part0381
    gPool8p75_pool75Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p75_pool75Part0510 : BasePool := (.node gPool8p75_pool75Part0254
    gPool8p75_pool75Part0509)

/-- Generated certificate root. -/
noncomputable def pool75 : BasePool := gPool8p75_pool75Part0510

theorem pool75_ok : poolValid 23 29 dirs23 dirs29 pool75 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
