/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p58 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool58` for the quad geo pool8p58 case. -/
noncomputable abbrev gPool8p58_pool58Part0000 : BasePool := (.leaf ⟨((9589, 2248, -1760), (-760,
    7955, 6020), (2752, -5636, 7795)), 1, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0001 : BasePool := (.leaf ⟨((-8683, 944, 4880), (-3056,
    6733,
    -6740), (-3920, -7340, -5555)), 1, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0002 : BasePool := (.node gPool8p58_pool58Part0000
    gPool8p58_pool58Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0003 : BasePool := (.leaf ⟨((7795, -1760, -6020), (2752,
    9589, 760), (5636, -2248, 7955)), 1, 4, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0004 : BasePool := (.leaf ⟨((-5365, 3920, -7480), (-7888,
    -5491,
    2780), (-3016, 7388, 6035)), 1, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0005 : BasePool := (.node gPool8p58_pool58Part0003
    gPool8p58_pool58Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0006 : BasePool := (.node gPool8p58_pool58Part0002
    gPool8p58_pool58Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0007 : BasePool := (.leaf ⟨((-3661, 4448, 8180),
    (-6080, 5515, -5720), (-7052, -7064, 685)), 1, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0008 : BasePool := (.leaf ⟨((4819, 1708, -8600), (-6740,
    -5555, -4880), (-5608, 8144, -1525)), 1, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0009 : BasePool := (.node gPool8p58_pool58Part0007
    gPool8p58_pool58Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0010 : BasePool := (.leaf ⟨((4027, 8764, -2660),
    (1036, -3323, -9380), (-9100, 3500, -2245)), 1, 4, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0011 : BasePool := (.leaf ⟨((9019, 1708, -3980),
    (580, 8635, 5020), (4292, -4756, 7685)), 1, 4, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0012 : BasePool := (.node gPool8p58_pool58Part0010
    gPool8p58_pool58Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0013 : BasePool := (.node gPool8p58_pool58Part0009
    gPool8p58_pool58Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0014 : BasePool := (.node gPool8p58_pool58Part0006
    gPool8p58_pool58Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0015 : BasePool := (.leaf ⟨((-8435, 2980, 4480), (-3292,
    3731, -8680), (-4256, -8792, -2165)), 1, 4, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0016 : BasePool := (.leaf ⟨((-5365, 3632, -7624), (2320,
    -8051, -5468), (-8120, -4700, 3475)), 1, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0017 : BasePool := (.node gPool8p58_pool58Part0015
    gPool8p58_pool58Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0018 : BasePool := (.leaf ⟨((755, 4220, -9040), (7300,
    -6413, -2384), (-6800, -6416, -3563)), 1, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0019 : BasePool := (.leaf ⟨((-955, 7580, -6460), (-7220,
    -4997, -4796), (-6860, 4204, 5947)), 1, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0020 : BasePool := (.node gPool8p58_pool58Part0018
    gPool8p58_pool58Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0021 : BasePool := (.node gPool8p58_pool58Part0017
    gPool8p58_pool58Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0022 : BasePool := (.leaf ⟨((-8645, 3748, 3364), (-1460,
    -8261, 5452), (4820, 4220, 7685)), 1, 5, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0023 : BasePool := (.leaf ⟨((2605, -620, 9640), (-2540,
    -9677, 64), (9320, -2464, -2677)), 1, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0024 : BasePool := (.node gPool8p58_pool58Part0022
    gPool8p58_pool58Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0025 : BasePool := (.leaf ⟨((2245, 9100, -3500), (-8260,
    -133, -5644), (-5180, 4156, 7483)), 1, 5, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0026 : BasePool := (.leaf ⟨((5365, -6728, 5104), (7480,
    979,
    -6572), (3920, 7340, 5555)), 1, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0027 : BasePool := (.node gPool8p58_pool58Part0025
    gPool8p58_pool58Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0028 : BasePool := (.node gPool8p58_pool58Part0024
    gPool8p58_pool58Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0029 : BasePool := (.node gPool8p58_pool58Part0021
    gPool8p58_pool58Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0030 : BasePool := (.node gPool8p58_pool58Part0014
    gPool8p58_pool58Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0031 : BasePool := (.leaf ⟨((-3445, -568, -9376), (4360,
    8749, -2132), (8320, -4820,
    -2765)), 1, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0032 : BasePool := (.leaf ⟨((-755, -9920, 1060), (-8800,
    1163, 4616), (-4700, -584,
    -8813)), 1, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0033 : BasePool := (.node gPool8p58_pool58Part0031
    gPool8p58_pool58Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0034 : BasePool := (.leaf ⟨((-8851, 2332, 4040), (2660,
    -4595, 8480), (3832,
    8576, 3445)), 3, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0035 : BasePool := (.leaf ⟨((1421, 928, 9860), (-4960,
    -8555, 1520), (8572, -5104,
    -755)), 3, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0036 : BasePool := (.node gPool8p58_pool58Part0034
    gPool8p58_pool58Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0037 : BasePool := (.node gPool8p58_pool58Part0033
    gPool8p58_pool58Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0038 : BasePool := (.leaf ⟨((2605, -4360, 8620), (8408,
    5419, 200), (-4756,
    7192, 5075)), 3, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0039 : BasePool := (.leaf ⟨((3731, 9208, -1180), (9160,
    -3445, 2080), (1508, -1856,
    -9715)), 3, 1, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0040 : BasePool := (.node gPool8p58_pool58Part0038
    gPool8p58_pool58Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0041 : BasePool := (.leaf ⟨((-2197, 5104, -8320), (9104,
    4147, 140), (3520, -7540,
    -5555)), 3, 1, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0042 : BasePool := (.leaf ⟨((-3917, -7756, 4960), (4556,
    -6317, -6280), (8000, -200,
    6005)), 3, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0043 : BasePool := (.node gPool8p58_pool58Part0041
    gPool8p58_pool58Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0044 : BasePool := (.node gPool8p58_pool58Part0040
    gPool8p58_pool58Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0045 : BasePool := (.node gPool8p58_pool58Part0037
    gPool8p58_pool58Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0046 : BasePool := (.leaf ⟨((-7435, 2320, -6280), (6128,
    -1421,
    -7780), (-2696, -9628, -365)), 3, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0047 : BasePool := (.leaf ⟨((-2933, 9056, -3080), (-5056,
    1267,
    8540), (8120, 4060, 4205)), 3, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0048 : BasePool := (.node gPool8p58_pool58Part0046
    gPool8p58_pool58Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0049 : BasePool := (.leaf ⟨((389, 5452, -8380), (9860,
    -1595,
    -580), (-1652, -8236, -5435)), 3, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0050 : BasePool := (.leaf ⟨((7795, -1540, -6080), (2948,
    -7661,
    5720), (-5536, -6248, -5515)), 3, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0051 : BasePool := (.node gPool8p58_pool58Part0049
    gPool8p58_pool58Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0052 : BasePool := (.node gPool8p58_pool58Part0048
    gPool8p58_pool58Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0053 : BasePool := (.leaf ⟨((-9325, -200, 3620),
    (3608, 469, 9320), (-356, 9992, -365)), 3, 1, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0054 : BasePool := (.leaf ⟨((-3973, -9164, -580), (-8764,
    3973, -2740), (2740, -580, -9605)), 3, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0055 : BasePool := (.node gPool8p58_pool58Part0053
    gPool8p58_pool58Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0056 : BasePool := (.leaf ⟨((-4045, -6560, 6380),
    (8128, 629, 5800), (-4204, 7528, 5075)), 3, 1, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0057 : BasePool := (.leaf ⟨((-6061, 5452, -5800), (-3700,
    4525, 8120), (7048, 7064, -725)), 3, 1, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0058 : BasePool := (.node gPool8p58_pool58Part0056
    gPool8p58_pool58Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0059 : BasePool := (.node gPool8p58_pool58Part0055
    gPool8p58_pool58Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0060 : BasePool := (.node gPool8p58_pool58Part0052
    gPool8p58_pool58Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0061 : BasePool := (.node gPool8p58_pool58Part0045
    gPool8p58_pool58Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0062 : BasePool := (.node gPool8p58_pool58Part0030
    gPool8p58_pool58Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0063 : BasePool := (.leaf ⟨((-3541, 1912, -9160), (-8600,
    -4525, 2380), (-3688, 8716, 3245)), 3, 1, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0064 : BasePool := (.leaf ⟨((2317, 5456, -8060), (-5456,
    -6133, -5720), (-8060, 5720, 1555)), 3, 1, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0065 : BasePool := (.node gPool8p58_pool58Part0063
    gPool8p58_pool58Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0066 : BasePool := (.leaf ⟨((-5573, 1100, 8236), (-4420,
    8005, -4060), (-7036, -5900, -3973)), 3, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0067 : BasePool := (.leaf ⟨((-9005, 20, 4360), (-1516,
    -9395, -3088), (4088, -3440, 8459)), 3, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0068 : BasePool := (.node gPool8p58_pool58Part0066
    gPool8p58_pool58Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0069 : BasePool := (.node gPool8p58_pool58Part0065
    gPool8p58_pool58Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0070 : BasePool := (.leaf ⟨((5515, 5720, -6080), (-7064,
    -685, -7052), (-4448, 8180, 3661)), 3, 2,
    6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0071 : BasePool := (.leaf ⟨((-5555, 4880, -6740), (8144,
    1525, -5608), (-1708, -8600, -4819)), 3, 2, 8,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0072 : BasePool := (.node gPool8p58_pool58Part0070
    gPool8p58_pool58Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0073 : BasePool := (.leaf ⟨((965, -4220, 9020), (3476,
    8635,
    3668), (-9332, 2780, 2299)), 3, 2, 9,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0074 : BasePool := (.leaf ⟨((2803, 80, 9604), (400, 9995,
    -200), (-9596, 440, 2797)), 3, 2, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0075 : BasePool := (.node gPool8p58_pool58Part0073
    gPool8p58_pool58Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0076 : BasePool := (.node gPool8p58_pool58Part0072
    gPool8p58_pool58Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0077 : BasePool := (.node gPool8p58_pool58Part0069
    gPool8p58_pool58Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0078 : BasePool := (.leaf ⟨((-1805, -5380, -8240),
    (-5884,
    -6125, 5288), (-7888, 5800,
    -2059)), 3, 2, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0079 : BasePool := (.leaf ⟨((5075, -6380, -5800), (-1516,
    5965, -7888), (8488, 4880,
    2059)), 3, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0080 : BasePool := (.node gPool8p58_pool58Part0078
    gPool8p58_pool58Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0081 : BasePool := (.leaf ⟨((1675, -1120, -9800), (-9856,
    205, -1708), (392, 9940,
    -1069)), 3, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0082 : BasePool := (.leaf ⟨((-3277, -4640, -8236),
    (-4640,
    -6805, 5680), (-8236, 5680,
    77)), 3, 2, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0083 : BasePool := (.node gPool8p58_pool58Part0081
    gPool8p58_pool58Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0084 : BasePool := (.node gPool8p58_pool58Part0080
    gPool8p58_pool58Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0085 : BasePool := (.leaf ⟨((-4205, 3080, -8540), (-1624,
    -9515, -2632),
    (-8932, 280, 4499)), 3, 2, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0086 : BasePool := (.leaf ⟨((-5387, 6800, 4984), (-8240,
    -2995, -4820),
    (-1784, -6700, 7213)), 3, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0087 : BasePool := (.node gPool8p58_pool58Part0085
    gPool8p58_pool58Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0088 : BasePool := (.leaf ⟨((-2989, -7220, 6248), (4148,
    4915,
    7664), (-8600, 4880, 1525)), 3, 2, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0089 : BasePool := (.leaf ⟨((-7637, 1880, 6184), (-5240,
    -7405,
    -4220), (3784, -6460, 6637)), 3, 2, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0090 : BasePool := (.node gPool8p58_pool58Part0088
    gPool8p58_pool58Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0091 : BasePool := (.node gPool8p58_pool58Part0087
    gPool8p58_pool58Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0092 : BasePool := (.node gPool8p58_pool58Part0084
    gPool8p58_pool58Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0093 : BasePool := (.node gPool8p58_pool58Part0077
    gPool8p58_pool58Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0094 : BasePool := (.leaf ⟨((-3149,
    1760, -9332), (832, 9845, 1576), (9460, -280, -3245)), 3, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0095 : BasePool := (.leaf ⟨((-5573, -4420,
    7036), (-1100, -8005, -5900), (8236, -4060, 3973)), 3, 2, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0096 : BasePool := (.node gPool8p58_pool58Part0094
    gPool8p58_pool58Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0097 : BasePool := (.leaf ⟨((3917,
    -8000, 4556), (-4960, -6005, -6280), (7756, 200, -6317)), 3, 2, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0098 : BasePool := (.leaf ⟨((-3445,
    8320, -4360), (-9376, -2765, 2132), (568, 4820, 8749)), 3, 2, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0099 : BasePool := (.node gPool8p58_pool58Part0097
    gPool8p58_pool58Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0100 : BasePool := (.node gPool8p58_pool58Part0096
    gPool8p58_pool58Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0101 : BasePool := (.leaf ⟨((781, 1280, 9892), (-3392,
    9365,
    -944), (-9380, -3280, 1165)), 3, 3, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0102 : BasePool := (.leaf ⟨((4997,
    5380, -6796), (4820, 4795, 7340), (7204, -6940, -197)), 3, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0103 : BasePool := (.node gPool8p58_pool58Part0101
    gPool8p58_pool58Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0104 : BasePool := (.leaf ⟨((-83,
    -4840, -8756), (-7480, 5845, -3160), (6644, 6520, -3667)), 3, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0105 : BasePool := (.leaf ⟨((3955,
    -6820, 6160), (-4004, -7315, -5528), (8272, -280, -5621)), 3, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0106 : BasePool := (.node gPool8p58_pool58Part0104
    gPool8p58_pool58Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0107 : BasePool := (.node gPool8p58_pool58Part0103
    gPool8p58_pool58Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0108 : BasePool := (.node gPool8p58_pool58Part0100
    gPool8p58_pool58Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0109 : BasePool := (.leaf ⟨((4619, 5200, -7192), (2192,
    -8525, -4756), (-8600, 620, -5075)), 3, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0110 : BasePool := (.leaf ⟨((-6131, 1760, 7708), (1408,
    -9355, 3256), (7780, 3080, 5485)), 3, 3, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0111 : BasePool := (.node gPool8p58_pool58Part0109
    gPool8p58_pool58Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0112 : BasePool := (.leaf ⟨((563, 2320, 9716), (4880,
    -8555,
    1760), (8716, 4640, -1613)), 3, 3, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0113 : BasePool := (.leaf ⟨((-9493, -1760, 2624), (1760,
    3955, 9020), (-2624, 9020, -3443)), 3, 3, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0114 : BasePool := (.node gPool8p58_pool58Part0112
    gPool8p58_pool58Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0115 : BasePool := (.node gPool8p58_pool58Part0111
    gPool8p58_pool58Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0116 : BasePool := (.leaf ⟨((-5243, 7676, -3700), (3476,
    5893, 7300), (7780, 2540, -5755)), 4, 1, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0117 : BasePool := (.leaf ⟨((-2285, 8120, -5380), (-1672,
    -5771, -8000), (-9596, -928, 2675)), 4, 1, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0118 : BasePool := (.node gPool8p58_pool58Part0116
    gPool8p58_pool58Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0119 : BasePool := (.leaf ⟨((3451, 8468, -4060), (4060,
    2555, 8780), (8468, -4676, -2555)), 4, 1, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0120 : BasePool := (.leaf ⟨((1141, 1088, -9880), (-9440,
    -2995, -1420), (-3112, 9484, 685)), 4, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0121 : BasePool := (.node gPool8p58_pool58Part0119
    gPool8p58_pool58Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0122 : BasePool := (.node gPool8p58_pool58Part0118
    gPool8p58_pool58Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0123 : BasePool := (.node gPool8p58_pool58Part0115
    gPool8p58_pool58Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0124 : BasePool := (.node gPool8p58_pool58Part0108
    gPool8p58_pool58Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0125 : BasePool := (.node gPool8p58_pool58Part0093
    gPool8p58_pool58Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0126 : BasePool := (.node gPool8p58_pool58Part0062
    gPool8p58_pool58Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0127 : BasePool := (.leaf ⟨((4211, -7652, -4880), (-2020,
    -6035, 7720),
    (-8848, -2264, -4085)), 4, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0128 : BasePool := (.leaf ⟨((-2797, -9596, -440), (-9604,
    2803, -80),
    (200, 400, -9995)), 4, 1, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0129 : BasePool := (.node gPool8p58_pool58Part0127
    gPool8p58_pool58Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0130 : BasePool := (.leaf ⟨((1421, 928, -9860), (-4960,
    -8555, -1520),
    (-8572, 5104, -755)), 4, 1, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0131 : BasePool := (.leaf ⟨((9019, 3980, -1708), (-4292,
    7685, -4756), (-580,
    5020, 8635)), 4, 2, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0132 : BasePool := (.node gPool8p58_pool58Part0130
    gPool8p58_pool58Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0133 : BasePool := (.node gPool8p58_pool58Part0129
    gPool8p58_pool58Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0134 : BasePool := (.leaf ⟨((7085, 1420, -6920), (-6796,
    4045,
    -6128), (1928, 9040, 3829)), 4, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0135 : BasePool := (.leaf ⟨((7699, -1240, -6268), (1768,
    9845, 224),
    (6140, -1280, 7795)), 4, 2, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0136 : BasePool := (.node gPool8p58_pool58Part0134
    gPool8p58_pool58Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0137 : BasePool := (.leaf ⟨((3115, -6520, 6920), (-8984,
    365, 4388),
    (-3112, -7580, -5741)), 4, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0138 : BasePool := (.leaf ⟨((-5435, -580, -8380), (8236,
    1595, -5452),
    (1652, -9860, -389)), 4, 2, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0139 : BasePool := (.node gPool8p58_pool58Part0137
    gPool8p58_pool58Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0140 : BasePool := (.node gPool8p58_pool58Part0136
    gPool8p58_pool58Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0141 : BasePool := (.node gPool8p58_pool58Part0133
    gPool8p58_pool58Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0142 : BasePool := (.leaf ⟨((-763, -9860, 1516),
    (-7220, 1595, 6740), (-6884, -580, -7237)), 4, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0143 : BasePool := (.leaf ⟨((4907, 8680, -824), (-8120,
    4205, -4060), (-3176, 2660, 9107)), 4, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0144 : BasePool := (.node gPool8p58_pool58Part0142
    gPool8p58_pool58Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0145 : BasePool := (.leaf ⟨((4403, -4940, 7504),
    (-8780, -595, 4760), (-1904, -8680, -4597)), 4, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0146 : BasePool := (.leaf ⟨((-4883, -8380, 2456),
    (-2180, -1555, -9640), (8456, -5240, -1067)), 4, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0147 : BasePool := (.node gPool8p58_pool58Part0145
    gPool8p58_pool58Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0148 : BasePool := (.node gPool8p58_pool58Part0144
    gPool8p58_pool58Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0149 : BasePool := (.leaf ⟨((-8851,
    -2660, 3832), (-2332, -4595, -8576), (4040, -8480, 3445)), 4, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0150 : BasePool := (.leaf ⟨((3443,
    -8000, 4924), (5120, 5995, 6160), (-7876, 400, 6157)), 4, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0151 : BasePool := (.node gPool8p58_pool58Part0149
    gPool8p58_pool58Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0152 : BasePool := (.leaf ⟨((-9365,
    -3520, 80), (2176, -5965, -7732), (2768, -7220, 6349)), 4, 2, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0153 : BasePool := (.leaf ⟨((5933, -3080,
    7444), (-440, -9355, -3520), (8044, 1760, -5683)), 4, 2, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0154 : BasePool := (.node gPool8p58_pool58Part0152
    gPool8p58_pool58Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0155 : BasePool := (.node gPool8p58_pool58Part0151
    gPool8p58_pool58Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0156 : BasePool := (.node gPool8p58_pool58Part0148
    gPool8p58_pool58Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0157 : BasePool := (.node gPool8p58_pool58Part0141
    gPool8p58_pool58Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0158 : BasePool := (.leaf ⟨((-7435, -1520, 6520), (6416,
    1165, 7588), (-1912, 9820, 109)), 4, 2, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0159 : BasePool := (.leaf ⟨((6541, 4880, -5788), (7088,
    -6635, 2416), (-2660, -5680, -7795)), 4, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0160 : BasePool := (.node gPool8p58_pool58Part0158
    gPool8p58_pool58Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0161 : BasePool := (.leaf ⟨((-2387, -40, 9716), (-7880,
    -5845, -1960), (5684, -8120, 1363)), 4, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0162 : BasePool := (.leaf ⟨((-725, 1880, 9800), (3016,
    -9325, 2012), (9512, 3100, 109)), 4, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0163 : BasePool := (.node gPool8p58_pool58Part0161
    gPool8p58_pool58Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0164 : BasePool := (.node gPool8p58_pool58Part0160
    gPool8p58_pool58Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0165 : BasePool := (.leaf ⟨((9659, 1660, -2012), (-2188,
    955, -9716), (-1420, 9820, 1285)), 4, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0166 : BasePool := (.leaf ⟨((-5299, -560, -8468), (3568,
    -9205, -1624), (-7700, -3880, 5075)), 4, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0167 : BasePool := (.node gPool8p58_pool58Part0165
    gPool8p58_pool58Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0168 : BasePool := (.leaf ⟨((-2549, -5680, 7832), (-4432,
    7885, 4276), (-8600, -2380, -4525)), 4, 3, 20,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0169 : BasePool := (.leaf ⟨((9325, 3620, 200), (-3364,
    8845,
    -3248), (-1352, 2960, 9461)), 4, 3, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0170 : BasePool := (.node gPool8p58_pool58Part0168
    gPool8p58_pool58Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0171 : BasePool := (.node gPool8p58_pool58Part0167
    gPool8p58_pool58Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0172 : BasePool := (.node gPool8p58_pool58Part0164
    gPool8p58_pool58Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0173 : BasePool := (.leaf ⟨((-5965, -7220, 3520), (76,
    -4435, -8968), (8032, -5320, 2699)),
    4, 3, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0174 : BasePool := (.leaf ⟨((4717, -1180, 8744), (-5020,
    7795, 3760), (-7256, -6160, 3083)), 4, 3,
    23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0175 : BasePool := (.node gPool8p58_pool58Part0173
    gPool8p58_pool58Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0176 : BasePool := (.leaf ⟨((-8173, -5636, 1240), (5764,
    -8077, 1280), (280, 1760, 9845)), 4, 4,
    2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0177 : BasePool := (.leaf ⟨((7853, 6196, -200), (1396,
    -1453, 9800), (6040, -7720, -2005)), 4, 4, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0178 : BasePool := (.node gPool8p58_pool58Part0176
    gPool8p58_pool58Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0179 : BasePool := (.node gPool8p58_pool58Part0175
    gPool8p58_pool58Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0180 : BasePool := (.leaf ⟨((3653, -1004, -9260), (-7004,
    -6853, -2020), (-6140, 7220,
    -3205)), 4, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0181 : BasePool := (.leaf ⟨((-5165, 5720, 6380), (-1672,
    -7979, 5800), (8404, 1928,
    5075)), 4, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0182 : BasePool := (.node gPool8p58_pool58Part0180
    gPool8p58_pool58Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0183 : BasePool := (.leaf ⟨((7885, -2380, -5680), (-5452,
    -6989, -4640), (-2864,
    6752, -6805)), 4, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0184 : BasePool := (.leaf ⟨((2059, 5288, 8240), (-5800,
    -6125, 5380), (7888, -5884,
    1805)), 4, 4, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0185 : BasePool := (.node gPool8p58_pool58Part0183
    gPool8p58_pool58Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0186 : BasePool := (.node gPool8p58_pool58Part0182
    gPool8p58_pool58Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0187 : BasePool := (.node gPool8p58_pool58Part0179
    gPool8p58_pool58Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0188 : BasePool := (.node gPool8p58_pool58Part0172
    gPool8p58_pool58Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0189 : BasePool := (.node gPool8p58_pool58Part0157
    gPool8p58_pool58Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0190 : BasePool := (.leaf ⟨((-3245, 4760, 8180),
    (3592, -7381, 5720), (8756, 4792, 685)), 4, 4, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0191 : BasePool := (.leaf ⟨((-6637, 316, 7480), (-7484,
    -13, -6640), (-200, -10000, 245)), 4, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0192 : BasePool := (.node gPool8p58_pool58Part0190
    gPool8p58_pool58Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0193 : BasePool := (.leaf ⟨((1669, 308, 9860), (-5020,
    8635, 580), (-8492, -5044, 1595)), 4, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0194 : BasePool := (.leaf ⟨((5365, 4280, 7280), (6728,
    -7379,
    -620), (5104, 5228, -6835)), 4, 4, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0195 : BasePool := (.node gPool8p58_pool58Part0193
    gPool8p58_pool58Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0196 : BasePool := (.node gPool8p58_pool58Part0192
    gPool8p58_pool58Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0197 : BasePool := (.leaf ⟨((-8053, -3896, 4480),
    (3704, -9197, -1340), (4640, 580, 8845)), 4, 4, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0198 : BasePool := (.leaf ⟨((811, 1352, -9880), (9880,
    1235, 980), (1352, -9836, -1235)), 4, 4, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0199 : BasePool := (.node gPool8p58_pool58Part0197
    gPool8p58_pool58Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0200 : BasePool := (.leaf ⟨((-2555, 8780, -4060),
    (6820, 4613, 5684), (6860, -1316, -7163)), 4, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0201 : BasePool := (.leaf ⟨((-9275, -892, 3644), (3700,
    -3781, 8492), (620, 9220, 3835)), 4, 5, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0202 : BasePool := (.node gPool8p58_pool58Part0200
    gPool8p58_pool58Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0203 : BasePool := (.node gPool8p58_pool58Part0199
    gPool8p58_pool58Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0204 : BasePool := (.node gPool8p58_pool58Part0196
    gPool8p58_pool58Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0205 : BasePool := (.leaf ⟨((245, -5840,
    -8120), (2000, 7987, -5684), (9800, -1484, 1363)), 4, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0206 : BasePool := (.leaf ⟨((6035, -2264, -7652),
    (-7720, -4085, -4880), (-2020, 8848, -4211)), 4, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0207 : BasePool := (.node gPool8p58_pool58Part0205
    gPool8p58_pool58Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0208 : BasePool := (.leaf ⟨((6395, 7372,
    -2204), (-2660, -571, -9628), (-7220, 6740, 1595)), 4, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0209 : BasePool := (.leaf ⟨((3115, -3112,
    8984), (-6920, 5741, 4388), (-6520, -7580, -365)), 4, 5, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0210 : BasePool := (.node gPool8p58_pool58Part0208
    gPool8p58_pool58Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0211 : BasePool := (.node gPool8p58_pool58Part0207
    gPool8p58_pool58Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0212 : BasePool := (.leaf ⟨((8645, -980, -4940), (4060,
    7163, 5684), (2980, -6916, 6587)), 4, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0213 : BasePool := (.leaf ⟨((-3955, 8272, -4004), (6160,
    5621, 5528), (6820, -280, -7315)), 4, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0214 : BasePool := (.node gPool8p58_pool58Part0212
    gPool8p58_pool58Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0215 : BasePool := (.leaf ⟨((8845, -2320, -4060), (3760,
    8693, 3224), (2780, -4376, 8557)), 4, 5, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0216 : BasePool := (.leaf ⟨((5965, -1516, -7888), (-6380,
    5075, -5800), (4880, 8488, 2059)), 4, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0217 : BasePool := (.node gPool8p58_pool58Part0215
    gPool8p58_pool58Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0218 : BasePool := (.node gPool8p58_pool58Part0214
    gPool8p58_pool58Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0219 : BasePool := (.node gPool8p58_pool58Part0211
    gPool8p58_pool58Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0220 : BasePool := (.node gPool8p58_pool58Part0204
    gPool8p58_pool58Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0221 : BasePool := (.leaf ⟨((-3445, 568, 9376), (-4360,
    8749, -2132), (-8320, -4820,
    -2765)), 4, 6, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0222 : BasePool := (.leaf ⟨((-8645, -52, 5036), (4540,
    -4411, 7748), (2180, 8980, 3835)),
    4, 6, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0223 : BasePool := (.node gPool8p58_pool58Part0221
    gPool8p58_pool58Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0224 : BasePool := (.leaf ⟨((3245, 5044, 8008), (-3380,
    8525, -4000), (-8840, -1408,
    4469)), 4, 6, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0225 : BasePool := (.leaf ⟨((4795, 140, 8780), (8260,
    3323,
    -4564), (-2980, 9436, 1477)),
    4, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0226 : BasePool := (.node gPool8p58_pool58Part0224
    gPool8p58_pool58Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0227 : BasePool := (.node gPool8p58_pool58Part0223
    gPool8p58_pool58Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0228 : BasePool := (.leaf ⟨((-7955, -5992, 956), (6040,
    -7669, 2192), (-580, 2320,
    9715)), 4, 6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0229 : BasePool := (.leaf ⟨((7405, -1660, -6520), (5380,
    7283, 4256), (4040, -6656,
    6283)), 4, 6, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0230 : BasePool := (.node gPool8p58_pool58Part0228
    gPool8p58_pool58Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0231 : BasePool := (.leaf ⟨((-5995, -5120, 6160), (8000,
    -3443, 4924), (-400, 7876,
    6157)), 4, 6, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0232 : BasePool := (.leaf ⟨((3205, -5212, 7916), (-9260,
    59,
    3788), (-2020, -8540,
    -4805)), 4, 6, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0233 : BasePool := (.node gPool8p58_pool58Part0231
    gPool8p58_pool58Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0234 : BasePool := (.node gPool8p58_pool58Part0230
    gPool8p58_pool58Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0235 : BasePool := (.node gPool8p58_pool58Part0227
    gPool8p58_pool58Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0236 : BasePool := (.leaf ⟨((5485, 6488, -5284), (-3080,
    -4309,
    -8488), (-7780, 6280, -365)), 4, 6, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0237 : BasePool := (.leaf ⟨((1165, 944, -9892), (3280,
    9365,
    1280),
    (9380, -3392, 781)), 4, 6, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0238 : BasePool := (.node gPool8p58_pool58Part0236
    gPool8p58_pool58Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0239 : BasePool := (.leaf ⟨((-1165, -6416, 7588), (1520,
    7435, 6520),
    (-9820, 1912, 109)), 4, 6, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0240 : BasePool := (.leaf ⟨((-7015, 6670, -2530), (-230,
    3335, 9430), (7130,
    6670, -2185)), 3, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0241 : BasePool := (.node gPool8p58_pool58Part0239
    gPool8p58_pool58Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0242 : BasePool := (.node gPool8p58_pool58Part0238
    gPool8p58_pool58Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0243 : BasePool := (.leaf ⟨((-1421, 9860, -928), (9628,
    1595, 2204),
    (2320, -580, -9715)), 4, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0244 : BasePool := (.leaf ⟨((1595, 9820, -1060), (-580,
    1165, 9920), (9860,
    -1520, 755)), 3, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0245 : BasePool := (.node gPool8p58_pool58Part0243
    gPool8p58_pool58Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0246 : BasePool := (.leaf ⟨((-4235, -7480, 5120), (-7880,
    245, -6160), (4480,
    -6640, -5995)), 4, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0247 : BasePool := (.leaf ⟨((-395, -9920, 1240), (9920,
    -235, 1280), (-1240, 1280,
    9845)), 1, 0, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0248 : BasePool := (.node gPool8p58_pool58Part0246
    gPool8p58_pool58Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0249 : BasePool := (.node gPool8p58_pool58Part0245
    gPool8p58_pool58Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0250 : BasePool := (.node gPool8p58_pool58Part0242
    gPool8p58_pool58Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0251 : BasePool := (.node gPool8p58_pool58Part0235
    gPool8p58_pool58Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0252 : BasePool := (.node gPool8p58_pool58Part0220
    gPool8p58_pool58Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0253 : BasePool := (.node gPool8p58_pool58Part0189
    gPool8p58_pool58Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0254 : BasePool := (.node gPool8p58_pool58Part0126
    gPool8p58_pool58Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0255 : BasePool := (.leaf ⟨((-2605, 2540, 9320), (7340,
    -5755, 3620), (6280, 7780, -365)), 1, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0256 : BasePool := (.leaf ⟨((9845,
    1240, -1280), (-1240, -395, -9920), (-1280, 9920, -235)), 4, 0, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0257 : BasePool := (.node gPool8p58_pool58Part0255
    gPool8p58_pool58Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0258 : BasePool := (.leaf ⟨((-1525, 9880, 400), (8600,
    1525,
    -4880), (-4880, -400, -8725)), 4, 0, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0259 : BasePool := (.leaf ⟨((9513, 234, 3090), (450,
    -9975,
    -630), (3066, 738, -9495)), 0, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0260 : BasePool := (.node gPool8p58_pool58Part0258
    gPool8p58_pool58Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0261 : BasePool := (.node gPool8p58_pool58Part0257
    gPool8p58_pool58Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0262 : BasePool := (.leaf ⟨((5655, -2610, -7830), (-1674,
    -9657, 2010), (-8082, 174, -5895)), 0, 1, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0263 : BasePool := (.leaf ⟨((-5895, -7830, -2010),
    (-8082,
    5655, 1674), (-174, 2610, -9657)), 0, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0264 : BasePool := (.node gPool8p58_pool58Part0262
    gPool8p58_pool58Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0265 : BasePool := (.leaf ⟨((-2313, 8250, -5166), (2334,
    5625, 7938), (9450, 630, -3225)), 0, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0266 : BasePool := (.leaf ⟨((-3465, -6330, 6930), (4386,
    -7623, -4770), (8298, 1386, 5415)), 0, 4, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0267 : BasePool := (.node gPool8p58_pool58Part0265
    gPool8p58_pool58Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0268 : BasePool := (.node gPool8p58_pool58Part0264
    gPool8p58_pool58Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0269 : BasePool := (.node gPool8p58_pool58Part0261
    gPool8p58_pool58Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0270 : BasePool := (.leaf ⟨((5995, 6160, -5120), (-6640,
    245, -7480), (-4480, 7880, 4235)),
    1, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0271 : BasePool := (.leaf ⟨((-1555, 5720, 8060), (9880,
    685,
    1420), (260, 8180, -5755)), 1, 0, 14,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0272 : BasePool := (.node gPool8p58_pool58Part0270
    gPool8p58_pool58Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0273 : BasePool := (.leaf ⟨((4165, 8780, 2380), (-3980,
    -595, 9160), (8180, -4760, 3245)), 3, 0, 7,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0274 : BasePool := (.leaf ⟨((-4805, 8540, 2020), (4060,
    4205, -8120), (-7780, -3080, -5485)), 3, 0, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0275 : BasePool := (.node gPool8p58_pool58Part0273
    gPool8p58_pool58Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0276 : BasePool := (.node gPool8p58_pool58Part0272
    gPool8p58_pool58Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0277 : BasePool := (.leaf ⟨((9995, 400, 200), (-400,
    5995,
    8000), (200, -8000, 6005)), 3, 0,
    20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0278 : BasePool := (.leaf ⟨((4235, 4480, -7880), (5120,
    5995, 6160), (7480, -6640, 245)), 4, 0, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0279 : BasePool := (.node gPool8p58_pool58Part0277
    gPool8p58_pool58Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0280 : BasePool := (.leaf ⟨((-8045, 2660, -5320), (2660,
    -6395, -7220), (-5320, -7220, 4435)), 4, 0, 24,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0281 : BasePool := (.leaf ⟨((9495, -3090, 630), (3066,
    9513,
    450), (-738, -234, 9975)), 0, 1, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0282 : BasePool := (.node gPool8p58_pool58Part0280
    gPool8p58_pool58Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0283 : BasePool := (.node gPool8p58_pool58Part0279
    gPool8p58_pool58Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0284 : BasePool := (.node gPool8p58_pool58Part0276
    gPool8p58_pool58Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0285 : BasePool := (.node gPool8p58_pool58Part0269
    gPool8p58_pool58Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0286 : BasePool := (.leaf ⟨((8247, -1530, 5454), (2754,
    -7335, -6222), (4950, 6630,
    -5625)), 0, 3, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0287 : BasePool := (.leaf ⟨((8439, 1350, -5202), (2610,
    -9495, 1770), (-4698, -2850,
    -8361)), 0, 3, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0288 : BasePool := (.node gPool8p58_pool58Part0286
    gPool8p58_pool58Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0289 : BasePool := (.leaf ⟨((-9495, -1770, -2610),
    (-2850,
    8361, 4698), (1350,
    5202, -8439)), 0, 5, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0290 : BasePool := (.leaf ⟨((7545, 1926, -6282), (-2610,
    9657, -174), (6030, 1770,
    7785)), 0, 5, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0291 : BasePool := (.node gPool8p58_pool58Part0289
    gPool8p58_pool58Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0292 : BasePool := (.node gPool8p58_pool58Part0288
    gPool8p58_pool58Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0293 : BasePool := (.leaf ⟨((9779, -1900, -928), (-1172,
    -8525, 5104),
    (-1760, -4880, -8555)), 1, 2, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0294 : BasePool := (.leaf ⟨((8149, 4360, 3832), (-232,
    -6355, 7724), (5800,
    -6380, -5075)), 1, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0295 : BasePool := (.node gPool8p58_pool58Part0293
    gPool8p58_pool58Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0296 : BasePool := (.leaf ⟨((-3115, 9320, 1880), (2104,
    2605, -9428),
    (-9272, -2540, -2771)), 1, 2, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0297 : BasePool := (.leaf ⟨((-1165, -580, 9920), (7108,
    6931, 1240),
    (-6944, 7192, -395)), 1, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0298 : BasePool := (.node gPool8p58_pool58Part0296
    gPool8p58_pool58Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0299 : BasePool := (.node gPool8p58_pool58Part0295
    gPool8p58_pool58Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0300 : BasePool := (.node gPool8p58_pool58Part0292
    gPool8p58_pool58Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0301 : BasePool := (.leaf ⟨((-3245, 9400, -1100),
    (9160, 2827, -2864), (-2380, -1936, -9523)), 1, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0302 : BasePool := (.leaf ⟨((8075, 3968, 4376),
    (-5600, 7501, 3532), (-1880, -5300, 8275)), 1, 6, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0303 : BasePool := (.node gPool8p58_pool58Part0301
    gPool8p58_pool58Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0304 : BasePool := (.leaf ⟨((-1421, -9628,
    2320), (-7780, -365, -6280), (6128, -2696, -7435)), 3, 1, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0305 : BasePool := (.leaf ⟨((-4597, -5096,
    7280), (5096, 5203, 6860), (-7280, 6860, 205)), 3, 1, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0306 : BasePool := (.node gPool8p58_pool58Part0304
    gPool8p58_pool58Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0307 : BasePool := (.node gPool8p58_pool58Part0303
    gPool8p58_pool58Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0308 : BasePool := (.leaf ⟨((3445,
    7160, -6080), (-9272, 3629, -980), (1504, 5972, 7885)), 3, 1, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0309 : BasePool := (.leaf ⟨((5237, 6016,
    -6040), (3616, -7987, -4820), (-7720, 340, -6355)), 3, 1, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0310 : BasePool := (.node gPool8p58_pool58Part0308
    gPool8p58_pool58Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0311 : BasePool := (.leaf ⟨((4909,
    812, 8680), (-7700, 5075, 3880), (-4088, -8584, 3115)), 3, 1, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0312 : BasePool := (.leaf ⟨((685, 8180,
    -5720), (-8756, 3245, 3592), (4792, 4760, 7381)), 3, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0313 : BasePool := (.node gPool8p58_pool58Part0311
    gPool8p58_pool58Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0314 : BasePool := (.node gPool8p58_pool58Part0310
    gPool8p58_pool58Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0315 : BasePool := (.node gPool8p58_pool58Part0307
    gPool8p58_pool58Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0316 : BasePool := (.node gPool8p58_pool58Part0300
    gPool8p58_pool58Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0317 : BasePool := (.node gPool8p58_pool58Part0285
    gPool8p58_pool58Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0318 : BasePool := (.leaf ⟨((-7867, -5900, 1844), (-5380,
    8005, 2660), (-3044, 1100, -9467)), 3, 2,
    14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0319 : BasePool := (.leaf ⟨((3949, -2020, 8968), (7132,
    -5485, -4376), (5800, 8120, -725)), 3, 3, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0320 : BasePool := (.node gPool8p58_pool58Part0318
    gPool8p58_pool58Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0321 : BasePool := (.leaf ⟨((-6853, -7220, 1004), (-2020,
    3205, 9260), (-7004, 6140, -3653)), 3, 3,
    19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0322 : BasePool := (.leaf ⟨((9101, 2020, 3632), (-3868,
    7315, 5624), (-1520, -6520, 7435)), 3, 3, 21,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0323 : BasePool := (.node gPool8p58_pool58Part0321
    gPool8p58_pool58Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0324 : BasePool := (.node gPool8p58_pool58Part0320
    gPool8p58_pool58Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0325 : BasePool := (.leaf ⟨((4403, 7504, -4940), (-1904,
    -4597, -8680), (-8780, 4760,
    -595)), 4, 1, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0326 : BasePool := (.leaf ⟨((6317, 7756, -200), (-4556,
    3917, 8000), (6280, -4960, 6005)),
    4, 1, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0327 : BasePool := (.node gPool8p58_pool58Part0325
    gPool8p58_pool58Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0328 : BasePool := (.leaf ⟨((-1229, 9920, 428), (-4928,
    -235, -8704), (-8620, -1280,
    4915)), 4, 2, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0329 : BasePool := (.leaf ⟨((-109, 3100, -9512), (2012,
    9325, 3016), (9800, -1880, -725)),
    4, 2, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0330 : BasePool := (.node gPool8p58_pool58Part0328
    gPool8p58_pool58Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0331 : BasePool := (.node gPool8p58_pool58Part0327
    gPool8p58_pool58Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0332 : BasePool := (.node gPool8p58_pool58Part0324
    gPool8p58_pool58Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0333 : BasePool := (.leaf ⟨((1555, -4420, 8840), (9724,
    2285, -568),
    (-1768, 8680, 4651)), 4, 2, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0334 : BasePool := (.leaf ⟨((7795, 6020, 1760), (-5636,
    7955, -2248),
    (-2752, 760, 9589)), 4, 2, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0335 : BasePool := (.node gPool8p58_pool58Part0333
    gPool8p58_pool58Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0336 : BasePool := (.leaf ⟨((-5491, -2780, 7888), (7388,
    -6035,
    3016), (3920, 7480, 5365)), 4, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0337 : BasePool := (.leaf ⟨((3221, -80, 9472), (5072,
    -8435,
    -1796),
    (8000, 5380, -2675)), 4, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0338 : BasePool := (.node gPool8p58_pool58Part0336
    gPool8p58_pool58Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0339 : BasePool := (.node gPool8p58_pool58Part0335
    gPool8p58_pool58Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0340 : BasePool := (.leaf ⟨((-5645, -5020, 6560), (6244,
    -7795, -592), (5408, 3760, 7531)), 4, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0341 : BasePool := (.leaf ⟨((-5125, -8588, -284), (6500,
    -4091,
    6412), (-5620, 3100, 7675)), 4, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0342 : BasePool := (.node gPool8p58_pool58Part0340
    gPool8p58_pool58Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0343 : BasePool := (.leaf ⟨((1525, 7664, 6248), (4880,
    4915,
    -7220), (-8600, 4148, -2989)), 4, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0344 : BasePool := (.leaf ⟨((4525, 7064, -5452), (8120,
    -725,
    5800), (3700, -7048, -6061)), 4, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0345 : BasePool := (.node gPool8p58_pool58Part0343
    gPool8p58_pool58Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0346 : BasePool := (.node gPool8p58_pool58Part0342
    gPool8p58_pool58Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0347 : BasePool := (.node gPool8p58_pool58Part0339
    gPool8p58_pool58Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0348 : BasePool := (.node gPool8p58_pool58Part0332
    gPool8p58_pool58Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0349 : BasePool := (.leaf ⟨((6355,
    7724, -232), (6380, -5075, 5800), (4360, -3832, -8149)), 4, 6, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0350 : BasePool := (.leaf ⟨((-3245, 9464,
    -52), (5720, 2005, 7960), (7540, 2552, -6061)), 4, 6, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0351 : BasePool := (.node gPool8p58_pool58Part0349
    gPool8p58_pool58Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0352 : BasePool := (.leaf ⟨((-5755, -3620,
    7340), (-7780, -365, -6280), (2540, -9320, -2605)), 3, 0, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0353 : BasePool := (.leaf ⟨((3255, -1890,
    -9270), (8550, -3609, 3738), (-4050, -9138, 441)), 0, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0354 : BasePool := (.node gPool8p58_pool58Part0352
    gPool8p58_pool58Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0355 : BasePool := (.node gPool8p58_pool58Part0351
    gPool8p58_pool58Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0356 : BasePool := (.leaf ⟨((-3835, 620, -9220), (3644,
    9275, -892), (8492, -3700, -3781)), 1, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0357 : BasePool := (.leaf ⟨((5755, -260, -8180), (-3700,
    8837, -2884), (7300, 4684, 4987)), 1, 5, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0358 : BasePool := (.node gPool8p58_pool58Part0356
    gPool8p58_pool58Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0359 : BasePool := (.leaf ⟨((-6355, -7720, -340), (7480,
    -6035, -2780), (1940, -2020, 9605)), 1, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0360 : BasePool := (.leaf ⟨((-855, -8910, 4470), (-2790,
    4521, 8478), (-9570, -522, -2871)), 0, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0361 : BasePool := (.node gPool8p58_pool58Part0359
    gPool8p58_pool58Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0362 : BasePool := (.node gPool8p58_pool58Part0358
    gPool8p58_pool58Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0363 : BasePool := (.node gPool8p58_pool58Part0355
    gPool8p58_pool58Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0364 : BasePool := (.leaf ⟨((5895, -6306, 5058), (-4710,
    -7767, -4194), (6570, 90, -7545)),
    0, 6, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0365 : BasePool := (.leaf ⟨((-4205, 1624, 8932), (8680,
    -2165, 4480), (2660, 9632, -499)), 1, 5,
    8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0366 : BasePool := (.node gPool8p58_pool58Part0364
    gPool8p58_pool58Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0367 : BasePool := (.leaf ⟨((2797, 2696, -9220), (-3304,
    -8747, -3560), (-9020, 4040, -1555)), 4,
    1, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0368 : BasePool := (.leaf ⟨((-6061, 7540, -2552), (-52,
    -3245, -9464), (-7960, -5720, 2005)), 4, 3,
    1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0369 : BasePool := (.node gPool8p58_pool58Part0367
    gPool8p58_pool58Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0370 : BasePool := (.node gPool8p58_pool58Part0366
    gPool8p58_pool58Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0371 : BasePool := (.leaf ⟨((-6345, 4770, 6090), (7578,
    5415, 3654), (-1554, 6930,
    -7047)), 0, 2, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0372 : BasePool := (.leaf ⟨((5435, -3620, 7580), (6356,
    7675, -892), (-5492, 5300, 6469)),
    3, 2, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0373 : BasePool := (.node gPool8p58_pool58Part0371
    gPool8p58_pool58Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0374 : BasePool := (.leaf ⟨((-2555, -2020, 9460), (1396,
    9605, 2428), (-9572, 1940,
    -2171)), 3, 2, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0375 : BasePool := (.leaf ⟨((-4019, -9040, 1492), (2992,
    245, 9544), (-8660, 4280,
    2605)), 3, 3, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0376 : BasePool := (.node gPool8p58_pool58Part0374
    gPool8p58_pool58Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0377 : BasePool := (.node gPool8p58_pool58Part0373
    gPool8p58_pool58Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0378 : BasePool := (.node gPool8p58_pool58Part0370
    gPool8p58_pool58Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0379 : BasePool := (.node gPool8p58_pool58Part0363
    gPool8p58_pool58Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0380 : BasePool := (.node gPool8p58_pool58Part0348
    gPool8p58_pool58Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0381 : BasePool := (.node gPool8p58_pool58Part0317
    gPool8p58_pool58Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0382 : BasePool := (.leaf ⟨((-1715, -9580,
    -2320), (-1684, 2605, -9512), (9712, -1240, -2059)), 4, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0383 : BasePool := (.leaf ⟨((-4787, 3440,
    8084), (3440, 9205, -1880), (-8084, 1880, -5587)), 4, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0384 : BasePool := (.node gPool8p58_pool58Part0382
    gPool8p58_pool58Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0385 : BasePool := (.leaf ⟨((-133,
    8260, 5644), (-9100, 2245, -3500), (-4156, -5180, 7483)), 4, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0386 : BasePool := (.leaf ⟨((-4045,
    9040, 1420), (8240, 2923, 4864), (3980, 3136, -8627)), 4, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0387 : BasePool := (.node gPool8p58_pool58Part0385
    gPool8p58_pool58Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0388 : BasePool := (.node gPool8p58_pool58Part0384
    gPool8p58_pool58Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0389 : BasePool := (.leaf ⟨((-5075, 8120, 2900), (8584,
    5075, 812), (-812, 2900, -9541)), 4, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0390 : BasePool := (.leaf ⟨((-5481,
    450, 8358), (-7830, 3255, -5310), (-2958, -9450, -1431)), 0, 3, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0391 : BasePool := (.node gPool8p58_pool58Part0389
    gPool8p58_pool58Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0392 : BasePool := (.leaf ⟨((-2245, 8260, 5180), (2660,
    -4595, 8480), (9380, 3280, -1165)), 3, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0393 : BasePool := (.leaf ⟨((-5895, 7830, 2010), (8082,
    5655, 1674), (174, 2610, -9657)), 0, 3, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0394 : BasePool := (.node gPool8p58_pool58Part0392
    gPool8p58_pool58Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0395 : BasePool := (.node gPool8p58_pool58Part0391
    gPool8p58_pool58Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0396 : BasePool := (.node gPool8p58_pool58Part0388
    gPool8p58_pool58Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0397 : BasePool := (.leaf ⟨((-825, -3762, 9234), (-5130,
    -7785, -3630), (8550, -5034, -1287)), 0, 5, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0398 : BasePool := (.leaf ⟨((-9541, 2660, 1412), (-812,
    2245, -9716), (-2900, -9380, -1925)), 1, 2, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0399 : BasePool := (.node gPool8p58_pool58Part0397
    gPool8p58_pool58Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0400 : BasePool := (.leaf ⟨((-5435, 580, 8380), (-8236,
    1595, -5452), (-1652, -9860, -389)), 1, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0401 : BasePool := (.leaf ⟨((6227, 3380, 7064), (2740,
    -9395, 2080), (7336, 640, -6773)), 1, 3, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0402 : BasePool := (.node gPool8p58_pool58Part0400
    gPool8p58_pool58Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0403 : BasePool := (.node gPool8p58_pool58Part0399
    gPool8p58_pool58Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0404 : BasePool := (.leaf ⟨((7379, 1940, -6472), (5972,
    -6355, 4904), (-3160, -7480, -5845)), 1, 3, 22,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0405 : BasePool := (.leaf ⟨((9355, 2464, -2552), (3520,
    -5555, 7540), (440, -7948, -6061)), 1, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0406 : BasePool := (.node gPool8p58_pool58Part0404
    gPool8p58_pool58Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0407 : BasePool := (.leaf ⟨((1709, 4840, 8588), (-6712,
    6955, -2584), (-7220, -5320, 4435)), 3, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0408 : BasePool := (.leaf ⟨((8939, 4000, 2048), (4448,
    -8525, -2764), (640, 3380, -9395)), 3, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0409 : BasePool := (.node gPool8p58_pool58Part0407
    gPool8p58_pool58Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0410 : BasePool := (.node gPool8p58_pool58Part0406
    gPool8p58_pool58Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0411 : BasePool := (.node gPool8p58_pool58Part0403
    gPool8p58_pool58Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0412 : BasePool := (.node gPool8p58_pool58Part0396
    gPool8p58_pool58Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0413 : BasePool := (.leaf ⟨((1427, 5020, -8536), (6940,
    5645, 4480), (7064, -6560,
    -2677)), 3, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0414 : BasePool := (.leaf ⟨((-3451, -2900, 8932), (-8932,
    -1925, -4076), (2900, -9380,
    -1925)), 4, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0415 : BasePool := (.node gPool8p58_pool58Part0413
    gPool8p58_pool58Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0416 : BasePool := (.leaf ⟨((6125, 4168, 6724), (5800,
    -8149, -232), (5380, 4040,
    -7405)), 4, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0417 : BasePool := (.leaf ⟨((9395, 3424, -332), (-2080,
    4885, -8480), (-2740, 8032,
    5299)), 4, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0418 : BasePool := (.node gPool8p58_pool58Part0416
    gPool8p58_pool58Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0419 : BasePool := (.node gPool8p58_pool58Part0415
    gPool8p58_pool58Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0420 : BasePool := (.leaf ⟨((7085, 5620, -4280), (1420,
    4805, 8660), (6920,
    -6740, 2605)), 4, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0421 : BasePool := (.leaf ⟨((-1305, -9810, 1470), (-9570,
    855, -2790), (2610, -1770,
    -9495)), 0, 0, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0422 : BasePool := (.node gPool8p58_pool58Part0420
    gPool8p58_pool58Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0423 : BasePool := (.leaf ⟨((2555, 2020, -9460), (-6820,
    7315, -280), (6860, 6520,
    3245)), 3, 0, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0424 : BasePool := (.leaf ⟨((3255, 8550, -4050), (-8370,
    4599, 2982), (4410, 2418, 8649)),
    0, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0425 : BasePool := (.node gPool8p58_pool58Part0423
    gPool8p58_pool58Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0426 : BasePool := (.node gPool8p58_pool58Part0422
    gPool8p58_pool58Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0427 : BasePool := (.node gPool8p58_pool58Part0419
    gPool8p58_pool58Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0428 : BasePool := (.leaf ⟨((5261, -8260, 2048), (-7748,
    -5645, -2864),
    (3520, -80, -9365)), 1, 2, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0429 : BasePool := (.leaf ⟨((-3661, -8180, -4448), (7052,
    685, -7064), (6080,
    -5720, 5515)), 4, 2, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0430 : BasePool := (.node gPool8p58_pool58Part0428
    gPool8p58_pool58Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0431 : BasePool := (.leaf ⟨((5751, -2430, 7818), (-6390,
    -7305, 2430),
    (5118, -6390, -5751)), 0, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0432 : BasePool := (.leaf ⟨((585, 9786, -1998), (9870,
    -873,
    -1386), (-1530,
    -1890, -9705)), 0, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0433 : BasePool := (.node gPool8p58_pool58Part0431
    gPool8p58_pool58Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0434 : BasePool := (.node gPool8p58_pool58Part0430
    gPool8p58_pool58Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0435 : BasePool := (.leaf ⟨((-5075, -200, 8620), (-7192,
    -5419,
    -4360), (4756, -8408, 2605)), 1, 4, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0436 : BasePool := (.leaf ⟨((-461, 4640, -8852), (2848,
    8555, 4336),
    (9580, -2320, -1715)), 3, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0437 : BasePool := (.node gPool8p58_pool58Part0435
    gPool8p58_pool58Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0438 : BasePool := (.leaf ⟨((-5965, 3520, -7220), (-4880,
    5555,
    6740), (6380, 7540, -1595)), 4, 0, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0439 : BasePool := (.leaf ⟨((-4311, -2010, -8802), (7710,
    -5895,
    -2430), (-4698, -7830, 4089)), 0, 3, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0440 : BasePool := (.node gPool8p58_pool58Part0438
    gPool8p58_pool58Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0441 : BasePool := (.node gPool8p58_pool58Part0437
    gPool8p58_pool58Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0442 : BasePool := (.node gPool8p58_pool58Part0434
    gPool8p58_pool58Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0443 : BasePool := (.node gPool8p58_pool58Part0427
    gPool8p58_pool58Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0444 : BasePool := (.node gPool8p58_pool58Part0412
    gPool8p58_pool58Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0445 : BasePool := (.leaf ⟨((-3835, 7748, 5036), (8980,
    4411, 52), (-2180, 4540, -8645)), 1, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0446 : BasePool := (.leaf ⟨((-7015,
    2530, -6670), (-7130, -2185, 6670), (230, 9430, 3335)), 3, 0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0447 : BasePool := (.node gPool8p58_pool58Part0445
    gPool8p58_pool58Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0448 : BasePool := (.leaf ⟨((-4393,
    -7130, 5474), (-6026, -2185, -7682), (6670, -6670, -3335)), 3, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0449 : BasePool := (.leaf ⟨((-8045,
    -2660, 5320), (-2660, -6395, -7220), (5320, -7220, 4435)), 1, 0, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0450 : BasePool := (.node gPool8p58_pool58Part0448
    gPool8p58_pool58Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0451 : BasePool := (.node gPool8p58_pool58Part0447
    gPool8p58_pool58Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0452 : BasePool := (.leaf ⟨((-8075, 5600, -1880), (1120,
    -1675, -9800), (-5800, -8120, 725)), 3, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0453 : BasePool := (.leaf ⟨((-3465, -9270, -1470),
    (-1746,
    -903, 9810), (-9222, 3654, -1305)), 0, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0454 : BasePool := (.node gPool8p58_pool58Part0452
    gPool8p58_pool58Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0455 : BasePool := (.leaf ⟨((-873, -1890, 9786), (-1386,
    -9705, -1998), (9870, -1530, 585)), 0, 2, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0456 : BasePool := (.leaf ⟨((-5481, -6090, 5742), (-3630,
    -4455, -8190), (7542, -6570, 231)), 0, 2, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0457 : BasePool := (.node gPool8p58_pool58Part0455
    gPool8p58_pool58Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0458 : BasePool := (.node gPool8p58_pool58Part0454
    gPool8p58_pool58Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0459 : BasePool := (.node gPool8p58_pool58Part0451
    gPool8p58_pool58Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0460 : BasePool := (.leaf ⟨((-3465, -6930, 6330), (-8298,
    5415, 1386), (-4386,
    -4770, -7623)), 0, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0461 : BasePool := (.leaf ⟨((-7929, -1470, -5922), (6090,
    -1305, -7830), (378,
    -9810, 1929)), 0, 2, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0462 : BasePool := (.node gPool8p58_pool58Part0460
    gPool8p58_pool58Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0463 : BasePool := (.leaf ⟨((5075, -7880, 3500), (-5800,
    -6125, -5380),
    (6380, 700, -7675)), 3, 0, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0464 : BasePool := (.leaf ⟨((-6345, 7470, -2010), (-4122,
    -1065, 9054),
    (6546, 6570, 3753)), 0, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0465 : BasePool := (.node gPool8p58_pool58Part0463
    gPool8p58_pool58Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0466 : BasePool := (.node gPool8p58_pool58Part0462
    gPool8p58_pool58Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0467 : BasePool := (.leaf ⟨((-6345, -7470, -2010), (4122,
    -1065, -9054), (6546, -6570, 3753)), 0, 2, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0468 : BasePool := (.leaf ⟨((-5481, 6090, -5742), (3630,
    -4455, -8190), (-7542, -6570, 231)), 0, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0469 : BasePool := (.node gPool8p58_pool58Part0467
    gPool8p58_pool58Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0470 : BasePool := (.leaf ⟨((2985, -3870, -8730),
    (-1098, -9225, 3714), (-9486, -150, -3177)), 0, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0471 : BasePool := (.leaf ⟨((-4281, 8658, -2610),
    (-2358, 1719, 9570), (8730, 4710, 1305)), 0, 4, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0472 : BasePool := (.node gPool8p58_pool58Part0470
    gPool8p58_pool58Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0473 : BasePool := (.node gPool8p58_pool58Part0469
    gPool8p58_pool58Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0474 : BasePool := (.node gPool8p58_pool58Part0466
    gPool8p58_pool58Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0475 : BasePool := (.node gPool8p58_pool58Part0459
    gPool8p58_pool58Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0476 : BasePool := (.leaf ⟨((-3465, 9270, 1470), (1746,
    -903, 9810), (9222, 3654, -1305)), 0, 4, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0477 : BasePool := (.leaf ⟨((-7545, 4014, -5202), (6390,
    6327, -4386), (1530, -6630, -7335)), 0, 6, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0478 : BasePool := (.node gPool8p58_pool58Part0476
    gPool8p58_pool58Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0479 : BasePool := (.leaf ⟨((-1305, -6090, -7830), (9870,
    -9, -1638), (990, -7938, 6009)), 0, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0480 : BasePool := (.leaf ⟨((-2285, 5380, -8120), (9596,
    2675, -928), (1672, -8000, -5771)), 1, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0481 : BasePool := (.node gPool8p58_pool58Part0479
    gPool8p58_pool58Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0482 : BasePool := (.node gPool8p58_pool58Part0478
    gPool8p58_pool58Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0483 : BasePool := (.leaf ⟨((4019, 8660, -2992), (1492,
    2605, 9544), (9040, -4280, -245)), 1, 3, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0484 : BasePool := (.leaf ⟨((-1675, 5600, 8120), (8512,
    -3341, 4060), (4984, 7588, -4205)), 1, 4, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0485 : BasePool := (.node gPool8p58_pool58Part0483
    gPool8p58_pool58Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0486 : BasePool := (.leaf ⟨((-5653, -496, 8240), (-7504,
    -3853, -5380), (3440, -9220, 1805)), 1, 4, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0487 : BasePool := (.leaf ⟨((-4019, 7792, -4820), (3440,
    -3595, -8680), (-8492, -5144, -1235)), 1, 4, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0488 : BasePool := (.node gPool8p58_pool58Part0486
    gPool8p58_pool58Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0489 : BasePool := (.node gPool8p58_pool58Part0485
    gPool8p58_pool58Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0490 : BasePool := (.node gPool8p58_pool58Part0482
    gPool8p58_pool58Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0491 : BasePool := (.leaf ⟨((5755, 6700, -4700), (-8060,
    3643, -4676), (-1420, 6476, 7493)),
    1, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0492 : BasePool := (.leaf ⟨((5555, -2464, -7948), (-3520,
    -9355, 440), (-7540, 2552, -6061)), 1,
    6, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0493 : BasePool := (.node gPool8p58_pool58Part0491
    gPool8p58_pool58Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0494 : BasePool := (.leaf ⟨((2411, 8848, -4000), (-2960,
    4595, 8380), (9248, -836, 3725)), 3,
    1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0495 : BasePool := (.leaf ⟨((4147, -5104, 7540), (304,
    -8203, -5720), (9100, 2600, -3245)), 3, 1, 17,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0496 : BasePool := (.node gPool8p58_pool58Part0494
    gPool8p58_pool58Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0497 : BasePool := (.node gPool8p58_pool58Part0493
    gPool8p58_pool58Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0498 : BasePool := (.leaf ⟨((-1525, 9880, -400), (-1256,
    -595, -9908), (-9808, -1460,
    1331)), 3, 2, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0499 : BasePool := (.leaf ⟨((6125, 5380, -5800), (-6724,
    7405, -232), (4168, 4040, 8149)),
    3, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0500 : BasePool := (.node gPool8p58_pool58Part0498
    gPool8p58_pool58Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0501 : BasePool := (.leaf ⟨((7315, -6520, 2020), (5624,
    7435, 3632), (-3868, -1520, 9101)),
    3, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0502 : BasePool := (.leaf ⟨((-6131, 1340, 7792), (-4292,
    -8845, -1856), (6640, -4480, 5995)), 3,
    2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0503 : BasePool := (.node gPool8p58_pool58Part0501
    gPool8p58_pool58Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0504 : BasePool := (.node gPool8p58_pool58Part0500
    gPool8p58_pool58Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0505 : BasePool := (.node gPool8p58_pool58Part0497
    gPool8p58_pool58Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0506 : BasePool := (.node gPool8p58_pool58Part0490
    gPool8p58_pool58Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0507 : BasePool := (.node gPool8p58_pool58Part0475
    gPool8p58_pool58Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0508 : BasePool := (.node gPool8p58_pool58Part0444
    gPool8p58_pool58Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0509 : BasePool := (.node gPool8p58_pool58Part0381
    gPool8p58_pool58Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p58_pool58Part0510 : BasePool := (.node gPool8p58_pool58Part0254
    gPool8p58_pool58Part0509)

/-- Generated certificate root. -/
noncomputable def pool58 : BasePool := gPool8p58_pool58Part0510

theorem pool58_ok : poolValid 23 29 dirs23 dirs29 pool58 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
