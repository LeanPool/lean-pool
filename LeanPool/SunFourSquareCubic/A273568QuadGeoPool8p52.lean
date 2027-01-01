/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p52 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool52` for the quad geo pool8p52 case. -/
noncomputable abbrev gPool8p52_pool52Part0000 : BasePool := (.leaf ⟨((6203, -4540, 6404), (-4820,
    -8645, -1460), (6196, -2180, -7547)), 1, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0001 : BasePool := (.leaf ⟨((5435, 3620, 7580), (-6356,
    7675,
    892), (-5492, -5300, 6469)), 1, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0002 : BasePool := (.node gPool8p52_pool52Part0000
    gPool8p52_pool52Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0003 : BasePool := (.leaf ⟨((-1453, -9100, 3896), (-3380,
    -3245, -8840), (9304, -2600, -2603)), 1, 2, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0004 : BasePool := (.leaf ⟨((3277, 2320, -9164), (-9040,
    3605, -2320), (2764, 9040, 3277)), 1, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0005 : BasePool := (.node gPool8p52_pool52Part0003
    gPool8p52_pool52Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0006 : BasePool := (.node gPool8p52_pool52Part0002
    gPool8p52_pool52Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0007 : BasePool := (.leaf ⟨((3221, 8240, -4672),
    (4528, 2995, 8404), (8320, -4820, -2765)), 1, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0008 : BasePool := (.leaf ⟨((-1165, 5180, 8480), (3004,
    -7955, 5272), (9472, 3160, -629)), 1, 2, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0009 : BasePool := (.node gPool8p52_pool52Part0007
    gPool8p52_pool52Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0010 : BasePool := (.leaf ⟨((-3947, -2960, 8704), (2320,
    8845, 4060), (-8896, 3620, -2803)), 1, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0011 : BasePool := (.leaf ⟨((5075, 6380, -5800), (-8404,
    5165,
    -1672), (1928, 5720, 7979)), 1, 2, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0012 : BasePool := (.node gPool8p52_pool52Part0010
    gPool8p52_pool52Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0013 : BasePool := (.node gPool8p52_pool52Part0009
    gPool8p52_pool52Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0014 : BasePool := (.node gPool8p52_pool52Part0006
    gPool8p52_pool52Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0015 : BasePool := (.leaf ⟨((-3853, -5380,
    -7504), (9220, -1805, -3440), (496, -8240, 5653)), 1, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0016 : BasePool := (.leaf ⟨((133, -980, -9956),
    (2660, -9595, 980), (-9644, -2660, 133)), 1, 2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0017 : BasePool := (.node gPool8p52_pool52Part0015
    gPool8p52_pool52Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0018 : BasePool := (.leaf ⟨((-6349, 80, -7732),
    (-2768, -9365, 2176), (-7220, 3520, 5965)), 1, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0019 : BasePool := (.leaf ⟨((3443, -580, -9376),
    (4540, 8845, 1120), (8224, -4640, 3307)), 1, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0020 : BasePool := (.node gPool8p52_pool52Part0018
    gPool8p52_pool52Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0021 : BasePool := (.node gPool8p52_pool52Part0017
    gPool8p52_pool52Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0022 : BasePool := (.leaf ⟨((3475, -9380,
    -200), (9316, 3475, -1112), (1112, 200, 9941)), 1, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0023 : BasePool := (.leaf ⟨((2125, 5620, -8000),
    (-9716, 2125, -1088), (1088, 8000, 5909)), 1, 2, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0024 : BasePool := (.node gPool8p52_pool52Part0022
    gPool8p52_pool52Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0025 : BasePool := (.leaf ⟨((2989, 40, -9548),
    (-3752, 9205, -1136), (8780, 3920, 2765)), 1, 2, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0026 : BasePool := (.leaf ⟨((-8429, -440, -5372),
    (-328, 9995, -304), (5380, -80, -8435)), 1, 2, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0027 : BasePool := (.node gPool8p52_pool52Part0025
    gPool8p52_pool52Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0028 : BasePool := (.node gPool8p52_pool52Part0024
    gPool8p52_pool52Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0029 : BasePool := (.node gPool8p52_pool52Part0021
    gPool8p52_pool52Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0030 : BasePool := (.node gPool8p52_pool52Part0014
    gPool8p52_pool52Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0031 : BasePool := (.leaf ⟨((-8845, -2320, -4060),
    (-1616,
    -6635, 7312), (-4388, 7120, 5491)), 1, 2, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0032 : BasePool := (.leaf ⟨((3443, 5120, -7876), (-8000,
    5995, 400), (4924, 6160, 6157)), 1, 2, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0033 : BasePool := (.node gPool8p52_pool52Part0031
    gPool8p52_pool52Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0034 : BasePool := (.leaf ⟨((-9395, 2320, -2540), (944,
    -5365, -8392), (-3308, -8120, 4819)), 1, 3, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0035 : BasePool := (.leaf ⟨((9461, 2960, 1352), (3248,
    -8845, -3364), (200, 3620, -9325)), 1, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0036 : BasePool := (.node gPool8p52_pool52Part0034
    gPool8p52_pool52Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0037 : BasePool := (.node gPool8p52_pool52Part0033
    gPool8p52_pool52Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0038 : BasePool := (.leaf ⟨((-6451, 1100, 7568), (4532,
    8525, 2624), (-6160, 5120, -5995)), 1, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0039 : BasePool := (.leaf ⟨((365, 7580, -6520), (7396,
    -4595, -4928), (-6728, -4640, -5771)), 1, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0040 : BasePool := (.node gPool8p52_pool52Part0038
    gPool8p52_pool52Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0041 : BasePool := (.leaf ⟨((6227, -2740, -7336), (-3380,
    -9395, 640), (-7064, 2080, -6773)), 1, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0042 : BasePool := (.leaf ⟨((-7685, -4820, -4220),
    (-3364,
    8645, -3748), (5452, -1460, -8261)), 1, 3, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0043 : BasePool := (.node gPool8p52_pool52Part0041
    gPool8p52_pool52Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0044 : BasePool := (.node gPool8p52_pool52Part0040
    gPool8p52_pool52Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0045 : BasePool := (.node gPool8p52_pool52Part0037
    gPool8p52_pool52Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0046 : BasePool := (.leaf ⟨((-59, -8540, 5212), (3788,
    4805,
    7916), (-9260, 2020, 3205)), 1,
    3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0047 : BasePool := (.leaf ⟨((301, 5320, -8468), (-9368,
    3115, 1624), (3500, 7880, 5075)), 1, 3, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0048 : BasePool := (.node gPool8p52_pool52Part0046
    gPool8p52_pool52Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0049 : BasePool := (.leaf ⟨((3949, 2020, 8968), (-7132,
    -5485, 4376), (5800, -8120, -725)), 1, 3, 21,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0050 : BasePool := (.leaf ⟨((-8173, 5720, 764), (-5320,
    -6955, -4840), (-2236, -4360, 8723)), 1, 3, 22,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0051 : BasePool := (.node gPool8p52_pool52Part0049
    gPool8p52_pool52Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0052 : BasePool := (.node gPool8p52_pool52Part0048
    gPool8p52_pool52Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0053 : BasePool := (.leaf ⟨((7379, -6472, 1940), (-3160,
    -5845, -7480), (5972, 4904,
    -6355)), 1, 4, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0054 : BasePool := (.leaf ⟨((1427, 7064, -6940), (8536,
    2677, 4480), (5020, -6560,
    -5645)), 1, 4, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0055 : BasePool := (.node gPool8p52_pool52Part0053
    gPool8p52_pool52Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0056 : BasePool := (.leaf ⟨((3781, -2108, -9020), (2540,
    9605, -1180), (8908,
    -1844, 4165)), 1, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0057 : BasePool := (.leaf ⟨((-4883, -956, 8680), (-8644,
    -883, -4960), (1240, -9920,
    -395)), 1, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0058 : BasePool := (.node gPool8p52_pool52Part0056
    gPool8p52_pool52Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0059 : BasePool := (.node gPool8p52_pool52Part0055
    gPool8p52_pool52Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0060 : BasePool := (.node gPool8p52_pool52Part0052
    gPool8p52_pool52Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0061 : BasePool := (.node gPool8p52_pool52Part0045
    gPool8p52_pool52Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0062 : BasePool := (.node gPool8p52_pool52Part0030
    gPool8p52_pool52Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0063 : BasePool := (.leaf ⟨((-763, -1516, 9860),
    (6884, -7237, -580), (7220, 6740, 1595)), 1, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0064 : BasePool := (.leaf ⟨((-1363, 5684, 8120), (-9716,
    -2387, 40), (1960, -7880, 5845)), 1, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0065 : BasePool := (.node gPool8p52_pool52Part0063
    gPool8p52_pool52Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0066 : BasePool := (.leaf ⟨((8819, -892, 4640), (-2180,
    -9485, 2320), (4192, -3056, -8555)), 1, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0067 : BasePool := (.leaf ⟨((-8525, -1100, -5120),
    (-4532,
    6451, 6160), (2624, 7568, -5995)), 1, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0068 : BasePool := (.node gPool8p52_pool52Part0066
    gPool8p52_pool52Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0069 : BasePool := (.node gPool8p52_pool52Part0065
    gPool8p52_pool52Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0070 : BasePool := (.leaf ⟨((8525, -1900,
    4880), (-1172, -9779, -1760), (5104, 928, -8555)), 1, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0071 : BasePool := (.leaf ⟨((-5485, 3080,
    -7780), (-6488, 4309, 6280), (5284, 8488, -365)), 1, 4, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0072 : BasePool := (.node gPool8p52_pool52Part0070
    gPool8p52_pool52Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0073 : BasePool := (.leaf ⟨((-725,
    -1400, 9880), (-9512, 3091, -260), (-3016, -9412, -1555)), 1, 4, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0074 : BasePool := (.leaf ⟨((-5435,
    8236, -1652), (580, -1595, -9860), (-8380, -5452, 389)), 1, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0075 : BasePool := (.node gPool8p52_pool52Part0073
    gPool8p52_pool52Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0076 : BasePool := (.node gPool8p52_pool52Part0072
    gPool8p52_pool52Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0077 : BasePool := (.node gPool8p52_pool52Part0069
    gPool8p52_pool52Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0078 : BasePool := (.leaf ⟨((-3245, -6860, 6520), (-5900,
    -3923, -7064), (7400, -6136, -2773)), 1, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0079 : BasePool := (.leaf ⟨((5755, -4700, 6700), (-7340,
    -6587, 1684), (3620, -5884, -7237)), 1, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0080 : BasePool := (.node gPool8p52_pool52Part0078
    gPool8p52_pool52Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0081 : BasePool := (.leaf ⟨((7675, 3268, 5524), (-3500,
    9349, -668), (-5380, -1420, 8315)), 1, 5, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0082 : BasePool := (.leaf ⟨((-9395, 2320, -2540), (3440,
    6293, -6976), (-20, -7424, -6707)), 1, 5, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0083 : BasePool := (.node gPool8p52_pool52Part0081
    gPool8p52_pool52Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0084 : BasePool := (.node gPool8p52_pool52Part0080
    gPool8p52_pool52Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0085 : BasePool := (.leaf ⟨((2125, 304, 9772), (7120,
    6805,
    -1760), (-6700, 7328, 1229)), 1, 5, 4,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0086 : BasePool := (.leaf ⟨((-755, -4700, 8800), (9820,
    -1907, -176), (1760, 8624, 4757)), 1, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0087 : BasePool := (.node gPool8p52_pool52Part0085
    gPool8p52_pool52Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0088 : BasePool := (.leaf ⟨((-955, 5468, 8324), (-6860,
    5701, -4532), (-7220, -6140, 3205)), 1, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0089 : BasePool := (.leaf ⟨((-5485, 4376, -7132), (-8120,
    -725, 5800), (2020, 8968, 3949)), 1, 5, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0090 : BasePool := (.node gPool8p52_pool52Part0088
    gPool8p52_pool52Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0091 : BasePool := (.node gPool8p52_pool52Part0087
    gPool8p52_pool52Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0092 : BasePool := (.node gPool8p52_pool52Part0084
    gPool8p52_pool52Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0093 : BasePool := (.node gPool8p52_pool52Part0077
    gPool8p52_pool52Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0094 : BasePool := (.leaf ⟨((8525, -2764, 4448), (-3380,
    -9395, 640), (4000, -2048,
    -8939)), 1, 5, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0095 : BasePool := (.leaf ⟨((2995, -1280, 9460), (-8800,
    -4213, 2216), (3700, -8984,
    -2387)), 1, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0096 : BasePool := (.node gPool8p52_pool52Part0094
    gPool8p52_pool52Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0097 : BasePool := (.leaf ⟨((4595, -8380, 2960), (8260,
    2797, -4904), (3280, 4696,
    8203)), 1, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0098 : BasePool := (.leaf ⟨((5075, 812, -8584), (-3500,
    -8909, -2912), (-7880, 4480,
    -4235)), 1, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0099 : BasePool := (.node gPool8p52_pool52Part0097
    gPool8p52_pool52Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0100 : BasePool := (.node gPool8p52_pool52Part0096
    gPool8p52_pool52Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0101 : BasePool := (.leaf ⟨((-1555, 836, 9848), (9020,
    -3955, 1760),
    (4040, 9152, -139)), 1, 5, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0102 : BasePool := (.leaf ⟨((6955, 1960, -6920), (7160,
    -2797, 6404), (-680,
    -9404, -3347)), 1, 5, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0103 : BasePool := (.node gPool8p52_pool52Part0101
    gPool8p52_pool52Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0104 : BasePool := (.leaf ⟨((955, 1660, 9820), (-9940,
    773,
    836), (-620,
    -9836, 1723)), 1, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0105 : BasePool := (.leaf ⟨((2165, -1624, 9632), (-8680,
    4205, 2660), (-4480, -8932,
    -499)), 1, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0106 : BasePool := (.node gPool8p52_pool52Part0104
    gPool8p52_pool52Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0107 : BasePool := (.node gPool8p52_pool52Part0103
    gPool8p52_pool52Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0108 : BasePool := (.node gPool8p52_pool52Part0100
    gPool8p52_pool52Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0109 : BasePool := (.leaf ⟨((-1595, -7220, -6740),
    (-9860,
    763,
    1516), (-580, 6884, -7237)), 1, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0110 : BasePool := (.leaf ⟨((4795, -2324, -8468), (2980,
    -8645, 4060),
    (-8260, -4468, -3451)), 1, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0111 : BasePool := (.node gPool8p52_pool52Part0109
    gPool8p52_pool52Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0112 : BasePool := (.leaf ⟨((4595, 2960, -8380), (3280,
    8203, 4696),
    (8260, -4904, 2797)), 1, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0113 : BasePool := (.leaf ⟨((6355, 4360, -6380), (-7480,
    1397, -6496),
    (-1940, 8896, 4147)), 1, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0114 : BasePool := (.node gPool8p52_pool52Part0112
    gPool8p52_pool52Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0115 : BasePool := (.node gPool8p52_pool52Part0111
    gPool8p52_pool52Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0116 : BasePool := (.leaf ⟨((4165, -1724, 8932), (-2380,
    9275,
    2900), (-8780, -3332, 3451)), 1, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0117 : BasePool := (.leaf ⟨((-3955, 1760, 9020), (-1760,
    9493,
    -2624), (-9020, -2624, -3443)), 1, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0118 : BasePool := (.node gPool8p52_pool52Part0116
    gPool8p52_pool52Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0119 : BasePool := (.leaf ⟨((-365, 7396, -6728), (-7580,
    -4595, -4640), (-6520, 4928, 5771)), 1, 6, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0120 : BasePool := (.leaf ⟨((4045, 4288, -8084), (-1760,
    -8309, -5288), (-8980, 3560, -2605)), 1, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0121 : BasePool := (.node gPool8p52_pool52Part0119
    gPool8p52_pool52Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0122 : BasePool := (.node gPool8p52_pool52Part0118
    gPool8p52_pool52Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0123 : BasePool := (.node gPool8p52_pool52Part0115
    gPool8p52_pool52Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0124 : BasePool := (.node gPool8p52_pool52Part0108
    gPool8p52_pool52Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0125 : BasePool := (.node gPool8p52_pool52Part0093
    gPool8p52_pool52Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0126 : BasePool := (.node gPool8p52_pool52Part0062
    gPool8p52_pool52Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0127 : BasePool := (.leaf ⟨((1555, 7528, -6404), (-3560,
    -5621, -7472), (-9220, 3440, 1805)), 1, 6, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0128 : BasePool := (.leaf ⟨((5365, -944, 8392), (-2320,
    9395, 2540), (-8120, -3308, 4819)), 1, 6, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0129 : BasePool := (.node gPool8p52_pool52Part0127
    gPool8p52_pool52Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0130 : BasePool := (.leaf ⟨((-1805, 5884, 7888), (-5380,
    6125, -5800), (-8240, -5288, 2059)), 1, 6, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0131 : BasePool := (.leaf ⟨((-9485, 3136, -548), (-1120,
    -1675, 9800), (2980, 9352, 1939)), 1, 6, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0132 : BasePool := (.node gPool8p52_pool52Part0130
    gPool8p52_pool52Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0133 : BasePool := (.node gPool8p52_pool52Part0129
    gPool8p52_pool52Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0134 : BasePool := (.leaf ⟨((6125, 1412, 7784), (700,
    9709,
    -2312), (-7880, 1960, 5845)), 1, 6, 22,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0135 : BasePool := (.leaf ⟨((-7987, 1484, -5840), (5684,
    -1363, -8120), (-2000, -9800, 245)), 2, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0136 : BasePool := (.node gPool8p52_pool52Part0134
    gPool8p52_pool52Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0137 : BasePool := (.leaf ⟨((-757, 5624, -8240), (-9976,
    -493, 580), (-80, 8260, 5645)), 2, 1, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0138 : BasePool := (.leaf ⟨((4795, -7340, 4820), (-7108,
    -6469, -2780), (5156, -2092, -8315)), 2, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0139 : BasePool := (.node gPool8p52_pool52Part0137
    gPool8p52_pool52Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0140 : BasePool := (.node gPool8p52_pool52Part0136
    gPool8p52_pool52Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0141 : BasePool := (.node gPool8p52_pool52Part0133
    gPool8p52_pool52Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0142 : BasePool := (.leaf ⟨((979, -6728, 7340), (-7480,
    -5365, -3920), (6572, -5104,
    -5555)), 2, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0143 : BasePool := (.leaf ⟨((3829, -1928, -9040), (6920,
    7085, 1420), (6128, -6796, 4045)),
    2, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0144 : BasePool := (.node gPool8p52_pool52Part0142
    gPool8p52_pool52Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0145 : BasePool := (.leaf ⟨((2005, 6040, -7720), (9352,
    -3539, -340), (-2936, -7148,
    -6355)), 2, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0146 : BasePool := (.leaf ⟨((811, -2552, -9640), (-8600,
    -5075, 620), (-5048, 8236,
    -2605)), 2, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0147 : BasePool := (.node gPool8p52_pool52Part0145
    gPool8p52_pool52Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0148 : BasePool := (.node gPool8p52_pool52Part0144
    gPool8p52_pool52Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0149 : BasePool := (.leaf ⟨((5555, 140, 8320), (1268,
    -9901,
    -680), (8224,
    1432, -5515)), 2, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0150 : BasePool := (.leaf ⟨((5675, 1400, -8120), (-5992,
    7469, -2900), (5656, 6508,
    5075)), 2, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0151 : BasePool := (.node gPool8p52_pool52Part0149
    gPool8p52_pool52Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0152 : BasePool := (.leaf ⟨((-8429, 328, -5380), (-440,
    -9995, 80), (-5372, 304,
    8435)), 2, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0153 : BasePool := (.leaf ⟨((-3835, 620, 9220), (-7132,
    6149, -3380), (-5876, -7868,
    -1915)), 2, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0154 : BasePool := (.node gPool8p52_pool52Part0152
    gPool8p52_pool52Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0155 : BasePool := (.node gPool8p52_pool52Part0151
    gPool8p52_pool52Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0156 : BasePool := (.node gPool8p52_pool52Part0148
    gPool8p52_pool52Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0157 : BasePool := (.node gPool8p52_pool52Part0141
    gPool8p52_pool52Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0158 : BasePool := (.leaf ⟨((8819, -2608, 3940), (-400,
    -8725, -4880), (4708, 4144, -7795)), 2, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0159 : BasePool := (.leaf ⟨((2059, 2320, 9512), (1712,
    9485,
    -2684), (-9640, 2180, 1555)), 2, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0160 : BasePool := (.node gPool8p52_pool52Part0158
    gPool8p52_pool52Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0161 : BasePool := (.leaf ⟨((8243, 1280, 5524), (4480,
    -7445,
    -4960), (3476, 6560, -6707)), 2, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0162 : BasePool := (.leaf ⟨((4403, 4940, 7504), (8780,
    -595,
    -4760),
    (-1904, 8680, -4597)), 2, 2, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0163 : BasePool := (.node gPool8p52_pool52Part0161
    gPool8p52_pool52Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0164 : BasePool := (.node gPool8p52_pool52Part0160
    gPool8p52_pool52Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0165 : BasePool := (.leaf ⟨((827, -2020, -9764), (9580,
    -2555, 1340), (-2764, -9460, 1723)), 2, 2, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0166 : BasePool := (.leaf ⟨((-6853, -2020, -7004), (7220,
    -3205, -6140), (-1004, -9260, 3653)), 2, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0167 : BasePool := (.node gPool8p52_pool52Part0165
    gPool8p52_pool52Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0168 : BasePool := (.leaf ⟨((4027, -2660, -8764),
    (-9100, -2245, -3500), (-1036, 9380, -3323)), 2, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0169 : BasePool := (.leaf ⟨((-2995, -2320, -9260),
    (-8336, 5365, 1352), (4652, 8120, -3539)), 2, 2, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0170 : BasePool := (.node gPool8p52_pool52Part0168
    gPool8p52_pool52Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0171 : BasePool := (.node gPool8p52_pool52Part0167
    gPool8p52_pool52Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0172 : BasePool := (.node gPool8p52_pool52Part0164
    gPool8p52_pool52Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0173 : BasePool := (.leaf ⟨((-493, -580, 9976), (8260,
    -5645, 80), (5624, 8240, 757)), 2, 2, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0174 : BasePool := (.leaf ⟨((-6451,
    1100, -7568), (4532, 8525, -2624), (6160, -5120, -5995)), 2, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0175 : BasePool := (.node gPool8p52_pool52Part0173
    gPool8p52_pool52Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0176 : BasePool := (.leaf ⟨((3731, -1180, 9208), (1508,
    -9715, -1856), (9160, 2080, -3445)), 2, 2, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0177 : BasePool := (.leaf ⟨((-6805, -5680, -4640), (2864,
    -7885, 5452), (-6752, 2380, 6989)), 2, 2, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0178 : BasePool := (.node gPool8p52_pool52Part0176
    gPool8p52_pool52Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0179 : BasePool := (.node gPool8p52_pool52Part0175
    gPool8p52_pool52Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0180 : BasePool := (.leaf ⟨((-4717, 7160, -5156), (-4040,
    3445, 8480), (7844, 6080, 1267)), 2, 2, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0181 : BasePool := (.leaf ⟨((-4915, 7220, -4880), (4148,
    -2989, -8600), (-7664, -6248, -1525)), 2, 4, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0182 : BasePool := (.node gPool8p52_pool52Part0180
    gPool8p52_pool52Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0183 : BasePool := (.leaf ⟨((595, -4760, 8780), (-2312,
    8491, 4760), (-9716, -2312, -595)), 2, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0184 : BasePool := (.leaf ⟨((-6853, 1004, -7220), (-7004,
    -3653, 6140), (-2020, 9260, 3205)), 2, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0185 : BasePool := (.node gPool8p52_pool52Part0183
    gPool8p52_pool52Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0186 : BasePool := (.node gPool8p52_pool52Part0182
    gPool8p52_pool52Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0187 : BasePool := (.node gPool8p52_pool52Part0179
    gPool8p52_pool52Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0188 : BasePool := (.node gPool8p52_pool52Part0172
    gPool8p52_pool52Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0189 : BasePool := (.node gPool8p52_pool52Part0157
    gPool8p52_pool52Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0190 : BasePool := (.leaf ⟨((4309, 2488, -8680), (-6040,
    -6355, -4820),
    (-6712, 7316, -1235)), 2, 4, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0191 : BasePool := (.leaf ⟨((-59, 5212, 8540), (-9260,
    3205,
    -2020), (-3788,
    -7916, 4805)), 2, 4, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0192 : BasePool := (.node gPool8p52_pool52Part0190
    gPool8p52_pool52Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0193 : BasePool := (.leaf ⟨((-3115, -2104, -9272), (9320,
    -2605, -2540),
    (-1880, -9428, 2771)), 2, 5, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0194 : BasePool := (.leaf ⟨((-725, -8744, 4808), (8120,
    2285, 5380), (-5800,
    4292, 6931)), 2, 5, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0195 : BasePool := (.node gPool8p52_pool52Part0193
    gPool8p52_pool52Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0196 : BasePool := (.node gPool8p52_pool52Part0192
    gPool8p52_pool52Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0197 : BasePool := (.leaf ⟨((-5075, 8488, -1516), (-5800,
    -2059,
    7888), (6380, 4880, 5965)), 2, 5, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0198 : BasePool := (.leaf ⟨((-9005, -20, -4360), (3500,
    5933, -7256),
    (2600, -8056, -5333)), 2, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0199 : BasePool := (.node gPool8p52_pool52Part0197
    gPool8p52_pool52Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0200 : BasePool := (.leaf ⟨((-2765, -2132, -9376),
    (-4820,
    8749,
    -568), (8320, 4360, -3445)), 2, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0201 : BasePool := (.leaf ⟨((6125, 1412, -7784), (700,
    9709,
    2312),
    (7880, -1960, 5845)), 2, 5, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0202 : BasePool := (.node gPool8p52_pool52Part0200
    gPool8p52_pool52Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0203 : BasePool := (.node gPool8p52_pool52Part0199
    gPool8p52_pool52Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0204 : BasePool := (.node gPool8p52_pool52Part0196
    gPool8p52_pool52Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0205 : BasePool := (.leaf ⟨((5755, 6700, 4700),
    (3620, -7237, 5884), (7340, -1684, -6587)), 2, 5, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0206 : BasePool := (.leaf ⟨((-2605, -4360, 8620),
    (6920, 5387, 4816), (-6740, 7216, 1613)), 2, 5, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0207 : BasePool := (.node gPool8p52_pool52Part0205
    gPool8p52_pool52Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0208 : BasePool := (.leaf ⟨((-3475, -7384, 5788),
    (-8120, -725, -5800), (4700, -6712, -5741)), 2, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0209 : BasePool := (.leaf ⟨((-1715, 3892, 9056),
    (-8780, -4781, 392), (4480, -7880, 4235)), 2, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0210 : BasePool := (.node gPool8p52_pool52Part0208
    gPool8p52_pool52Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0211 : BasePool := (.node gPool8p52_pool52Part0207
    gPool8p52_pool52Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0212 : BasePool := (.leaf ⟨((-755,
    -9764, 2048), (9820, -365, 1880), (-1760, 2152, 9611)), 2, 5, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0213 : BasePool := (.leaf ⟨((6395, -532,
    -7676), (-6460, 5051, -5732), (4180, 8620, 2885)), 2, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0214 : BasePool := (.node gPool8p52_pool52Part0212
    gPool8p52_pool52Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0215 : BasePool := (.leaf ⟨((-1675,
    6776, 7168), (-8120, -5075, 2900), (5600, -5332, 6349)), 2, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0216 : BasePool := (.leaf ⟨((-2605, 8084,
    -5288), (8980, 4045, 1760), (3560, -4288, -8309)), 2, 5, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0217 : BasePool := (.node gPool8p52_pool52Part0215
    gPool8p52_pool52Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0218 : BasePool := (.node gPool8p52_pool52Part0214
    gPool8p52_pool52Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0219 : BasePool := (.node gPool8p52_pool52Part0211
    gPool8p52_pool52Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0220 : BasePool := (.node gPool8p52_pool52Part0204
    gPool8p52_pool52Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0221 : BasePool := (.leaf ⟨((4915, 2848, -8236), (-1280,
    9589, 2552), (8620, -200, 5075)), 2, 5, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0222 : BasePool := (.leaf ⟨((-1925, -3308, -9244),
    (-4700,
    8581, -2092), (8620, 3940, -3205)), 2, 5, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0223 : BasePool := (.node gPool8p52_pool52Part0221
    gPool8p52_pool52Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0224 : BasePool := (.leaf ⟨((-5485, 8072, -2204), (-8120,
    -5771, -928), (-2020, 1280, 9715)), 2, 5, 22,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0225 : BasePool := (.leaf ⟨((2165, -1624, -9632), (-8680,
    4205, -2660), (4480, 8932, -499)), 2, 5, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0226 : BasePool := (.node gPool8p52_pool52Part0224
    gPool8p52_pool52Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0227 : BasePool := (.node gPool8p52_pool52Part0223
    gPool8p52_pool52Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0228 : BasePool := (.leaf ⟨((6805, 3280, 6560), (3280,
    6643,
    -6724), (-6560, 6724, 3443)), 2, 6, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0229 : BasePool := (.leaf ⟨((-4165, -724, -9068), (9020,
    965, -4220), (1180, -9932, 251)), 2, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0230 : BasePool := (.node gPool8p52_pool52Part0228
    gPool8p52_pool52Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0231 : BasePool := (.leaf ⟨((-2285, 3268, 9176), (-4420,
    8051, -3968), (-8680, -4960, -395)), 2, 6, 3,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0232 : BasePool := (.leaf ⟨((-3245, 1576, 9332), (-280,
    9845, -1760), (-9460, -832, -3149)), 2, 6, 3,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0233 : BasePool := (.node gPool8p52_pool52Part0231
    gPool8p52_pool52Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0234 : BasePool := (.node gPool8p52_pool52Part0230
    gPool8p52_pool52Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0235 : BasePool := (.node gPool8p52_pool52Part0227
    gPool8p52_pool52Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0236 : BasePool := (.leaf ⟨((5755, 6700, 4700), (-8060,
    3643, 4676), (1420, -6476,
    7493)), 2, 6, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0237 : BasePool := (.leaf ⟨((-3115, -7096, 6328), (-8680,
    -595, -4940), (3880, -7028,
    -5971)), 2, 6, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0238 : BasePool := (.node gPool8p52_pool52Part0236
    gPool8p52_pool52Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0239 : BasePool := (.leaf ⟨((-4525, -1912, 8716), (-8600,
    3541, -3688), (-2380,
    -9160, -3245)), 2, 6, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0240 : BasePool := (.leaf ⟨((1925, 4076, 8932), (-9380,
    -1925, 2900), (2900, -8932,
    3451)), 2, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0241 : BasePool := (.node gPool8p52_pool52Part0239
    gPool8p52_pool52Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0242 : BasePool := (.node gPool8p52_pool52Part0238
    gPool8p52_pool52Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0243 : BasePool := (.leaf ⟨((595, -7028, -7096), (-4940,
    5971, -6328),
    (8680, 3880, -3115)), 2, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0244 : BasePool := (.leaf ⟨((-5755, -3700, 7300), (260,
    8837, 4684), (-8180,
    2884, -4987)), 2, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0245 : BasePool := (.node gPool8p52_pool52Part0243
    gPool8p52_pool52Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0246 : BasePool := (.leaf ⟨((-6005, 4960, -6280), (8000,
    3917, -4556), (200,
    -7756, -6317)), 2, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0247 : BasePool := (.leaf ⟨((7795, 1540, 6080), (6140,
    -3853, -6896), (1280, 9104,
    -3947)), 2, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0248 : BasePool := (.node gPool8p52_pool52Part0246
    gPool8p52_pool52Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0249 : BasePool := (.node gPool8p52_pool52Part0245
    gPool8p52_pool52Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0250 : BasePool := (.node gPool8p52_pool52Part0242
    gPool8p52_pool52Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0251 : BasePool := (.node gPool8p52_pool52Part0235
    gPool8p52_pool52Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0252 : BasePool := (.node gPool8p52_pool52Part0220
    gPool8p52_pool52Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0253 : BasePool := (.node gPool8p52_pool52Part0189
    gPool8p52_pool52Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0254 : BasePool := (.node gPool8p52_pool52Part0126
    gPool8p52_pool52Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0255 : BasePool := (.leaf ⟨((2995, 8800, -3700), (-9440,
    3307, 224), (1420, 3424, 9293)), 2, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0256 : BasePool := (.leaf ⟨((-725,
    232, -9976), (-1400, 9901, 332), (9880, 1420, -685)), 2, 6, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0257 : BasePool := (.node gPool8p52_pool52Part0255
    gPool8p52_pool52Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0258 : BasePool := (.leaf ⟨((2245,
    -3500, -9100), (-9380, -3323, -1036), (-2660, 8764, -4027)), 2, 6, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0259 : BasePool := (.leaf ⟨((-3323,
    -4564, 8260), (-9436, 1477, -2980), (140, -8780, -4795)), 3, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0260 : BasePool := (.node gPool8p52_pool52Part0258
    gPool8p52_pool52Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0261 : BasePool := (.node gPool8p52_pool52Part0257
    gPool8p52_pool52Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0262 : BasePool := (.leaf ⟨((-9595, 1540, -2380), (812,
    9541, 2900), (2716, 2588, -9275)), 3, 1, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0263 : BasePool := (.leaf ⟨((6779,
    -7028, 2180), (4220, 1285, -8980), (6028, 7004, 3835)), 3, 1, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0264 : BasePool := (.node gPool8p52_pool52Part0262
    gPool8p52_pool52Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0265 : BasePool := (.leaf ⟨((8075,
    -5600, 1880), (5312, 5491, -6460), (2584, 6212, 7405)), 3, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0266 : BasePool := (.leaf ⟨((-725, 1400,
    9880), (9512, 3091, 260), (-3016, 9412, -1555)), 3, 1, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0267 : BasePool := (.node gPool8p52_pool52Part0265
    gPool8p52_pool52Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0268 : BasePool := (.node gPool8p52_pool52Part0264
    gPool8p52_pool52Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0269 : BasePool := (.node gPool8p52_pool52Part0261
    gPool8p52_pool52Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0270 : BasePool := (.leaf ⟨((-197, -6796, -7340), (-7204,
    -4997, 4820), (-6940, 5380, -4795)), 3, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0271 : BasePool := (.leaf ⟨((-2765, 8780, -3920), (9548,
    2989, -40), (1136, -3752, -9205)), 3, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0272 : BasePool := (.node gPool8p52_pool52Part0270
    gPool8p52_pool52Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0273 : BasePool := (.leaf ⟨((-109, 7588, -6520), (9820,
    -1165, -1520), (-1912, -6416, -7435)), 3, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0274 : BasePool := (.leaf ⟨((7405, -1660, 6520), (-2372,
    8429, 4840), (-6296, -5128, 5845)), 3, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0275 : BasePool := (.node gPool8p52_pool52Part0273
    gPool8p52_pool52Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0276 : BasePool := (.node gPool8p52_pool52Part0272
    gPool8p52_pool52Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0277 : BasePool := (.leaf ⟨((-499, -9632, 2660), (4480,
    2165, 8680), (-8932, 1624, 4205)), 3, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0278 : BasePool := (.leaf ⟨((-4499, -2632, -8540), (-280,
    -9515, 3080), (-8932, 1624, 4205)), 3, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0279 : BasePool := (.node gPool8p52_pool52Part0277
    gPool8p52_pool52Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0280 : BasePool := (.leaf ⟨((-3763, 8116, -4480), (-4684,
    -5837, -6640), (-8000, -400, 5995)), 3, 1, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0281 : BasePool := (.leaf ⟨((-9715, 580, -2320), (188,
    -9491, -3160), (-2384, -3112, 9205)), 3, 1, 19,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0282 : BasePool := (.node gPool8p52_pool52Part0280
    gPool8p52_pool52Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0283 : BasePool := (.node gPool8p52_pool52Part0279
    gPool8p52_pool52Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0284 : BasePool := (.node gPool8p52_pool52Part0276
    gPool8p52_pool52Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0285 : BasePool := (.node gPool8p52_pool52Part0269
    gPool8p52_pool52Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0286 : BasePool := (.leaf ⟨((1595, 1060, -9820), (5452,
    -8389, -20), (-8236,
    -5348, -1915)), 3, 1, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0287 : BasePool := (.leaf ⟨((-59, -5212, -8540), (9260,
    3205, -2020), (3788,
    -7916, 4805)), 3, 1, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0288 : BasePool := (.node gPool8p52_pool52Part0286
    gPool8p52_pool52Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0289 : BasePool := (.leaf ⟨((1555, 5240, 8380), (-4792,
    7819, -4000),
    (-8644, -3392, 3725)), 3, 1, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0290 : BasePool := (.leaf ⟨((-3539, 8120, -4652), (-1352,
    -5365, -8336),
    (-9260, -2320, 2995)), 3, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0291 : BasePool := (.node gPool8p52_pool52Part0289
    gPool8p52_pool52Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0292 : BasePool := (.node gPool8p52_pool52Part0288
    gPool8p52_pool52Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0293 : BasePool := (.leaf ⟨((-6293, -2320, -7424), (3440,
    -9395, 20), (-6976, -2540, 6707)), 3, 2, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0294 : BasePool := (.leaf ⟨((-1165, -1520, -9820), (6416,
    7435,
    -1912), (7588, -6520, 109)), 3, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0295 : BasePool := (.node gPool8p52_pool52Part0293
    gPool8p52_pool52Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0296 : BasePool := (.leaf ⟨((-4997, 4820, 7204), (-5380,
    4795,
    -6940), (-6796, -7340, 197)), 3, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0297 : BasePool := (.leaf ⟨((-7685, -580, -6380), (6196,
    -3205,
    -7172), (-1628, -9460, 2821)), 3, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0298 : BasePool := (.node gPool8p52_pool52Part0296
    gPool8p52_pool52Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0299 : BasePool := (.node gPool8p52_pool52Part0295
    gPool8p52_pool52Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0300 : BasePool := (.node gPool8p52_pool52Part0292
    gPool8p52_pool52Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0301 : BasePool := (.leaf ⟨((1613, 8620,
    -4816), (-6740, -2605, -6920), (-7216, 4360, 5387)), 3, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0302 : BasePool := (.leaf ⟨((-5261, -3520,
    -7748), (2048, -9365, 2864), (-8260, -80, 5645)), 3, 2, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0303 : BasePool := (.node gPool8p52_pool52Part0301
    gPool8p52_pool52Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0304 : BasePool := (.leaf ⟨((3205,
    -2020, -9260), (7916, -4805, 3788), (-5212, -8540, 59)), 3, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0305 : BasePool := (.leaf ⟨((3323, -140,
    -9436), (-8260, 4795, -2980), (4564, 8780, 1477)), 3, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0306 : BasePool := (.node gPool8p52_pool52Part0304
    gPool8p52_pool52Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0307 : BasePool := (.node gPool8p52_pool52Part0303
    gPool8p52_pool52Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0308 : BasePool := (.leaf ⟨((-493, -6020, 7976), (-580,
    -7955, -6040), (9976, -760, 43)), 3, 2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0309 : BasePool := (.leaf ⟨((5893,
    2540, -7676), (-7300, 5755, -3700), (3476, 7780, 5243)), 3, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0310 : BasePool := (.node gPool8p52_pool52Part0308
    gPool8p52_pool52Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0311 : BasePool := (.leaf ⟨((4165, -2380, -8780), (-1724,
    9275, -3332), (8932, 2900, 3451)), 3, 2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0312 : BasePool := (.leaf ⟨((-4595, 8480, -2660), (-8576,
    -3445, 3832), (2332, 4040, 8851)), 3, 2, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0313 : BasePool := (.node gPool8p52_pool52Part0311
    gPool8p52_pool52Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0314 : BasePool := (.node gPool8p52_pool52Part0310
    gPool8p52_pool52Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0315 : BasePool := (.node gPool8p52_pool52Part0307
    gPool8p52_pool52Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0316 : BasePool := (.node gPool8p52_pool52Part0300
    gPool8p52_pool52Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0317 : BasePool := (.node gPool8p52_pool52Part0285
    gPool8p52_pool52Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0318 : BasePool := (.leaf ⟨((-5075, 8120, -2900), (-4664,
    245, 8848), (7252, 5840,
    3661)), 3, 2, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0319 : BasePool := (.leaf ⟨((-811, -8600, 5048), (-2552,
    5075, 8236), (-9640, -620,
    -2605)), 3, 3, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0320 : BasePool := (.node gPool8p52_pool52Part0318
    gPool8p52_pool52Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0321 : BasePool := (.leaf ⟨((9523, -2380, 1936), (-1100,
    3245, 9400), (-2864,
    -9160, 2827)), 3, 3, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0322 : BasePool := (.leaf ⟨((-2957, 6020, -7424), (4220,
    7795, 4640), (8576, -1760,
    -4843)), 3, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0323 : BasePool := (.node gPool8p52_pool52Part0321
    gPool8p52_pool52Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0324 : BasePool := (.node gPool8p52_pool52Part0320
    gPool8p52_pool52Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0325 : BasePool := (.leaf ⟨((-3475, -8120, 4700), (-7624,
    5365, 3632),
    (-5468, -2320, -8051)), 3, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0326 : BasePool := (.leaf ⟨((8939, 640, 4448), (2048,
    -9395,
    -2764), (4000,
    3380, -8525)), 3, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0327 : BasePool := (.node gPool8p52_pool52Part0325
    gPool8p52_pool52Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0328 : BasePool := (.leaf ⟨((-8203, 3280, -4696), (2960,
    -4595, -8380),
    (-4904, -8260, 2797)), 3, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0329 : BasePool := (.leaf ⟨((109, 9800, -2012), (-9512,
    725,
    3016), (3100,
    1880, 9325)), 3, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0330 : BasePool := (.node gPool8p52_pool52Part0328
    gPool8p52_pool52Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0331 : BasePool := (.node gPool8p52_pool52Part0327
    gPool8p52_pool52Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0332 : BasePool := (.node gPool8p52_pool52Part0324
    gPool8p52_pool52Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0333 : BasePool := (.leaf ⟨((-2629, 7540, -6028), (-9628,
    -1595, 2204), (700, 6380, 7675)), 3, 3, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0334 : BasePool := (.leaf ⟨((-2699, -5320, 8032), (-8968,
    4435,
    -76), (-3520, -7220, -5965)), 3, 3, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0335 : BasePool := (.node gPool8p52_pool52Part0333
    gPool8p52_pool52Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0336 : BasePool := (.leaf ⟨((5755, 260, -8180), (-5972,
    6971, -3980), (5596, 7172, 4165)), 3, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0337 : BasePool := (.leaf ⟨((-3853, -6896, 6140), (-9104,
    3947,
    -1280), (-1540, -6080, -7795)), 3, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0338 : BasePool := (.node gPool8p52_pool52Part0336
    gPool8p52_pool52Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0339 : BasePool := (.node gPool8p52_pool52Part0335
    gPool8p52_pool52Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0340 : BasePool := (.leaf ⟨((5675, -1400, 8120),
    (5992, 7469, -2900), (-5656, 6508, 5075)), 3, 4, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0341 : BasePool := (.leaf ⟨((1723, 836, 9820), (9836,
    -773, -1660), (620, 9940, -955)), 3, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0342 : BasePool := (.node gPool8p52_pool52Part0340
    gPool8p52_pool52Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0343 : BasePool := (.leaf ⟨((3731, 3292, -8680), (-2980,
    -8435, -4480), (-8792, 4256, -2165)), 3, 4, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0344 : BasePool := (.leaf ⟨((-5965, -6380, 4880), (-7148,
    6989, 400), (-3664, -3248, -8725)), 3, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0345 : BasePool := (.node gPool8p52_pool52Part0343
    gPool8p52_pool52Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0346 : BasePool := (.node gPool8p52_pool52Part0342
    gPool8p52_pool52Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0347 : BasePool := (.node gPool8p52_pool52Part0339
    gPool8p52_pool52Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0348 : BasePool := (.node gPool8p52_pool52Part0332
    gPool8p52_pool52Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0349 : BasePool := (.leaf ⟨((109, -1912, 9820), (6520,
    -7435, -1520), (7588, 6416, 1165)), 3, 4, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0350 : BasePool := (.leaf ⟨((2299,
    3668, -9020), (-2780, -8635, -4220), (-9332, 3476, -965)), 3, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0351 : BasePool := (.node gPool8p52_pool52Part0349
    gPool8p52_pool52Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0352 : BasePool := (.leaf ⟨((-8275, -200, -5620), (-3112,
    8491, 4280), (4684, 5288, -7085)), 3, 4, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0353 : BasePool := (.leaf ⟨((685, 5720, -8180), (4792,
    -7381, -4760), (-8756, -3592, -3245)), 3, 4, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0354 : BasePool := (.node gPool8p52_pool52Part0352
    gPool8p52_pool52Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0355 : BasePool := (.node gPool8p52_pool52Part0351
    gPool8p52_pool52Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0356 : BasePool := (.leaf ⟨((-4469, -8008, 4000), (-8840,
    3245, -3380), (1408, -5044, -8525)), 3, 4, 21,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0357 : BasePool := (.leaf ⟨((-4597, -1904, -8680), (7504,
    4403, -4940), (4760, -8780, -595)), 3, 4, 21,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0358 : BasePool := (.node gPool8p52_pool52Part0356
    gPool8p52_pool52Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0359 : BasePool := (.leaf ⟨((2605, -5932, 7624), (7340,
    6349, 2432), (-6280, 4960, 6005)), 3, 5, 1,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0360 : BasePool := (.leaf ⟨((6395, 4180, -6460), (-2660,
    9083, 3244), (7220, -356, 6917)), 3, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0361 : BasePool := (.node gPool8p52_pool52Part0359
    gPool8p52_pool52Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0362 : BasePool := (.node gPool8p52_pool52Part0358
    gPool8p52_pool52Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0363 : BasePool := (.node gPool8p52_pool52Part0355
    gPool8p52_pool52Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0364 : BasePool := (.leaf ⟨((-205, -7280, 6860), (7280,
    4597, 5096), (-6860, 5096, 5203)),
    3, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0365 : BasePool := (.leaf ⟨((-1925, -5764, 7948), (8620,
    2885, 4180), (-4700, 7652, 4411)), 3, 5, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0366 : BasePool := (.node gPool8p52_pool52Part0364
    gPool8p52_pool52Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0367 : BasePool := (.leaf ⟨((8275, -3112, 4684), (-200,
    -8491, -5288), (5620, 4280, -7085)), 3, 5,
    6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0368 : BasePool := (.leaf ⟨((1555, 9512, -2684), (9640,
    -2059, -1712), (-2180, -2320, -9485)), 3, 5, 10,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0369 : BasePool := (.node gPool8p52_pool52Part0367
    gPool8p52_pool52Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0370 : BasePool := (.node gPool8p52_pool52Part0366
    gPool8p52_pool52Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0371 : BasePool := (.leaf ⟨((-9595, -812, -2716), (1540,
    -9541, -2588), (-2380, -2900,
    9275)), 3, 5, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0372 : BasePool := (.leaf ⟨((1525, 7664, -6248), (4880,
    4915, 7220), (8600, -4148, -2989)),
    3, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0373 : BasePool := (.node gPool8p52_pool52Part0371
    gPool8p52_pool52Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0374 : BasePool := (.leaf ⟨((7675, 4388, 4684), (3500,
    3259,
    -8788), (-5380, 8380, 965)),
    3, 5, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0375 : BasePool := (.leaf ⟨((955, -1660, 9820), (9940,
    773,
    -836), (-620, 9836, 1723)), 3, 5, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0376 : BasePool := (.node gPool8p52_pool52Part0374
    gPool8p52_pool52Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0377 : BasePool := (.node gPool8p52_pool52Part0373
    gPool8p52_pool52Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0378 : BasePool := (.node gPool8p52_pool52Part0370
    gPool8p52_pool52Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0379 : BasePool := (.node gPool8p52_pool52Part0363
    gPool8p52_pool52Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0380 : BasePool := (.node gPool8p52_pool52Part0348
    gPool8p52_pool52Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0381 : BasePool := (.node gPool8p52_pool52Part0317
    gPool8p52_pool52Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0382 : BasePool := (.leaf ⟨((1675, 392, 9856), (9800,
    1069,
    -1708), (-1120, 9940, -205)), 3, 5, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0383 : BasePool := (.leaf ⟨((5435, 4564, 7052), (7580,
    955,
    -6460),
    (-3620, 8852, -2939)), 3, 5, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0384 : BasePool := (.node gPool8p52_pool52Part0382
    gPool8p52_pool52Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0385 : BasePool := (.leaf ⟨((-755, 9764, -2048), (-9820,
    -365,
    1880), (1760, 2152, 9611)), 3, 5, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0386 : BasePool := (.leaf ⟨((7405, -6724, 232), (5380,
    6125,
    5800),
    (-4040, -4168, 8149)), 3, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0387 : BasePool := (.node gPool8p52_pool52Part0385
    gPool8p52_pool52Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0388 : BasePool := (.node gPool8p52_pool52Part0384
    gPool8p52_pool52Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0389 : BasePool := (.leaf ⟨((-3115, 7096, -6328), (8680,
    -595, -4940), (-3880, -7028, -5971)), 3, 6, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0390 : BasePool := (.leaf ⟨((-3245, -1576, -9332), (280,
    9845,
    -1760), (9460, -832, -3149)), 3, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0391 : BasePool := (.node gPool8p52_pool52Part0389
    gPool8p52_pool52Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0392 : BasePool := (.leaf ⟨((-2285, -3268, -9176), (4420,
    8051, -3968), (8680, -4960, -395)), 3, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0393 : BasePool := (.leaf ⟨((5165, -7832, 3476), (7480,
    6101,
    2632), (-4180, 1240, 9005)), 3, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0394 : BasePool := (.node gPool8p52_pool52Part0392
    gPool8p52_pool52Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0395 : BasePool := (.node gPool8p52_pool52Part0391
    gPool8p52_pool52Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0396 : BasePool := (.node gPool8p52_pool52Part0388
    gPool8p52_pool52Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0397 : BasePool := (.leaf ⟨((4205, 7588,
    -4984), (-4060, -3341, -8512), (-8120, 5600, 1675)), 3, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0398 : BasePool := (.leaf ⟨((1555, 6404,
    7528), (9220, 1805, -3440), (-3560, 7472, -5621)), 3, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0399 : BasePool := (.node gPool8p52_pool52Part0397
    gPool8p52_pool52Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0400 : BasePool := (.leaf ⟨((-3595,
    -2456, 9008), (-9320, 365, -3620), (560, -9692, -2419)), 3, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0401 : BasePool := (.leaf ⟨((2995, -1420,
    -9440), (-3700, -9293, 224), (-8800, 3424, -3307)), 3, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0402 : BasePool := (.node gPool8p52_pool52Part0400
    gPool8p52_pool52Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0403 : BasePool := (.node gPool8p52_pool52Part0399
    gPool8p52_pool52Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0404 : BasePool := (.leaf ⟨((-6005, 200, -8000), (-6280,
    -6317, 4556), (-4960, 7756, 3917)), 3, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0405 : BasePool := (.leaf ⟨((245, -5840, 8120), (2000,
    7987,
    5684), (-9800, 1484, 1363)), 3, 6, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0406 : BasePool := (.node gPool8p52_pool52Part0404
    gPool8p52_pool52Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0407 : BasePool := (.leaf ⟨((-3205, -8324, 4532), (7220,
    955, 6860), (-6140, 5468, 5701)), 3, 6, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0408 : BasePool := (.leaf ⟨((-7955, 4088, -4484), (-4360,
    1291, 8912), (4220, 9040, 755)), 3, 6, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0409 : BasePool := (.node gPool8p52_pool52Part0407
    gPool8p52_pool52Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0410 : BasePool := (.node gPool8p52_pool52Part0406
    gPool8p52_pool52Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0411 : BasePool := (.node gPool8p52_pool52Part0403
    gPool8p52_pool52Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0412 : BasePool := (.node gPool8p52_pool52Part0396
    gPool8p52_pool52Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0413 : BasePool := (.leaf ⟨((-725, 4808, -8744), (-5800,
    6931, 4292), (8120, 5380, 2285)),
    3, 6, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0414 : BasePool := (.leaf ⟨((-5075, 7700, -3880), (-8468,
    -5299, 560), (-1624, 3568, 9205)), 4, 1,
    1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0415 : BasePool := (.node gPool8p52_pool52Part0413
    gPool8p52_pool52Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0416 : BasePool := (.leaf ⟨((-661, -3248, -9440), (-3760,
    8845, -2780), (9248, 3364, -1805)), 4,
    1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0417 : BasePool := (.leaf ⟨((-109, -9512, 3100), (9800,
    -725, -1880), (2012, 3016, 9325)), 4, 1, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0418 : BasePool := (.node gPool8p52_pool52Part0416
    gPool8p52_pool52Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0419 : BasePool := (.node gPool8p52_pool52Part0415
    gPool8p52_pool52Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0420 : BasePool := (.leaf ⟨((-2677, 64, 9640), (2464,
    9677,
    620), (-9320, 2540, -2605)), 4,
    1, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0421 : BasePool := (.leaf ⟨((-6643, -1724, -7280), (4676,
    6643, -5840), (5840, -7280, -3605)), 4, 1,
    6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0422 : BasePool := (.node gPool8p52_pool52Part0420
    gPool8p52_pool52Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0423 : BasePool := (.leaf ⟨((-4411, 52, 8980), (-4540,
    -8645, -2180), (7748, -5036, 3835)), 4, 1,
    8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0424 : BasePool := (.leaf ⟨((-8581, 2092, -4700), (3940,
    -3205, -8620), (-3308, -9244, 1925)), 4, 1, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0425 : BasePool := (.node gPool8p52_pool52Part0423
    gPool8p52_pool52Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0426 : BasePool := (.node gPool8p52_pool52Part0422
    gPool8p52_pool52Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0427 : BasePool := (.node gPool8p52_pool52Part0419
    gPool8p52_pool52Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0428 : BasePool := (.leaf ⟨((9325, -3100, 1880), (2332,
    9101, 3440), (-2776, -2768,
    9205)), 4, 1, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0429 : BasePool := (.leaf ⟨((-3853, -4004, 8320), (8996,
    403, 4360), (-2080, 9160, 3445)),
    4, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0430 : BasePool := (.node gPool8p52_pool52Part0428
    gPool8p52_pool52Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0431 : BasePool := (.leaf ⟨((-5333, 7256, -4360), (8056,
    5933, 20), (2600, -3500, -9005)),
    4, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0432 : BasePool := (.leaf ⟨((5075, -2900, -8120), (-6508,
    -7469, -1400), (-5656, 5992, -5675)), 4,
    1, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0433 : BasePool := (.node gPool8p52_pool52Part0431
    gPool8p52_pool52Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0434 : BasePool := (.node gPool8p52_pool52Part0430
    gPool8p52_pool52Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0435 : BasePool := (.leaf ⟨((7469, -2900, 5992), (6508,
    5075, -5656), (-1400, 8120,
    5675)), 4, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0436 : BasePool := (.leaf ⟨((-6931, 580, 7192), (-892,
    -9965, -56), (7160, -680, 6955)), 4,
    2, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0437 : BasePool := (.node gPool8p52_pool52Part0435
    gPool8p52_pool52Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0438 : BasePool := (.leaf ⟨((7885, 980, 6080), (3116,
    7885,
    -5312), (-5312, 6080, 5909)), 4,
    2, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0439 : BasePool := (.leaf ⟨((-251, -1180, 9932), (9068,
    4165, 724), (-4220, 9020, 965)), 4, 2, 1,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0440 : BasePool := (.node gPool8p52_pool52Part0438
    gPool8p52_pool52Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0441 : BasePool := (.node gPool8p52_pool52Part0437
    gPool8p52_pool52Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0442 : BasePool := (.node gPool8p52_pool52Part0434
    gPool8p52_pool52Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0443 : BasePool := (.node gPool8p52_pool52Part0427
    gPool8p52_pool52Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0444 : BasePool := (.node gPool8p52_pool52Part0412
    gPool8p52_pool52Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0445 : BasePool := (.leaf ⟨((-5125, 5620, -6500), (284,
    7675, 6412),
    (8588, 3100, -4091)), 4, 2, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0446 : BasePool := (.leaf ⟨((-4915, -4880, -7220),
    (-7664,
    -1525, 6248),
    (-4148, 8600, -2989)), 4, 2, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0447 : BasePool := (.node gPool8p52_pool52Part0445
    gPool8p52_pool52Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0448 : BasePool := (.leaf ⟨((-493, 7300, -6824), (9860,
    -755,
    -1520), (-1624, -6800, -7157)), 4, 2, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0449 : BasePool := (.leaf ⟨((-6805, 5680, -4640), (-2864,
    -7885,
    -5452), (-6752, -2380, 6989)), 4, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0450 : BasePool := (.node gPool8p52_pool52Part0448
    gPool8p52_pool52Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0451 : BasePool := (.node gPool8p52_pool52Part0447
    gPool8p52_pool52Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0452 : BasePool := (.leaf ⟨((2059, -5800, -7888),
    (5288, -6125, 5884), (-8240, -5380, 1805)), 4, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0453 : BasePool := (.leaf ⟨((7693, -6160, 1724),
    (-2000, 245, 9800), (-6076, -7880, -1043)), 4, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0454 : BasePool := (.node gPool8p52_pool52Part0452
    gPool8p52_pool52Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0455 : BasePool := (.leaf ⟨((-493, 580, 9976),
    (-6020, 7955, -760), (-7976, -6040, -43)), 4, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0456 : BasePool := (.leaf ⟨((-5333, -4360, 7256), (2600,
    -9005, -3500), (8056, 20, 5933)), 4, 2, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0457 : BasePool := (.node gPool8p52_pool52Part0455
    gPool8p52_pool52Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0458 : BasePool := (.node gPool8p52_pool52Part0454
    gPool8p52_pool52Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0459 : BasePool := (.node gPool8p52_pool52Part0451
    gPool8p52_pool52Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0460 : BasePool := (.leaf ⟨((365, -7580,
    6520), (-7396, -4595, -4928), (6728, -4640, -5771)), 4, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0461 : BasePool := (.leaf ⟨((-1165, -9380,
    3280), (3676, -3475, -8632), (9232, 200, 3851)), 4, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0462 : BasePool := (.node gPool8p52_pool52Part0460
    gPool8p52_pool52Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0463 : BasePool := (.leaf ⟨((1427, 6940,
    -7064), (-5020, -5645, -6560), (-8536, 4480, 2677)), 4, 2, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0464 : BasePool := (.leaf ⟨((725, -8120,
    5800), (-7064, -4525, -5452), (7048, -3700, -6061)), 4, 2, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0465 : BasePool := (.node gPool8p52_pool52Part0463
    gPool8p52_pool52Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0466 : BasePool := (.node gPool8p52_pool52Part0462
    gPool8p52_pool52Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0467 : BasePool := (.leaf ⟨((-3205, 580, 9460), (6196,
    7685,
    1628), (-7172, 6380, -2821)), 4, 2, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0468 : BasePool := (.leaf ⟨((7867,
    -5380, 3044), (-5900, -8005, 1100), (1844, -2660, -9467)), 4, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0469 : BasePool := (.node gPool8p52_pool52Part0467
    gPool8p52_pool52Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0470 : BasePool := (.leaf ⟨((-3277, -4640, 8236), (8000,
    -6005, -200), (5036, 6520, 5677)), 4, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0471 : BasePool := (.leaf ⟨((-1595, -580, 9860), (5044,
    -8635, 308), (8492, 5020, 1669)), 4, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0472 : BasePool := (.node gPool8p52_pool52Part0470
    gPool8p52_pool52Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0473 : BasePool := (.node gPool8p52_pool52Part0469
    gPool8p52_pool52Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0474 : BasePool := (.node gPool8p52_pool52Part0466
    gPool8p52_pool52Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0475 : BasePool := (.node gPool8p52_pool52Part0459
    gPool8p52_pool52Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0476 : BasePool := (.leaf ⟨((-6355, -4820, 6040), (-7316,
    1235, -6712), (2488, -8680,
    -4309)), 4, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0477 : BasePool := (.leaf ⟨((1747, -7960, 5804), (9800,
    2005, -200), (-1004, 5720,
    8147)), 4, 3, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0478 : BasePool := (.node gPool8p52_pool52Part0476
    gPool8p52_pool52Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0479 : BasePool := (.leaf ⟨((-3373, 7960, -5036), (9320,
    3595, -560), (1364,
    -4880, -8627)), 4, 3, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0480 : BasePool := (.leaf ⟨((2989, -40, 9548), (3752,
    9205,
    -1136), (-8780, 3920,
    2765)), 4, 3, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0481 : BasePool := (.node gPool8p52_pool52Part0479
    gPool8p52_pool52Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0482 : BasePool := (.node gPool8p52_pool52Part0478
    gPool8p52_pool52Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0483 : BasePool := (.leaf ⟨((-6899, -1060, -7168),
    (-7132,
    -755, 6976),
    (-1280, 9920, -235)), 4, 3, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0484 : BasePool := (.leaf ⟨((5971, 4940, -6328), (7028,
    595,
    7096), (3880,
    -8680, -3115)), 4, 3, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0485 : BasePool := (.node gPool8p52_pool52Part0483
    gPool8p52_pool52Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0486 : BasePool := (.leaf ⟨((5075, 3880, -7700), (8584,
    -3115, 4088),
    (-812, -8680, -4909)), 4, 3, 22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0487 : BasePool := (.leaf ⟨((-6293, -2320, 7424), (3440,
    -9395, -20),
    (6976, 2540, 6707)), 4, 3, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0488 : BasePool := (.node gPool8p52_pool52Part0486
    gPool8p52_pool52Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0489 : BasePool := (.node gPool8p52_pool52Part0485
    gPool8p52_pool52Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0490 : BasePool := (.node gPool8p52_pool52Part0482
    gPool8p52_pool52Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0491 : BasePool := (.leaf ⟨((-3829, -6128, -6920),
    (9040, -4045, -1420), (-1928, -6796, 7085)), 4, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0492 : BasePool := (.leaf ⟨((4589, -3752, -8060),
    (-4360, 6955, -5720), (7748, 6136, 1555)), 4, 4, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0493 : BasePool := (.node gPool8p52_pool52Part0491
    gPool8p52_pool52Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0494 : BasePool := (.leaf ⟨((8555, -4640, 2320),
    (2848, 461, -9580), (4336, 8852, 1715)), 4, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0495 : BasePool := (.leaf ⟨((-3595, -3440, 8680), (-7792,
    -4019, -4820), (5144, -8492, -1235)), 4, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0496 : BasePool := (.node gPool8p52_pool52Part0494
    gPool8p52_pool52Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0497 : BasePool := (.node gPool8p52_pool52Part0493
    gPool8p52_pool52Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0498 : BasePool := (.leaf ⟨((-9325, 3100,
    -1880), (-2012, -109, 9800), (3016, 9512, 725)), 4, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0499 : BasePool := (.leaf ⟨((1165, 9380, -3280),
    (-9892, 781, -1280), (-944, 3392, 9365)), 4, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0500 : BasePool := (.node gPool8p52_pool52Part0498
    gPool8p52_pool52Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0501 : BasePool := (.leaf ⟨((-2317, -6944,
    6820), (6944, 3733, 6160), (-6820, 6160, 3955)), 4, 4, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0502 : BasePool := (.leaf ⟨((8459, 3088, 4360),
    (3440, -9395, -20), (4088, 1516, -9005)), 4, 4, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0503 : BasePool := (.node gPool8p52_pool52Part0501
    gPool8p52_pool52Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0504 : BasePool := (.node gPool8p52_pool52Part0500
    gPool8p52_pool52Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0505 : BasePool := (.node gPool8p52_pool52Part0497
    gPool8p52_pool52Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0506 : BasePool := (.node gPool8p52_pool52Part0490
    gPool8p52_pool52Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0507 : BasePool := (.node gPool8p52_pool52Part0475
    gPool8p52_pool52Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0508 : BasePool := (.node gPool8p52_pool52Part0444
    gPool8p52_pool52Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0509 : BasePool := (.node gPool8p52_pool52Part0381
    gPool8p52_pool52Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p52_pool52Part0510 : BasePool := (.node gPool8p52_pool52Part0254
    gPool8p52_pool52Part0509)

/-- Generated certificate root. -/
noncomputable def pool52 : BasePool := gPool8p52_pool52Part0510

theorem pool52_ok : poolValid 23 29 dirs23 dirs29 pool52 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
