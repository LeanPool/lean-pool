/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p73 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool73` for the quad geo pool8p73 case. -/
noncomputable abbrev gPool8p73_pool73Part0000 : BasePool := (.leaf ⟨((2745, 4950, -8250), (8250,
    -5625, -630), (-4950, -6630, -5625)), 0, 0, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0001 : BasePool := (.leaf ⟨((1127, 2530, -9614), (-9614,
    -2185, -1702), (-2530, 9430, 2185)), 4, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0002 : BasePool := (.node gPool8p73_pool73Part0000
    gPool8p73_pool73Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0003 : BasePool := (.leaf ⟨((9545, 230, -2990),
    (-1978, -7015, -6854), (-2254, 7130, -6647)), 2, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0004 : BasePool := (.leaf ⟨((585, 9870, 1530),
    (-7470, -585, 6630), (6630, -1530, 7335)), 0, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0005 : BasePool := (.node gPool8p73_pool73Part0003
    gPool8p73_pool73Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0006 : BasePool := (.node gPool8p73_pool73Part0002
    gPool8p73_pool73Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0007 : BasePool := (.leaf ⟨((-2745, 990,
    -9570), (9570, 1305, -2610), (990, -9870, -1305)), 0, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0008 : BasePool := (.leaf ⟨((1127, -9614,
    -2530), (-2530, 2185, -9430), (9614, 1702, -2185)), 3, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0009 : BasePool := (.node gPool8p73_pool73Part0007
    gPool8p73_pool73Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0010 : BasePool := (.leaf ⟨((9495,
    -1350, -2850), (150, 9225, -3870), (3150, 3630, 8775)), 0, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0011 : BasePool := (.leaf ⟨((-8505, -2790,
    4470), (3930, 2295, 8910), (-3510, 9330, -855)), 0, 0, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0012 : BasePool := (.node gPool8p73_pool73Part0010
    gPool8p73_pool73Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0013 : BasePool := (.node gPool8p73_pool73Part0009
    gPool8p73_pool73Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0014 : BasePool := (.node gPool8p73_pool73Part0006
    gPool8p73_pool73Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0015 : BasePool := (.leaf ⟨((9545, 2254, -1978), (2990,
    -6647, 6854), (230, -7130, -7015)), 3, 5, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0016 : BasePool := (.leaf ⟨((325,
    -6380, -7700), (-7700, -5075, 3880), (-6380, 5800, -5075)), 1, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0017 : BasePool := (.node gPool8p73_pool73Part0015
    gPool8p73_pool73Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0018 : BasePool := (.leaf ⟨((-5435, 8380, 580), (7580,
    4595,
    4640), (3620, 2960, -8845)), 1, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0019 : BasePool := (.leaf ⟨((7795,
    -4220, -4640), (-5020, -8635, -580), (-3760, 2780, -8845)), 1, 0, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0020 : BasePool := (.node gPool8p73_pool73Part0018
    gPool8p73_pool73Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0021 : BasePool := (.node gPool8p73_pool73Part0017
    gPool8p73_pool73Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0022 : BasePool := (.leaf ⟨((-365, 3620, -9320), (7780,
    -5755, -2540), (-6280, -7340, -2605)), 3, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0023 : BasePool := (.leaf ⟨((4165, 6020, -6820), (-1180,
    7795, 6160), (9020, -1760, 3955)), 4, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0024 : BasePool := (.node gPool8p73_pool73Part0022
    gPool8p73_pool73Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0025 : BasePool := (.leaf ⟨((-7435, 6280, 2320), (6520,
    6005, 4640), (1520, 4960, -8555)), 4, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0026 : BasePool := (.leaf ⟨((2439, 7602, 6030), (-2202,
    6489, -7290), (-9450, 450, 3255)), 0, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0027 : BasePool := (.node gPool8p73_pool73Part0025
    gPool8p73_pool73Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0028 : BasePool := (.node gPool8p73_pool73Part0024
    gPool8p73_pool73Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0029 : BasePool := (.node gPool8p73_pool73Part0021
    gPool8p73_pool73Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0030 : BasePool := (.node gPool8p73_pool73Part0014
    gPool8p73_pool73Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0031 : BasePool := (.leaf ⟨((5145, -1890, 8370), (-6534,
    5463, 5250), (-5562, -8166, 1575)),
    0, 1, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0032 : BasePool := (.leaf ⟨((2439, 6030, 7602), (-9450,
    3255, 450), (-2202, -7290, 6489)), 0, 2,
    13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0033 : BasePool := (.node gPool8p73_pool73Part0031
    gPool8p73_pool73Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0034 : BasePool := (.leaf ⟨((-3465, 6738, -6534), (-6330,
    3465, 6930), (6930, 6534, 3063)), 0,
    6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0035 : BasePool := (.leaf ⟨((-5625, -630, 8250), (-6630,
    -5625, -4950), (4950, -8250, 2745)), 0, 0, 6,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0036 : BasePool := (.node gPool8p73_pool73Part0034
    gPool8p73_pool73Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0037 : BasePool := (.node gPool8p73_pool73Part0033
    gPool8p73_pool73Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0038 : BasePool := (.leaf ⟨((5125, 5380, 6700), (6500,
    2675,
    -7120), (-5620, 8000, -2125)),
    1, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0039 : BasePool := (.leaf ⟨((2995, -1280, -9460), (-2320,
    -9715, 580), (-9260, 2020, -3205)), 2,
    0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0040 : BasePool := (.node gPool8p73_pool73Part0038
    gPool8p73_pool73Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0041 : BasePool := (.leaf ⟨((-5645, 5020, 6560), (-580,
    7685, -6380), (-8240, -3980, -4045)),
    2, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0042 : BasePool := (.leaf ⟨((-1165, -3280, -9380),
    (-8480,
    -4595, 2660), (-5180, 8260, -2245)), 2,
    0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0043 : BasePool := (.node gPool8p73_pool73Part0041
    gPool8p73_pool73Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0044 : BasePool := (.node gPool8p73_pool73Part0040
    gPool8p73_pool73Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0045 : BasePool := (.node gPool8p73_pool73Part0037
    gPool8p73_pool73Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0046 : BasePool := (.leaf ⟨((-4165, 8180, -3980), (2380,
    -3245, -9160),
    (-8780, -4760, -595)), 2, 0, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0047 : BasePool := (.leaf ⟨((325, 7700, -6380), (6380,
    -5075, -5800),
    (-7700, -3880, -5075)), 3, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0048 : BasePool := (.node gPool8p73_pool73Part0046
    gPool8p73_pool73Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0049 : BasePool := (.leaf ⟨((-955, 6460, 7580), (-1660,
    7405,
    -6520), (-9820, -1880, 365)), 3, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0050 : BasePool := (.leaf ⟨((-5755, -260, 8180), (-8060,
    -1555,
    -5720), (1420, -9880, 685)), 3, 0, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0051 : BasePool := (.node gPool8p73_pool73Part0049
    gPool8p73_pool73Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0052 : BasePool := (.node gPool8p73_pool73Part0048
    gPool8p73_pool73Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0053 : BasePool := (.leaf ⟨((-2995, -4820, -8240),
    (-1420, -8315, 5380), (-9440, 2780, 1805)), 4, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0054 : BasePool := (.leaf ⟨((-9845, -280, 1760), (280,
    9515, 3080), (-1760, 3080, -9355)), 4, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0055 : BasePool := (.node gPool8p73_pool73Part0053
    gPool8p73_pool73Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0056 : BasePool := (.leaf ⟨((-2995, -8240, -4820),
    (-9440, 1805, 2780), (-1420, 5380, -8315)), 4, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0057 : BasePool := (.leaf ⟨((-567, -9306, 3630), (6930,
    -2985, -6570), (7194, 2142, 6615)), 0, 1, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0058 : BasePool := (.node gPool8p73_pool73Part0056
    gPool8p73_pool73Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0059 : BasePool := (.node gPool8p73_pool73Part0055
    gPool8p73_pool73Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0060 : BasePool := (.node gPool8p73_pool73Part0052
    gPool8p73_pool73Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0061 : BasePool := (.node gPool8p73_pool73Part0045
    gPool8p73_pool73Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0062 : BasePool := (.node gPool8p73_pool73Part0030
    gPool8p73_pool73Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0063 : BasePool := (.leaf ⟨((585, -7470, -6630), (7146,
    4953, -4950), (6978, -4446, 5625)), 0, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0064 : BasePool := (.leaf ⟨((585, -6630, -7470), (6978,
    5625, -4446), (7146, -4950, 4953)), 0, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0065 : BasePool := (.node gPool8p73_pool73Part0063
    gPool8p73_pool73Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0066 : BasePool := (.leaf ⟨((8505, -3930, -3510), (1902,
    8505, -4914), (4914, 3510, 7977)), 0, 2, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0067 : BasePool := (.leaf ⟨((-2295, -7830, -5790), (8910,
    -4089, 1998), (-3930, -4698, 7911)), 0, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0068 : BasePool := (.node gPool8p73_pool73Part0066
    gPool8p73_pool73Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0069 : BasePool := (.node gPool8p73_pool73Part0065
    gPool8p73_pool73Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0070 : BasePool := (.leaf ⟨((-7305, 6570, -1890), (1890,
    4599, 8682), (6570, 5982, -4599)), 0, 5, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0071 : BasePool := (.leaf ⟨((-755, 5104, 8572), (1520,
    8555,
    -4960), (-9860, 928, -1421)), 1, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0072 : BasePool := (.node gPool8p73_pool73Part0070
    gPool8p73_pool73Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0073 : BasePool := (.leaf ⟨((-7315, 5624, -3868), (6520,
    7435, -1520), (2020, -3632, -9101)), 1, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0074 : BasePool := (.leaf ⟨((1285, 4756, -8708), (-4220,
    -7685, -4820), (-8980, 4292, 1019)), 1, 6, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0075 : BasePool := (.node gPool8p73_pool73Part0073
    gPool8p73_pool73Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0076 : BasePool := (.node gPool8p73_pool73Part0072
    gPool8p73_pool73Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0077 : BasePool := (.node gPool8p73_pool73Part0069
    gPool8p73_pool73Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0078 : BasePool := (.leaf ⟨((-1331, -1460, -9808),
    (-9908,
    595, 1256), (400, 9880, -1525)),
    2, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0079 : BasePool := (.leaf ⟨((8555, -2320, -4640), (-4880,
    -563, -8716), (1760, 9716, -1613)), 2,
    6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0080 : BasePool := (.node gPool8p73_pool73Part0078
    gPool8p73_pool73Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0081 : BasePool := (.leaf ⟨((4795, 5380, -6940), (-4820,
    -4997, -7204), (-7340, 6796, 197)),
    2, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0082 : BasePool := (.leaf ⟨((245, 6160, 7880), (9968,
    499,
    -700), (-824, 7868, -6125)), 3, 1, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0083 : BasePool := (.node gPool8p73_pool73Part0081
    gPool8p73_pool73Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0084 : BasePool := (.node gPool8p73_pool73Part0080
    gPool8p73_pool73Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0085 : BasePool := (.leaf ⟨((-1331, -9808, -1460), (400,
    -1525, 9880), (-9908, 1256, 595)),
    3, 1, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0086 : BasePool := (.leaf ⟨((-8851, 3832, 2660), (4040,
    3445, 8480), (2332, 8576, -4595)), 3, 1,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0087 : BasePool := (.node gPool8p73_pool73Part0085
    gPool8p73_pool73Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0088 : BasePool := (.leaf ⟨((-6989, 3248, -6380), (400,
    -8725, -4880), (-7148, -3664, 5965)), 3,
    1, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0089 : BasePool := (.leaf ⟨((-8429, -5380, 328), (5372,
    -8435, -304), (440, -80, 9995)), 3, 2, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0090 : BasePool := (.node gPool8p73_pool73Part0088
    gPool8p73_pool73Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0091 : BasePool := (.node gPool8p73_pool73Part0087
    gPool8p73_pool73Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0092 : BasePool := (.node gPool8p73_pool73Part0084
    gPool8p73_pool73Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0093 : BasePool := (.node gPool8p73_pool73Part0077
    gPool8p73_pool73Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0094 : BasePool := (.leaf ⟨((4795, -6940, 5380), (-7340,
    197, 6796), (-4820,
    -7204, -4997)), 3, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0095 : BasePool := (.leaf ⟨((2317, 5456, 8060), (-5456,
    -6133, 5720), (8060,
    -5720, 1555)), 4, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0096 : BasePool := (.node gPool8p73_pool73Part0094
    gPool8p73_pool73Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0097 : BasePool := (.leaf ⟨((-9043, 4276, -200), (76,
    -307,
    -10000), (-4280,
    -9040, 245)), 4, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0098 : BasePool := (.leaf ⟨((-5485, 2020, -8120), (7132,
    -3949, -5800), (-4376,
    -8968, 725)), 4, 1, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0099 : BasePool := (.node gPool8p73_pool73Part0097
    gPool8p73_pool73Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0100 : BasePool := (.node gPool8p73_pool73Part0096
    gPool8p73_pool73Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0101 : BasePool := (.leaf ⟨((1555, -6460, -7480), (2108,
    -7181,
    6640), (-9656, -2608, 245)), 4, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0102 : BasePool := (.leaf ⟨((-7685, -580, 6380), (172,
    -9979, -700),
    (6404, -428, 7675)), 4, 1, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0103 : BasePool := (.node gPool8p73_pool73Part0101
    gPool8p73_pool73Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0104 : BasePool := (.leaf ⟨((-5165, 5720, 6380), (8536,
    4085, 3248),
    (-748, 7120, -6989)), 4, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0105 : BasePool := (.leaf ⟨((-7685, 6380, -580), (-6404,
    -7675, 428), (-172,
    700, 9979)), 4, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0106 : BasePool := (.node gPool8p73_pool73Part0104
    gPool8p73_pool73Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0107 : BasePool := (.node gPool8p73_pool73Part0103
    gPool8p73_pool73Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0108 : BasePool := (.node gPool8p73_pool73Part0100
    gPool8p73_pool73Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0109 : BasePool := (.leaf ⟨((-9043, -200, 4276), (-4280,
    245,
    -9040), (76, -10000, -307)), 4, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0110 : BasePool := (.leaf ⟨((2317, 8060, 5456), (8060,
    1555,
    -5720),
    (-5456, 5720, -6133)), 4, 2, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0111 : BasePool := (.node gPool8p73_pool73Part0109
    gPool8p73_pool73Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0112 : BasePool := (.leaf ⟨((1397, 4360, 8896), (-7480,
    6355,
    -1940), (-6496, -6380, 4147)), 4, 2, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0113 : BasePool := (.leaf ⟨((4025, 322, 9154), (4370,
    -8855,
    -1610), (8050, 4646, -3703)), 4, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0114 : BasePool := (.node gPool8p73_pool73Part0112
    gPool8p73_pool73Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0115 : BasePool := (.node gPool8p73_pool73Part0111
    gPool8p73_pool73Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0116 : BasePool := (.leaf ⟨((-7305, 4122, -5454),
    (-2430, 5895, 7710), (6390, 6954, -3303)), 0, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0117 : BasePool := (.leaf ⟨((2295, 9654, -1278), (5790,
    -297, 8154), (7830, -2610, -5655)), 0, 5, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0118 : BasePool := (.node gPool8p73_pool73Part0116
    gPool8p73_pool73Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0119 : BasePool := (.leaf ⟨((5365, 3016, 7888), (4280,
    7085, -5620), (-7280, 6388, 2509)), 1, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0120 : BasePool := (.leaf ⟨((1805, 2780, -9440), (9820,
    -1133,
    1544), (-640, -9544, -2933)), 2, 6, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0121 : BasePool := (.node gPool8p73_pool73Part0119
    gPool8p73_pool73Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0122 : BasePool := (.node gPool8p73_pool73Part0118
    gPool8p73_pool73Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0123 : BasePool := (.node gPool8p73_pool73Part0115
    gPool8p73_pool73Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0124 : BasePool := (.node gPool8p73_pool73Part0108
    gPool8p73_pool73Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0125 : BasePool := (.node gPool8p73_pool73Part0093
    gPool8p73_pool73Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0126 : BasePool := (.node gPool8p73_pool73Part0062
    gPool8p73_pool73Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0127 : BasePool := (.leaf ⟨((245, -8120, 5840), (9800,
    1363,
    1484), (-2000, 5684, 7987)), 3, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0128 : BasePool := (.leaf ⟨((5555, 7948, 2464), (7540,
    -6061, 2552), (3520, 440, -9355)), 4, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0129 : BasePool := (.node gPool8p73_pool73Part0127
    gPool8p73_pool73Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0130 : BasePool := (.leaf ⟨((5995, 2624, 7568), (-5120,
    8525, 1100), (-6160, -4532, 6451)), 4, 6, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0131 : BasePool := (.leaf ⟨((-9005, -4360, 20), (-1240,
    2605, 9580), (-4180, 8620, -2885)), 4, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0132 : BasePool := (.node gPool8p73_pool73Part0130
    gPool8p73_pool73Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0133 : BasePool := (.node gPool8p73_pool73Part0129
    gPool8p73_pool73Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0134 : BasePool := (.leaf ⟨((-4887, 6534, 5790), (4050,
    7575, -5130), (-7734, -162, -6345)), 0, 1, 11,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0135 : BasePool := (.leaf ⟨((6201, 7470, 2418), (7830,
    -5655, -2610), (-582, 3510, -9351)), 0, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0136 : BasePool := (.node gPool8p73_pool73Part0134
    gPool8p73_pool73Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0137 : BasePool := (.leaf ⟨((-297, 7290, -6846), (8946,
    3255, 3078), (4470, -6030, -6615)), 0, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0138 : BasePool := (.leaf ⟨((-197, -6796, 7340), (-7204,
    -4997, -4820), (6940, -5380, -4795)), 4, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0139 : BasePool := (.node gPool8p73_pool73Part0137
    gPool8p73_pool73Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0140 : BasePool := (.node gPool8p73_pool73Part0136
    gPool8p73_pool73Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0141 : BasePool := (.node gPool8p73_pool73Part0133
    gPool8p73_pool73Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0142 : BasePool := (.leaf ⟨((-197, 7340, -6796), (6940,
    -4795, -5380), (-7204, -4820,
    -4997)), 4, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0143 : BasePool := (.leaf ⟨((-6931, 5800, 4292), (7192,
    5075, 4756), (580, 6380, -7685)),
    3, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0144 : BasePool := (.node gPool8p73_pool73Part0142
    gPool8p73_pool73Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0145 : BasePool := (.leaf ⟨((-5645, -8260, 80), (7748,
    -5261, 3520), (-2864, 2048, 9365)),
    4, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0146 : BasePool := (.leaf ⟨((6873, 6786, 2610), (-2610,
    5655, -7830), (-6786, 4698, 5655)), 0, 4, 3,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0147 : BasePool := (.node gPool8p73_pool73Part0145
    gPool8p73_pool73Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0148 : BasePool := (.node gPool8p73_pool73Part0144
    gPool8p73_pool73Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0149 : BasePool := (.leaf ⟨((-4147, 6496, -6380), (5104,
    -4147, -7540), (-7540, -6380,
    -1595)), 4, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0150 : BasePool := (.leaf ⟨((-6233, -4094, -6670),
    (-2530,
    -7015, 6670), (-7406, 5842,
    3335)), 2, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0151 : BasePool := (.node gPool8p73_pool73Part0149
    gPool8p73_pool73Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0152 : BasePool := (.leaf ⟨((7337, -6670, -1334), (3634,
    2185, 9062), (-5750, -7130,
    4025)), 2, 2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0153 : BasePool := (.leaf ⟨((7335, 6570, 1770), (4470,
    -6615, 6030), (5130, -3630, -7785)),
    0, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0154 : BasePool := (.node gPool8p73_pool73Part0152
    gPool8p73_pool73Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0155 : BasePool := (.node gPool8p73_pool73Part0151
    gPool8p73_pool73Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0156 : BasePool := (.node gPool8p73_pool73Part0148
    gPool8p73_pool73Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0157 : BasePool := (.node gPool8p73_pool73Part0141
    gPool8p73_pool73Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0158 : BasePool := (.leaf ⟨((-6647, -2254, -7130),
    (-2990,
    9545,
    -230), (6854, 1978, -7015)), 3, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0159 : BasePool := (.leaf ⟨((-5515, 5720, 6080), (680,
    -6955, 7160),
    (8320, 4360, 3445)), 1, 0, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0160 : BasePool := (.node gPool8p73_pool73Part0158
    gPool8p73_pool73Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0161 : BasePool := (.leaf ⟨((6085, -6020, 5180), (5180,
    7955, 3160),
    (-6020, 760, 7955)), 2, 0, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0162 : BasePool := (.leaf ⟨((5817, 6570, 4806), (-7506,
    6615, 42), (-3150,
    -3630, 8775)), 0, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0163 : BasePool := (.node gPool8p73_pool73Part0161
    gPool8p73_pool73Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0164 : BasePool := (.node gPool8p73_pool73Part0160
    gPool8p73_pool73Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0165 : BasePool := (.leaf ⟨((5145, 1890, 8370), (8370,
    -3255,
    -4410), (1890, 9270, -3255)), 0, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0166 : BasePool := (.leaf ⟨((-8075, 1120, -5800), (5600,
    -1675,
    -8120), (-1880, -9800, 725)), 2, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0167 : BasePool := (.node gPool8p73_pool73Part0165
    gPool8p73_pool73Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0168 : BasePool := (.leaf ⟨((-1235, 9880, 980), (8680,
    595,
    4940), (4820, 1460, -8645)), 2, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0169 : BasePool := (.leaf ⟨((-2995, 4820, -8240), (1420,
    -8315,
    -5380), (-9440, -2780, 1805)), 2, 0, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0170 : BasePool := (.node gPool8p73_pool73Part0168
    gPool8p73_pool73Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0171 : BasePool := (.node gPool8p73_pool73Part0167
    gPool8p73_pool73Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0172 : BasePool := (.node gPool8p73_pool73Part0164
    gPool8p73_pool73Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0173 : BasePool := (.leaf ⟨((8525, -620,
    -5200), (-1100, -9925, -620), (-5120, 1100, -8525)), 3, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0174 : BasePool := (.leaf ⟨((6201, 2418,
    -7470), (-582, -9351, -3510), (-7830, 2610, -5655)), 0, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0175 : BasePool := (.node gPool8p73_pool73Part0173
    gPool8p73_pool73Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0176 : BasePool := (.leaf ⟨((-8169,
    -5742, -630), (3258, -5481, 7710), (-4770, 6090, 6345)), 0, 1, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0177 : BasePool := (.leaf ⟨((4311, 1530,
    8898), (-5310, -7545, 3870), (7302, -6390, -2439)), 0, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0178 : BasePool := (.node gPool8p73_pool73Part0176
    gPool8p73_pool73Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0179 : BasePool := (.node gPool8p73_pool73Part0175
    gPool8p73_pool73Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0180 : BasePool := (.leaf ⟨((-2199, 7470, -6282), (-6570,
    -5895, -4710), (-7218, 3090, 6201)), 0, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0181 : BasePool := (.leaf ⟨((6201, -7470, 2418), (-7830,
    -5655, 2610), (-582, -3510, -9351)), 0, 2, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0182 : BasePool := (.node gPool8p73_pool73Part0180
    gPool8p73_pool73Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0183 : BasePool := (.leaf ⟨((9639, -1530, 2202), (-1890,
    -9705, 1530), (1902, -1890, -9639)), 0, 2, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0184 : BasePool := (.leaf ⟨((-4551, -8730, -1782), (8910,
    -4455, -930), (18, -2010, 9801)), 0, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0185 : BasePool := (.node gPool8p73_pool73Part0183
    gPool8p73_pool73Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0186 : BasePool := (.node gPool8p73_pool73Part0182
    gPool8p73_pool73Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0187 : BasePool := (.node gPool8p73_pool73Part0179
    gPool8p73_pool73Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0188 : BasePool := (.node gPool8p73_pool73Part0172
    gPool8p73_pool73Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0189 : BasePool := (.node gPool8p73_pool73Part0157
    gPool8p73_pool73Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0190 : BasePool := (.leaf ⟨((1257, 4374, -8910), (-8910,
    4455, 930), (4374,
    7818, 4455)), 0, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0191 : BasePool := (.leaf ⟨((7335, -4470, -5130), (6570,
    6615, 3630), (1770, -6030,
    7785)), 0, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0192 : BasePool := (.node gPool8p73_pool73Part0190
    gPool8p73_pool73Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0193 : BasePool := (.leaf ⟨((3115, 3880, -8680), (-1880,
    9205, 3440), (9320, 560,
    3595)), 2, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0194 : BasePool := (.leaf ⟨((5845, 1960, 7880), (4840,
    6955,
    -5320), (-6520, 6920, 3115)),
    2, 0, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0195 : BasePool := (.node gPool8p73_pool73Part0193
    gPool8p73_pool73Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0196 : BasePool := (.node gPool8p73_pool73Part0192
    gPool8p73_pool73Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0197 : BasePool := (.leaf ⟨((7405, 4040, -5380), (5240,
    1555, 8380), (4220, -9020,
    -965)), 4, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0198 : BasePool := (.leaf ⟨((6615, -6030, -4470), (7434,
    6087, 2790), (1038, -5166, 8505)),
    0, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0199 : BasePool := (.node gPool8p73_pool73Part0197
    gPool8p73_pool73Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0200 : BasePool := (.leaf ⟨((-5193, 8550, 174), (-1026,
    -825, 9918), (8490, 5130, 1305)),
    0, 3, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0201 : BasePool := (.leaf ⟨((3255, -1890, 9270), (1494,
    9783, 1470), (-9342, 906, 3465)), 0, 4, 8,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0202 : BasePool := (.node gPool8p73_pool73Part0200
    gPool8p73_pool73Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0203 : BasePool := (.node gPool8p73_pool73Part0199
    gPool8p73_pool73Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0204 : BasePool := (.node gPool8p73_pool73Part0196
    gPool8p73_pool73Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0205 : BasePool := (.leaf ⟨((7623, -2214, -6090), (-5310,
    3255, -7830), (3714, 9198,
    1305)), 0, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0206 : BasePool := (.leaf ⟨((-7113, -6966, -990), (-2610,
    1305, 9570), (-6534, 7062,
    -2745)), 0, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0207 : BasePool := (.node gPool8p73_pool73Part0205
    gPool8p73_pool73Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0208 : BasePool := (.leaf ⟨((-5193, 174, 8550), (8490,
    1305,
    5130), (-1026, 9918,
    -825)), 0, 4, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0209 : BasePool := (.leaf ⟨((6931, -4292, 5800), (4540,
    8845, 1120), (-5608, 1856, 8075)),
    1, 1, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0210 : BasePool := (.node gPool8p73_pool73Part0208
    gPool8p73_pool73Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0211 : BasePool := (.node gPool8p73_pool73Part0207
    gPool8p73_pool73Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0212 : BasePool := (.leaf ⟨((8315, -5380, -1420), (-2188,
    -5509, 8060), (-5116,
    -6388, -5755)), 1, 1, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0213 : BasePool := (.leaf ⟨((9227, -3664, -1240), (-2864,
    -8627, 4180), (-2600,
    -3500, -9005)), 1, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0214 : BasePool := (.node gPool8p73_pool73Part0212
    gPool8p73_pool73Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0215 : BasePool := (.leaf ⟨((4613, 5684, -6820), (1316,
    7163, 6860),
    (8780, -4060, 2555)), 1, 1, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0216 : BasePool := (.leaf ⟨((-7085, -4280, 5620), (-5288,
    8491, -200),
    (-4684, -3112, -8275)), 1, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0217 : BasePool := (.node gPool8p73_pool73Part0215
    gPool8p73_pool73Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0218 : BasePool := (.node gPool8p73_pool73Part0214
    gPool8p73_pool73Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0219 : BasePool := (.node gPool8p73_pool73Part0211
    gPool8p73_pool73Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0220 : BasePool := (.node gPool8p73_pool73Part0204
    gPool8p73_pool73Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0221 : BasePool := (.leaf ⟨((9227, -1240,
    -3664), (2600, 9005, 3500), (2864, -4180, 8627)), 1, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0222 : BasePool := (.leaf ⟨((-3563, 9040,
    -2384), (-6800, -755, 7300), (6416, 4220, 6413)), 1, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0223 : BasePool := (.node gPool8p73_pool73Part0221
    gPool8p73_pool73Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0224 : BasePool := (.leaf ⟨((-7571,
    -6500, -728), (-3172, 2675, 9104), (-5720, 7120, -4085)), 1, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0225 : BasePool := (.leaf ⟨((-1477,
    8780, -4564), (-2980, -4795, -8260), (-9436, 140, 3323)), 1, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0226 : BasePool := (.node gPool8p73_pool73Part0224
    gPool8p73_pool73Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0227 : BasePool := (.node gPool8p73_pool73Part0223
    gPool8p73_pool73Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0228 : BasePool := (.leaf ⟨((-8525, -5120, -1100), (2624,
    -5995, 7568), (-4532, 6160, 6451)), 1, 3, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0229 : BasePool := (.leaf ⟨((-6149, -620, -7868), (-7132,
    -3835, 5876), (-3380, 9220, 1915)), 1, 3, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0230 : BasePool := (.node gPool8p73_pool73Part0228
    gPool8p73_pool73Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0231 : BasePool := (.leaf ⟨((-8747, 1240, 4696), (-4280,
    2605, -8660), (-2296, -9580, -1747)), 1, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0232 : BasePool := (.leaf ⟨((-3341, 7588, -5600), (4060,
    -4205, -8120), (-8512, -4984, -1675)), 1, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0233 : BasePool := (.node gPool8p73_pool73Part0231
    gPool8p73_pool73Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0234 : BasePool := (.node gPool8p73_pool73Part0230
    gPool8p73_pool73Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0235 : BasePool := (.node gPool8p73_pool73Part0227
    gPool8p73_pool73Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0236 : BasePool := (.leaf ⟨((-8747, 4696, 1240), (-2296,
    -1747, -9580), (-4280, -8660,
    2605)), 1, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0237 : BasePool := (.leaf ⟨((-1477, -4564, 8780), (-9436,
    3323, 140), (-2980, -8260,
    -4795)), 1, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0238 : BasePool := (.node gPool8p73_pool73Part0236
    gPool8p73_pool73Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0239 : BasePool := (.leaf ⟨((-5555, -7340, 3920), (-6572,
    979, -7480), (5104,
    -6728, -5365)), 2, 1, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0240 : BasePool := (.leaf ⟨((4309, -6488, -6280), (3080,
    -5485, 7780), (-8488,
    -5284, -365)), 2, 1, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0241 : BasePool := (.node gPool8p73_pool73Part0239
    gPool8p73_pool73Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0242 : BasePool := (.node gPool8p73_pool73Part0238
    gPool8p73_pool73Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0243 : BasePool := (.leaf ⟨((-8749, -4360, -2132), (568,
    3445,
    -9376), (4820, -8320, -2765)), 2, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0244 : BasePool := (.leaf ⟨((-8077, 1760, -5636), (-1280,
    -9845,
    -1240), (-5764, -280, 8173)), 2, 2, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0245 : BasePool := (.node gPool8p73_pool73Part0243
    gPool8p73_pool73Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0246 : BasePool := (.leaf ⟨((-9019, -580, -4292), (1708,
    8635, -4756), (3980, -5020, -7685)), 2, 2, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0247 : BasePool := (.leaf ⟨((5125, -3380, -7900), (-5564,
    -8315, -52), (-6548, 4420, -6139)), 2, 2, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0248 : BasePool := (.node gPool8p73_pool73Part0246
    gPool8p73_pool73Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0249 : BasePool := (.node gPool8p73_pool73Part0245
    gPool8p73_pool73Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0250 : BasePool := (.node gPool8p73_pool73Part0242
    gPool8p73_pool73Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0251 : BasePool := (.node gPool8p73_pool73Part0235
    gPool8p73_pool73Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0252 : BasePool := (.node gPool8p73_pool73Part0220
    gPool8p73_pool73Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0253 : BasePool := (.node gPool8p73_pool73Part0189
    gPool8p73_pool73Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0254 : BasePool := (.node gPool8p73_pool73Part0126
    gPool8p73_pool73Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0255 : BasePool := (.leaf ⟨((-6971, 6700, -2572), (1828,
    5125, 8396), (6940, 5380, -4795)), 2, 3,
    1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0256 : BasePool := (.leaf ⟨((-8645, -2180, -4540), (5036,
    -3835, -7748), (-52, -8980, 4411)), 2, 3, 21,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0257 : BasePool := (.node gPool8p73_pool73Part0255
    gPool8p73_pool73Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0258 : BasePool := (.leaf ⟨((-8077, -5636, 1760), (-5764,
    8173, -280), (-1280, -1240, -9845)), 3, 1,
    6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0259 : BasePool := (.leaf ⟨((-8749, -2132, -4360), (4820,
    -2765, -8320), (568, -9376, 3445)), 3, 1, 12,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0260 : BasePool := (.node gPool8p73_pool73Part0258
    gPool8p73_pool73Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0261 : BasePool := (.node gPool8p73_pool73Part0257
    gPool8p73_pool73Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0262 : BasePool := (.leaf ⟨((9395, 2080, -2740), (-3424,
    4885, -8032), (-332, 8480, 5299)),
    3, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0263 : BasePool := (.leaf ⟨((-5555, 3920, -7340), (-5104,
    5365, 6728), (6572, 7480, -979)), 3, 2, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0264 : BasePool := (.node gPool8p73_pool73Part0262
    gPool8p73_pool73Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0265 : BasePool := (.leaf ⟨((-6355, -4820, -6040),
    (-7316,
    1235, 6712), (-2488, 8680, -4309)), 3, 2,
    8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0266 : BasePool := (.leaf ⟨((8045, -2660, -5320), (5852,
    1939, 7880), (-1064, -9448, 3115)), 3, 4, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0267 : BasePool := (.node gPool8p73_pool73Part0265
    gPool8p73_pool73Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0268 : BasePool := (.node gPool8p73_pool73Part0264
    gPool8p73_pool73Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0269 : BasePool := (.node gPool8p73_pool73Part0261
    gPool8p73_pool73Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0270 : BasePool := (.leaf ⟨((8275, 5300, -1880), (3532,
    -7501, -5600), (-4376, 3968,
    -8075)), 3, 4, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0271 : BasePool := (.leaf ⟨((-6971, -2572, 6700), (-6940,
    4795, -5380), (-1828, -8396,
    -5125)), 3, 4, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0272 : BasePool := (.node gPool8p73_pool73Part0270
    gPool8p73_pool73Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0273 : BasePool := (.leaf ⟨((-3829, -6128, 6920), (9040,
    -4045, 1420), (1928,
    6796, 7085)), 3, 4, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0274 : BasePool := (.leaf ⟨((8053, 3704, 4640), (3896,
    -9197, 580), (4480, 1340,
    -8845)), 4, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0275 : BasePool := (.node gPool8p73_pool73Part0273
    gPool8p73_pool73Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0276 : BasePool := (.node gPool8p73_pool73Part0272
    gPool8p73_pool73Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0277 : BasePool := (.leaf ⟨((2509, -6388, 7280), (-5620,
    -7085, -4280),
    (7888, -3016, -5365)), 4, 1, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0278 : BasePool := (.leaf ⟨((8635, -5020, -580), (308,
    1669,
    -9860), (5044,
    8492, 1595)), 4, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0279 : BasePool := (.node gPool8p73_pool73Part0277
    gPool8p73_pool73Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0280 : BasePool := (.leaf ⟨((7795, 2660, -5680), (-5788,
    6541, -4880), (2416,
    7088, 6635)), 4, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0281 : BasePool := (.leaf ⟨((5075, 5800, -6380), (7528,
    629,
    6560), (4204, -8128,
    -4045)), 4, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0282 : BasePool := (.node gPool8p73_pool73Part0280
    gPool8p73_pool73Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0283 : BasePool := (.node gPool8p73_pool73Part0279
    gPool8p73_pool73Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0284 : BasePool := (.node gPool8p73_pool73Part0276
    gPool8p73_pool73Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0285 : BasePool := (.node gPool8p73_pool73Part0269
    gPool8p73_pool73Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0286 : BasePool := (.leaf ⟨((5779, -1828, -7960), (-7900,
    -3725, -4880), (-2072, 9104, -3595)), 4, 1, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0287 : BasePool := (.leaf ⟨((-1229, 428, 9920), (-8620,
    4915, -1280), (-4928, -8704, -235)), 4, 1, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0288 : BasePool := (.node gPool8p73_pool73Part0286
    gPool8p73_pool73Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0289 : BasePool := (.leaf ⟨((5779, -7960, -1828),
    (-2072, -3595, 9104), (-7900, -4880, -3725)), 4, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0290 : BasePool := (.leaf ⟨((5075, -6380, 5800),
    (-4204, 4045, 8128), (-7528, -6560, -629)), 4, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0291 : BasePool := (.node gPool8p73_pool73Part0289
    gPool8p73_pool73Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0292 : BasePool := (.node gPool8p73_pool73Part0288
    gPool8p73_pool73Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0293 : BasePool := (.leaf ⟨((8635,
    -580, -5020), (5044, 1595, 8492), (308, -9860, 1669)), 4, 2, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0294 : BasePool := (.leaf ⟨((9979, -580,
    428), (-172, -7685, -6404), (700, 6380, -7675)), 4, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0295 : BasePool := (.node gPool8p73_pool73Part0293
    gPool8p73_pool73Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0296 : BasePool := (.leaf ⟨((-4907, 8120,
    3176), (8680, 4205, 2660), (824, 4060, -9107)), 4, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0297 : BasePool := (.leaf ⟨((595, 3980, -9160),
    (9076, -4045, -1168), (-4168, -8240, -3851)), 4, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0298 : BasePool := (.node gPool8p73_pool73Part0296
    gPool8p73_pool73Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0299 : BasePool := (.node gPool8p73_pool73Part0295
    gPool8p73_pool73Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0300 : BasePool := (.node gPool8p73_pool73Part0292
    gPool8p73_pool73Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0301 : BasePool := (.leaf ⟨((-8149, 5800, 232), (4168,
    6125,
    -6724), (-4040, -5380, -7405)), 4, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0302 : BasePool := (.leaf ⟨((-725, 8120, -5800), (8744,
    -2285, -4292), (-4808, -5380, -6931)), 4, 3, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0303 : BasePool := (.node gPool8p73_pool73Part0301
    gPool8p73_pool73Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0304 : BasePool := (.leaf ⟨((-9395, 3380, -640), (2764,
    8525, 4448), (2048, 4000, -8939)), 4, 3, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0305 : BasePool := (.leaf ⟨((-9395, -640, 3380), (-2048,
    8939, -4000), (-2764, -4448, -8525)), 4, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0306 : BasePool := (.node gPool8p73_pool73Part0304
    gPool8p73_pool73Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0307 : BasePool := (.node gPool8p73_pool73Part0303
    gPool8p73_pool73Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0308 : BasePool := (.leaf ⟨((-7867, -1844, -5900),
    (-3044,
    9467, 1100), (5380, 2660, -8005)), 4, 4, 13,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0309 : BasePool := (.leaf ⟨((-4907, 3176, 8120), (-824,
    9107, -4060), (-8680, -2660, -4205)), 4, 4, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0310 : BasePool := (.node gPool8p73_pool73Part0308
    gPool8p73_pool73Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0311 : BasePool := (.leaf ⟨((-7237, 1516, -6740), (6884,
    763, -7220), (-580, -9860, -1595)), 4, 4, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0312 : BasePool := (.leaf ⟨((8525, 5200, -620), (3952,
    -5611, 7280), (3436, -6448, -6835)), 4, 4, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0313 : BasePool := (.node gPool8p73_pool73Part0311
    gPool8p73_pool73Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0314 : BasePool := (.node gPool8p73_pool73Part0310
    gPool8p73_pool73Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0315 : BasePool := (.node gPool8p73_pool73Part0307
    gPool8p73_pool73Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0316 : BasePool := (.node gPool8p73_pool73Part0300
    gPool8p73_pool73Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0317 : BasePool := (.node gPool8p73_pool73Part0285
    gPool8p73_pool73Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0318 : BasePool := (.leaf ⟨((-4595, 2660, 8480), (2332,
    -8851, 4040), (8576,
    3832, 3445)), 4, 4, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0319 : BasePool := (.leaf ⟨((-1595, -9860, -580), (-7540,
    1595, -6380), (6380, -580,
    -7685)), 2, 0, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0320 : BasePool := (.node gPool8p73_pool73Part0318
    gPool8p73_pool73Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0321 : BasePool := (.leaf ⟨((3205, -3940, -8620), (-6140,
    -7795, 1280), (-7220,
    4880, -4915)), 4, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0322 : BasePool := (.leaf ⟨((-5755, -260, -8180), (-8060,
    -1555, 5720), (-1420,
    9880, 685)), 4, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0323 : BasePool := (.node gPool8p73_pool73Part0321
    gPool8p73_pool73Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0324 : BasePool := (.node gPool8p73_pool73Part0320
    gPool8p73_pool73Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0325 : BasePool := (.leaf ⟨((-499, -8932, -4480), (-2660,
    -4205,
    8680), (-9632, 1624, -2165)), 1, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0326 : BasePool := (.leaf ⟨((-8261, 5452, -1460), (-4220,
    -7685,
    -4820), (-3748, -3364, 8645)), 1, 1, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0327 : BasePool := (.node gPool8p73_pool73Part0325
    gPool8p73_pool73Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0328 : BasePool := (.leaf ⟨((-8261, -1460, 5452), (3748,
    -8645, 3364), (4220, 4820, 7685)), 1, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0329 : BasePool := (.leaf ⟨((-499, -4480, -8932), (9632,
    2165,
    -1624), (2660, -8680, 4205)), 1, 2, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0330 : BasePool := (.node gPool8p73_pool73Part0328
    gPool8p73_pool73Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0331 : BasePool := (.node gPool8p73_pool73Part0327
    gPool8p73_pool73Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0332 : BasePool := (.node gPool8p73_pool73Part0324
    gPool8p73_pool73Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0333 : BasePool := (.leaf ⟨((2821, 1628,
    -9460), (6380, -7685, 580), (-7172, -6196, -3205)), 4, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0334 : BasePool := (.leaf ⟨((2821, -9460,
    1628), (-7172, -3205, -6196), (6380, 580, -7685)), 4, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0335 : BasePool := (.node gPool8p73_pool73Part0333
    gPool8p73_pool73Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0336 : BasePool := (.leaf ⟨((-2797,
    -440, -9596), (200, -9995, 400), (-9604, -80, 2803)), 4, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0337 : BasePool := (.leaf ⟨((-7685, 580,
    6380), (6380, 1595, 7540), (-580, 9860, -1595)), 2, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0338 : BasePool := (.node gPool8p73_pool73Part0336
    gPool8p73_pool73Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0339 : BasePool := (.node gPool8p73_pool73Part0335
    gPool8p73_pool73Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0340 : BasePool := (.leaf ⟨((-4147,
    6496, 6380), (5104, -4147, 7540), (7540, 6380, -1595)), 3, 4, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0341 : BasePool := (.leaf ⟨((5497, 8050,
    2254), (2254, -4025, 8878), (8050, -4370, -4025)), 1, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0342 : BasePool := (.node gPool8p73_pool73Part0340
    gPool8p73_pool73Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0343 : BasePool := (.leaf ⟨((-5755,
    -4700, 6700), (7300, 755, 6800), (-3700, 8800, 2995)), 4, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0344 : BasePool := (.leaf ⟨((3445, -8320,
    -4360), (-6080, -5515, 5720), (-7160, 680, -6955)), 4, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0345 : BasePool := (.node gPool8p73_pool73Part0343
    gPool8p73_pool73Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0346 : BasePool := (.node gPool8p73_pool73Part0342
    gPool8p73_pool73Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0347 : BasePool := (.node gPool8p73_pool73Part0339
    gPool8p73_pool73Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0348 : BasePool := (.node gPool8p73_pool73Part0332
    gPool8p73_pool73Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0349 : BasePool := (.leaf ⟨((-9325, -1880, 3100), (-200,
    -8275, -5620), (3620, -5300, 7675)), 4, 0, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0350 : BasePool := (.leaf ⟨((-585, -9870, 1530), (-9786,
    873, 1890), (-1998, -1386, -9705)), 0, 4, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0351 : BasePool := (.node gPool8p73_pool73Part0349
    gPool8p73_pool73Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0352 : BasePool := (.leaf ⟨((-5125, 3380, -7900), (1900,
    -8525, -4880), (-8380, -4000, 3725)), 1, 0, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0353 : BasePool := (.leaf ⟨((-5125, -7900, 3380), (-8380,
    3725, -4000), (1900, -4880, -8525)), 1, 0, 24,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0354 : BasePool := (.node gPool8p73_pool73Part0352
    gPool8p73_pool73Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0355 : BasePool := (.node gPool8p73_pool73Part0351
    gPool8p73_pool73Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0356 : BasePool := (.leaf ⟨((-9303, 450, -3654), (3546,
    -1575, -9222), (-990, -9870, 1305)),
    0, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0357 : BasePool := (.leaf ⟨((-1959, -3510, -9162),
    (-9810,
    855, 1770), (162, 9330, -3609)), 0, 2, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0358 : BasePool := (.node gPool8p73_pool73Part0356
    gPool8p73_pool73Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0359 : BasePool := (.leaf ⟨((2745, -9570, 990), (7062,
    1305,
    -6966), (6534, 2610, 7113)), 0, 3, 3,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0360 : BasePool := (.leaf ⟨((-6201, -7830, -582), (-7470,
    5655, 3510), (-2418, 2610, -9351)), 0, 3, 13,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0361 : BasePool := (.node gPool8p73_pool73Part0359
    gPool8p73_pool73Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0362 : BasePool := (.node gPool8p73_pool73Part0358
    gPool8p73_pool73Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0363 : BasePool := (.node gPool8p73_pool73Part0355
    gPool8p73_pool73Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0364 : BasePool := (.leaf ⟨((-5625, -8250, -630), (8274,
    -5607, -450), (18, -774,
    9975)), 0, 4, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0365 : BasePool := (.leaf ⟨((-6201, -582, -7830), (-2418,
    -9351, 2610), (-7470, 3510,
    5655)), 0, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0366 : BasePool := (.node gPool8p73_pool73Part0364
    gPool8p73_pool73Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0367 : BasePool := (.leaf ⟨((9975, -450, -630), (-234,
    -9513, 3090), (-738, -3066,
    -9495)), 0, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0368 : BasePool := (.leaf ⟨((-461, -4640, -8852), (-2848,
    8555, -4336), (9580, 2320,
    -1715)), 1, 3, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0369 : BasePool := (.node gPool8p73_pool73Part0367
    gPool8p73_pool73Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0370 : BasePool := (.node gPool8p73_pool73Part0366
    gPool8p73_pool73Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0371 : BasePool := (.leaf ⟨((-461, -8852, -4640), (9580,
    -1715, 2320),
    (-2848, -4336, 8555)), 1, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0372 : BasePool := (.leaf ⟨((-5515, -8320, -680), (-928,
    1421, -9860), (8296,
    -5372, -1555)), 2, 1, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0373 : BasePool := (.node gPool8p73_pool73Part0371
    gPool8p73_pool73Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0374 : BasePool := (.leaf ⟨((-4019, -1492, 9040), (8660,
    2605, 4280),
    (-2992, 9544, 245)), 3, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0375 : BasePool := (.leaf ⟨((-4595, 2660, -8480), (2332,
    -8851, -4040),
    (-8576, -3832, 3445)), 3, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0376 : BasePool := (.node gPool8p73_pool73Part0374
    gPool8p73_pool73Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0377 : BasePool := (.node gPool8p73_pool73Part0373
    gPool8p73_pool73Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0378 : BasePool := (.node gPool8p73_pool73Part0370
    gPool8p73_pool73Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0379 : BasePool := (.node gPool8p73_pool73Part0363
    gPool8p73_pool73Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0380 : BasePool := (.node gPool8p73_pool73Part0348
    gPool8p73_pool73Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0381 : BasePool := (.node gPool8p73_pool73Part0317
    gPool8p73_pool73Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0382 : BasePool := (.leaf ⟨((-2165, -8680, 4480), (8792,
    -3731, -2980), (4256, 3292, 8435)), 3, 4, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0383 : BasePool := (.leaf ⟨((7885, 6080, 980), (-5312,
    5909,
    6080), (3116, -5312, 7885)), 4, 1, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0384 : BasePool := (.node gPool8p73_pool73Part0382
    gPool8p73_pool73Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0385 : BasePool := (.leaf ⟨((-6035, -7720, -2020),
    (-2264,
    4085, -8848), (7652, -4880, -4211)), 4, 3, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0386 : BasePool := (.leaf ⟨((3277, 9164, -2320), (-2764,
    3277, 9040), (9040, -2320, 3605)), 4, 4, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0387 : BasePool := (.node gPool8p73_pool73Part0385
    gPool8p73_pool73Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0388 : BasePool := (.node gPool8p73_pool73Part0384
    gPool8p73_pool73Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0389 : BasePool := (.leaf ⟨((-3335, 6670, 6670), (-7406,
    -6233, 2530), (5842, -4094, 7015)), 1, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0390 : BasePool := (.leaf ⟨((1305, 7830, 6090), (4158,
    5145,
    -7506), (-9006, 3510, -2583)), 0, 2, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0391 : BasePool := (.node gPool8p73_pool73Part0389
    gPool8p73_pool73Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0392 : BasePool := (.leaf ⟨((811, 9640, -2552), (-5048,
    2605, 8236), (8600, 620, 5075)), 1, 2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0393 : BasePool := (.leaf ⟨((307, -9260, 3776), (-6700,
    -2995, -6800), (7424, -2320, -6293)), 2, 2, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0394 : BasePool := (.node gPool8p73_pool73Part0392
    gPool8p73_pool73Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0395 : BasePool := (.node gPool8p73_pool73Part0391
    gPool8p73_pool73Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0396 : BasePool := (.node gPool8p73_pool73Part0388
    gPool8p73_pool73Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0397 : BasePool := (.leaf ⟨((4795, -6940, 5380), (-2572,
    -6971, -6700), (8396, 1828, -5125)), 3, 1,
    15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0398 : BasePool := (.leaf ⟨((8635, 2780, -4220), (-4364,
    8315, -3452), (2548, 4820, 8389)), 3, 2, 19,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0399 : BasePool := (.node gPool8p73_pool73Part0397
    gPool8p73_pool73Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0400 : BasePool := (.leaf ⟨((-2299, -9332, -2780),
    (-9020,
    965, 4220), (-3668, 3476, -8635)), 4, 1,
    20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0401 : BasePool := (.leaf ⟨((-9595, 2380, 1540), (-2716,
    -9275, -2588), (812, -2900, 9541)), 4, 2, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0402 : BasePool := (.node gPool8p73_pool73Part0400
    gPool8p73_pool73Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0403 : BasePool := (.node gPool8p73_pool73Part0399
    gPool8p73_pool73Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0404 : BasePool := (.leaf ⟨((-1165, 9820, -1520), (-8284,
    -1805, -5312), (-5488, 640, 8341)),
    4, 2, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0405 : BasePool := (.leaf ⟨((-83, -4840, 8756), (-7480,
    5845, 3160), (-6644, -6520, -3667)), 4, 2,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0406 : BasePool := (.node gPool8p73_pool73Part0404
    gPool8p73_pool73Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0407 : BasePool := (.leaf ⟨((2185, -6670, 7130), (3634,
    7337, 5750), (-9062, 1334, 4025)), 4, 1,
    0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0408 : BasePool := (.leaf ⟨((8775, -2850, -3870), (4794,
    4617, 7470), (-342, -8406, 5415)), 0, 1, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0409 : BasePool := (.node gPool8p73_pool73Part0407
    gPool8p73_pool73Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0410 : BasePool := (.node gPool8p73_pool73Part0406
    gPool8p73_pool73Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0411 : BasePool := (.node gPool8p73_pool73Part0403
    gPool8p73_pool73Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0412 : BasePool := (.node gPool8p73_pool73Part0396
    gPool8p73_pool73Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0413 : BasePool := (.leaf ⟨((-3225, -9450, 630), (6174,
    -1593, 7710),
    (-7182, 2874, 6345)), 0, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0414 : BasePool := (.leaf ⟨((1305, 6090, 7830), (9006,
    2583,
    -3510), (-4158,
    7506, -5145)), 0, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0415 : BasePool := (.node gPool8p73_pool73Part0413
    gPool8p73_pool73Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0416 : BasePool := (.leaf ⟨((8635, -4220, 2780), (-2548,
    -8389, -4820),
    (4364, 3452, -8315)), 2, 1, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0417 : BasePool := (.leaf ⟨((1477, 836, -9860), (-7564,
    6523, -580), (6380,
    7540, 1595)), 3, 1, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0418 : BasePool := (.node gPool8p73_pool73Part0416
    gPool8p73_pool73Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0419 : BasePool := (.node gPool8p73_pool73Part0415
    gPool8p73_pool73Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0420 : BasePool := (.leaf ⟨((2605, 6740, 6920), (1772,
    -7379, 6520),
    (9496, -472, -3115)), 4, 1, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0421 : BasePool := (.leaf ⟨((-83, 8756, -4840), (-6644,
    -3667, -6520),
    (-7480, 3160, 5845)), 4, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0422 : BasePool := (.node gPool8p73_pool73Part0420
    gPool8p73_pool73Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0423 : BasePool := (.leaf ⟨((-9595, 1540, 2380), (812,
    9541,
    -2900),
    (-2716, -2588, -9275)), 4, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0424 : BasePool := (.leaf ⟨((-1165, -1520, 9820), (-5488,
    8341, 640),
    (-8284, -5312, -1805)), 4, 1, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0425 : BasePool := (.node gPool8p73_pool73Part0423
    gPool8p73_pool73Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0426 : BasePool := (.node gPool8p73_pool73Part0422
    gPool8p73_pool73Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0427 : BasePool := (.node gPool8p73_pool73Part0419
    gPool8p73_pool73Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0428 : BasePool := (.leaf ⟨((6293, 2320, 7424),
    (-2320, -8555, 4640), (7424, -4640, -4843)), 3, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0429 : BasePool := (.leaf ⟨((-7163, -4060, -5684),
    (4060, 4205, -8120), (5684, -8120, -1363)), 3, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0430 : BasePool := (.node gPool8p73_pool73Part0428
    gPool8p73_pool73Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0431 : BasePool := (.leaf ⟨((-9205, -3160,
    -2320), (-40, -5845, 8120), (-3920, 7480, 5365)), 1, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0432 : BasePool := (.leaf ⟨((7435, -1520, -6520),
    (2320, -8555, 4640), (-6280, -4960, -6005)), 2, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0433 : BasePool := (.node gPool8p73_pool73Part0431
    gPool8p73_pool73Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0434 : BasePool := (.node gPool8p73_pool73Part0430
    gPool8p73_pool73Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0435 : BasePool := (.leaf ⟨((2605,
    6920, 6740), (-4280, 7085, -5620), (-8660, -1420, 4805)), 4, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0436 : BasePool := (.leaf ⟨((6345, 4770,
    6090), (630, -8169, 5742), (7710, -3258, -5481)), 0, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0437 : BasePool := (.node gPool8p73_pool73Part0435
    gPool8p73_pool73Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0438 : BasePool := (.leaf ⟨((-9705, 1890,
    1530), (1530, 9639, -2202), (-1890, -1902, -9639)), 0, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0439 : BasePool := (.leaf ⟨((-9495, -3066,
    738), (-3090, 9513, -234), (-630, -450, -9975)), 0, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0440 : BasePool := (.node gPool8p73_pool73Part0438
    gPool8p73_pool73Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0441 : BasePool := (.node gPool8p73_pool73Part0437
    gPool8p73_pool73Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0442 : BasePool := (.node gPool8p73_pool73Part0434
    gPool8p73_pool73Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0443 : BasePool := (.node gPool8p73_pool73Part0427
    gPool8p73_pool73Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0444 : BasePool := (.node gPool8p73_pool73Part0412
    gPool8p73_pool73Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0445 : BasePool := (.leaf ⟨((-9715, 580, -2320), (-2020,
    3205, 9260), (1280, 9460, -2995)), 3, 0,
    19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0446 : BasePool := (.leaf ⟨((7885, -5680, -2380), (6080,
    7795, 1540), (980, -2660, 9595)), 4, 0, 21,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0447 : BasePool := (.node gPool8p73_pool73Part0445
    gPool8p73_pool73Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0448 : BasePool := (.leaf ⟨((-8631, 1470, 4842), (-150,
    9495, -3150), (-5058, -2790, -8169)), 0, 2,
    1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0449 : BasePool := (.leaf ⟨((1305, -7830, 6090), (-4158,
    5145, 7506), (-9006, -3510, -2583)), 0, 2, 21,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0450 : BasePool := (.node gPool8p73_pool73Part0448
    gPool8p73_pool73Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0451 : BasePool := (.node gPool8p73_pool73Part0447
    gPool8p73_pool73Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0452 : BasePool := (.leaf ⟨((-855, 7302, -6786), (9570,
    -1305, -2610), (-2790, -6714,
    -6873)), 0, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0453 : BasePool := (.leaf ⟨((-5895, 2682, -7626), (-7470,
    -5415, 3870), (-3090, 7974,
    5193)), 0, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0454 : BasePool := (.node gPool8p73_pool73Part0452
    gPool8p73_pool73Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0455 : BasePool := (.leaf ⟨((-5387, 4984, -6800), (1784,
    -7213, -6700), (-8240,
    -4820, 2995)), 1, 1, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0456 : BasePool := (.leaf ⟨((2125, -1088, -9716), (8000,
    5909, 1088), (5620, -8000,
    2125)), 1, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0457 : BasePool := (.node gPool8p73_pool73Part0455
    gPool8p73_pool73Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0458 : BasePool := (.node gPool8p73_pool73Part0454
    gPool8p73_pool73Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0459 : BasePool := (.node gPool8p73_pool73Part0451
    gPool8p73_pool73Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0460 : BasePool := (.leaf ⟨((-3725, -4304, -8228), (4880,
    6635,
    -5680), (7900, -6128, -371)), 1, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0461 : BasePool := (.leaf ⟨((-4205, 8932, 1624), (8540,
    4499,
    -2632), (-3080, 280, -9515)), 1, 6, 19, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0462 : BasePool := (.node gPool8p73_pool73Part0460
    gPool8p73_pool73Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0463 : BasePool := (.leaf ⟨((-7795, 4220, 4640), (6020,
    2957, 7424), (1760, 8576, -4843)), 1, 6, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0464 : BasePool := (.leaf ⟨((4019, 8660, 2992), (1492,
    2605,
    -9544), (-9040, 4280, -245)), 2, 2, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0465 : BasePool := (.node gPool8p73_pool73Part0463
    gPool8p73_pool73Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0466 : BasePool := (.node gPool8p73_pool73Part0462
    gPool8p73_pool73Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0467 : BasePool := (.leaf ⟨((965, 9932, 724), (-4220,
    -251, 9068), (9020, -1180, 4165)), 2, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0468 : BasePool := (.leaf ⟨((-755, -1760, -9820), (-8800,
    4757,
    -176), (4700, 8624, -1907)), 2, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0469 : BasePool := (.node gPool8p73_pool73Part0467
    gPool8p73_pool73Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0470 : BasePool := (.leaf ⟨((-6635, -7120, 2320), (496,
    2675,
    9628), (-7472, 6500, -1421)), 3, 2, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0471 : BasePool := (.leaf ⟨((-301, -9368, -3500), (-5320,
    3115,
    -7880), (8468, 1624, -5075)), 4, 1, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0472 : BasePool := (.node gPool8p73_pool73Part0470
    gPool8p73_pool73Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0473 : BasePool := (.node gPool8p73_pool73Part0469
    gPool8p73_pool73Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0474 : BasePool := (.node gPool8p73_pool73Part0466
    gPool8p73_pool73Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0475 : BasePool := (.node gPool8p73_pool73Part0459
    gPool8p73_pool73Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0476 : BasePool := (.leaf ⟨((1069,
    -9940, 392), (1708, -205, -9856), (9800, 1120, 1675)), 4, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0477 : BasePool := (.leaf ⟨((-4717, 5020,
    -7256), (-1180, 7795, 6160), (8744, 3760, -3083)), 4, 2, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0478 : BasePool := (.node gPool8p73_pool73Part0476
    gPool8p73_pool73Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0479 : BasePool := (.leaf ⟨((9005, 2632,
    -3476), (1240, 6101, 7832), (4180, -7480, 5165)), 4, 6, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0480 : BasePool := (.leaf ⟨((8645, -1724, 4732),
    (-980, 8645, 4940), (-4940, -4732, 7301)), 4, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0481 : BasePool := (.node gPool8p73_pool73Part0479
    gPool8p73_pool73Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0482 : BasePool := (.node gPool8p73_pool73Part0478
    gPool8p73_pool73Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0483 : BasePool := (.leaf ⟨((-6005, 200,
    8000), (-6520, 5677, -5036), (-4640, -8236, -3277)), 4, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0484 : BasePool := (.leaf ⟨((395, -6944,
    7192), (9920, 1165, 580), (-1240, 7108, 6931)), 4, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0485 : BasePool := (.node gPool8p73_pool73Part0483
    gPool8p73_pool73Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0486 : BasePool := (.leaf ⟨((-9395, 2540,
    -2320), (20, -6707, -7424), (-3440, -6976, 6293)), 4, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0487 : BasePool := (.leaf ⟨((9355, -1408,
    -3256), (-1760, 6131, -7708), (3080, 7780, 5485)), 4, 6, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0488 : BasePool := (.node gPool8p73_pool73Part0486
    gPool8p73_pool73Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0489 : BasePool := (.node gPool8p73_pool73Part0485
    gPool8p73_pool73Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0490 : BasePool := (.node gPool8p73_pool73Part0482
    gPool8p73_pool73Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0491 : BasePool := (.leaf ⟨((-9845, -1768, 224), (1240,
    -7699, -6268), (1280, -6140, 7795)), 4, 6, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0492 : BasePool := (.leaf ⟨((-755, -7300, 6800), (-4220,
    6413, 6416), (-9040, -2384, -3563)), 4, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0493 : BasePool := (.node gPool8p73_pool73Part0491
    gPool8p73_pool73Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0494 : BasePool := (.leaf ⟨((1235, 4052, 9064), (-980,
    9139,
    -3952), (-9880, -400, 1525)), 2, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0495 : BasePool := (.leaf ⟨((-557, -8980, -4376), (-7340,
    -2605, 6280), (-6776, 3560, -6443)), 3, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0496 : BasePool := (.node gPool8p73_pool73Part0494
    gPool8p73_pool73Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0497 : BasePool := (.node gPool8p73_pool73Part0493
    gPool8p73_pool73Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0498 : BasePool := (.leaf ⟨((5075, -8236, -2552), (-6380,
    -1595, -7540), (5800, 5452, -6061)), 2,
    6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0499 : BasePool := (.leaf ⟨((2185, -9706, 1058), (-9430,
    -1817, 2806), (-2530, -1610, -9545)), 4, 6, 0,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0500 : BasePool := (.node gPool8p73_pool73Part0498
    gPool8p73_pool73Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0501 : BasePool := (.leaf ⟨((-1305, -7830, 6090), (990,
    6009, 7938), (-9870, 1638, -9)), 0, 6, 20,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0502 : BasePool := (.leaf ⟨((-955, 7220, -6860), (7580,
    4997, 4204), (6460, -4796, -5947)), 2, 6, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0503 : BasePool := (.node gPool8p73_pool73Part0501
    gPool8p73_pool73Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0504 : BasePool := (.node gPool8p73_pool73Part0500
    gPool8p73_pool73Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0505 : BasePool := (.node gPool8p73_pool73Part0497
    gPool8p73_pool73Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0506 : BasePool := (.node gPool8p73_pool73Part0490
    gPool8p73_pool73Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0507 : BasePool := (.node gPool8p73_pool73Part0475
    gPool8p73_pool73Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0508 : BasePool := (.node gPool8p73_pool73Part0444
    gPool8p73_pool73Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0509 : BasePool := (.node gPool8p73_pool73Part0381
    gPool8p73_pool73Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p73_pool73Part0510 : BasePool := (.node gPool8p73_pool73Part0254
    gPool8p73_pool73Part0509)

/-- Generated certificate root. -/
noncomputable def pool73 : BasePool := gPool8p73_pool73Part0510

theorem pool73_ok : poolValid 23 29 dirs23 dirs29 pool73 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
