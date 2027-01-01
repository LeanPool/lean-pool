/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p72 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool72` for the quad geo pool8p72 case. -/
noncomputable abbrev gPool8p72_pool72_part_0000 : BasePool := (.leaf ⟨((-4455, 4602, 7686), (-3630,
    -8775, 3150), (8190, -1386, 5577)), 0, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0001 : BasePool := (.leaf ⟨((-2745, 8910, 3630), (-4950,
    1929,
    -8478), (-8250, -4122, 3879)), 0, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0002 : BasePool := (.node gPool8p72_pool72_part_0000
    gPool8p72_pool72_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0003 : BasePool := (.leaf ⟨((5415, -1386, -8298), (-4770,
    7623, -4386), (6930, 6330, 3465)), 0, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0004 : BasePool := (.leaf ⟨((2745, -4950, -8250), (-8910,
    1929,
    -4122), (3630, 8478, -3879)), 0, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0005 : BasePool := (.node gPool8p72_pool72_part_0003
    gPool8p72_pool72_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0006 : BasePool := (.node gPool8p72_pool72_part_0002
    gPool8p72_pool72_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0007 : BasePool := (.leaf ⟨((-6345, 2010, 7470),
    (5790, 7641, 2862), (-5130, 6138, -6009)), 0, 6, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0008 : BasePool := (.leaf ⟨((-8775, -1386, -4602),
    (3150, 5577, -7686), (3630, -8190, -4455)), 0, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0009 : BasePool := (.node gPool8p72_pool72_part_0007
    gPool8p72_pool72_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0010 : BasePool := (.leaf ⟨((-585, 6978, 7146),
    (6630, 5625, -4950), (-7470, 4446, -4953)), 0, 6, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0011 : BasePool := (.leaf ⟨((-3225, 630, 9450), (-7182,
    6345, -2874), (-6174, -7710, -1593)), 0, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0012 : BasePool := (.node gPool8p72_pool72_part_0010
    gPool8p72_pool72_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0013 : BasePool := (.node gPool8p72_pool72_part_0009
    gPool8p72_pool72_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0014 : BasePool := (.node gPool8p72_pool72_part_0006
    gPool8p72_pool72_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0015 : BasePool := (.leaf ⟨((2169,
    -9342, -2850), (-9558, -2631, 1350), (-2010, 2430, -9495)), 0, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0016 : BasePool := (.leaf ⟨((9495,
    2790, 1470), (-1026, 7143, -6930), (-2982, 6426, 7065)), 0, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0017 : BasePool := (.node gPool8p72_pool72_part_0015
    gPool8p72_pool72_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0018 : BasePool := (.leaf ⟨((9495,
    2850, 1350), (-2010, 2169, 9558), (2430, -9342, 2631)), 0, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0019 : BasePool := (.leaf ⟨((-1861, 4652,
    8660), (9820, 1285, 1420), (-452, 8764, -4805)), 1, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0020 : BasePool := (.node gPool8p72_pool72_part_0018
    gPool8p72_pool72_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0021 : BasePool := (.node gPool8p72_pool72_part_0017
    gPool8p72_pool72_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0022 : BasePool := (.leaf ⟨((9325,
    -200, -3620), (-1352, -9461, -2960), (-3364, 3248, -8845)), 1, 1, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0023 : BasePool := (.leaf ⟨((1901,
    -232, -9820), (-9800, -725, -1880), (-668, 9976, -365)), 1, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0024 : BasePool := (.node gPool8p72_pool72_part_0022
    gPool8p72_pool72_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0025 : BasePool := (.leaf ⟨((6349,
    -2768, -7220), (-80, -9365, 3520), (-7732, -2176, -5965)), 1, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0026 : BasePool := (.leaf ⟨((-8909,
    -2912, -3500), (-4480, 4235, 7880), (-812, 8584, -5075)), 1, 1, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0027 : BasePool := (.node gPool8p72_pool72_part_0025
    gPool8p72_pool72_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0028 : BasePool := (.node gPool8p72_pool72_part_0024
    gPool8p72_pool72_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0029 : BasePool := (.node gPool8p72_pool72_part_0021
    gPool8p72_pool72_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0030 : BasePool := (.node gPool8p72_pool72_part_0014
    gPool8p72_pool72_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0031 : BasePool := (.leaf ⟨((4795, -140, -8780), (-548,
    -9989, -140), (-8764, 548, -4795)), 1, 1,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0032 : BasePool := (.leaf ⟨((-197, 7204, 6940), (-6796,
    4997, -5380), (-7340, -4820, 4795)), 1, 1, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0033 : BasePool := (.node gPool8p72_pool72_part_0031
    gPool8p72_pool72_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0034 : BasePool := (.leaf ⟨((6931, -4292, 5800), (-5380,
    2285, 8120), (-4808, -8744, -725)), 1, 1,
    13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0035 : BasePool := (.leaf ⟨((8747, 2696, 4040), (3304,
    2797,
    -9020), (-3560, 9220, 1555)), 1, 1, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0036 : BasePool := (.node gPool8p72_pool72_part_0034
    gPool8p72_pool72_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0037 : BasePool := (.node gPool8p72_pool72_part_0033
    gPool8p72_pool72_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0038 : BasePool := (.leaf ⟨((-9979, -172, -700), (580,
    -7685, -6380), (-428, -6404, 7675)),
    1, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0039 : BasePool := (.leaf ⟨((3731, -3292, -8680), (2980,
    -8435, 4480), (-8792, -4256, -2165)), 1,
    1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0040 : BasePool := (.node gPool8p72_pool72_part_0038
    gPool8p72_pool72_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0041 : BasePool := (.leaf ⟨((9139, 3952, -980), (-400,
    -1525, -9880), (-4052, 9064, -1235)),
    1, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0042 : BasePool := (.leaf ⟨((-7493, -6524, 1180), (6124,
    -7493, -2540), (2540, -1180, 9605)), 1,
    1, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0043 : BasePool := (.node gPool8p72_pool72_part_0041
    gPool8p72_pool72_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0044 : BasePool := (.node gPool8p72_pool72_part_0040
    gPool8p72_pool72_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0045 : BasePool := (.node gPool8p72_pool72_part_0037
    gPool8p72_pool72_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0046 : BasePool := (.leaf ⟨((-8309, 4288, -3560), (1760,
    -4045, -8980),
    (-5288, -8084, 2605)), 1, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0047 : BasePool := (.leaf ⟨((-7675, 6380, -700), (2204,
    1595, -9628),
    (-6028, -7540, -2629)), 1, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0048 : BasePool := (.node gPool8p72_pool72_part_0046
    gPool8p72_pool72_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0049 : BasePool := (.leaf ⟨((1669, -9860, -308), (-8492,
    -1595,
    5044), (-5020, -580, -8635)), 1, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0050 : BasePool := (.leaf ⟨((8747, 4040, 2696), (3560,
    -1555, -9220),
    (-3304, 9020, -2797)), 1, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0051 : BasePool := (.node gPool8p72_pool72_part_0049
    gPool8p72_pool72_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0052 : BasePool := (.node gPool8p72_pool72_part_0048
    gPool8p72_pool72_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0053 : BasePool := (.leaf ⟨((-9979, -700, -172), (428,
    -7675, 6404), (-580, 6380, 7685)), 1, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0054 : BasePool := (.leaf ⟨((-197, 6940, 7204), (7340,
    -4795,
    4820), (6796, 5380, -4997)), 1, 2, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0055 : BasePool := (.node gPool8p72_pool72_part_0053
    gPool8p72_pool72_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0056 : BasePool := (.leaf ⟨((-8909, -3500, -2912), (812,
    5075, -8584), (4480, -7880, -4235)), 1, 2, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0057 : BasePool := (.leaf ⟨((5645, -4480, -6940), (6656,
    7445, 608), (4892, -4960, 7181)), 1, 2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0058 : BasePool := (.node gPool8p72_pool72_part_0056
    gPool8p72_pool72_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0059 : BasePool := (.node gPool8p72_pool72_part_0055
    gPool8p72_pool72_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0060 : BasePool := (.node gPool8p72_pool72_part_0052
    gPool8p72_pool72_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0061 : BasePool := (.node gPool8p72_pool72_part_0045
    gPool8p72_pool72_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0062 : BasePool := (.node gPool8p72_pool72_part_0030
    gPool8p72_pool72_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0063 : BasePool := (.leaf ⟨((4795, -8780, -140), (8764,
    4795, -548), (548, 140, 9989)), 1, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0064 : BasePool := (.leaf ⟨((3763, -8000, 4684), (-4480,
    -5995, -6640), (8116, 400, -5837)), 1, 2, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0065 : BasePool := (.node gPool8p72_pool72_part_0063
    gPool8p72_pool72_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0066 : BasePool := (.leaf ⟨((6349, -7220, -2768), (7732,
    5965, 2176), (80, -3520, 9365)), 1, 2, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0067 : BasePool := (.leaf ⟨((-9019, -580, 4292), (1708,
    8635, 4756), (-3980, 5020, -7685)), 1, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0068 : BasePool := (.node gPool8p72_pool72_part_0066
    gPool8p72_pool72_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0069 : BasePool := (.node gPool8p72_pool72_part_0065
    gPool8p72_pool72_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0070 : BasePool := (.leaf ⟨((-3443, 4540, 8224), (580,
    8845,
    -4640), (-9376, -1120, -3307)), 1, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0071 : BasePool := (.leaf ⟨((-7669, -6040, 2192), (5992,
    -7955, -956), (2320, 580, 9715)), 1, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0072 : BasePool := (.node gPool8p72_pool72_part_0070
    gPool8p72_pool72_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0073 : BasePool := (.leaf ⟨((8491, -200, -5288), (-3112,
    -8275, -4684), (-4280, 5620, -7085)), 1, 3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0074 : BasePool := (.leaf ⟨((-5947, 6860, -4204), (6460,
    955, -7580), (-4796, -7220, -4997)), 1, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0075 : BasePool := (.node gPool8p72_pool72_part_0073
    gPool8p72_pool72_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0076 : BasePool := (.node gPool8p72_pool72_part_0072
    gPool8p72_pool72_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0077 : BasePool := (.node gPool8p72_pool72_part_0069
    gPool8p72_pool72_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0078 : BasePool := (.leaf ⟨((7445, -4480, -4960), (-6656,
    -5645, -4892), (-608, 6940, -7181)), 1,
    3, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0079 : BasePool := (.leaf ⟨((7699, -6140, 1768), (-6268,
    -7795, 224), (1240, -1280, -9845)), 1, 3,
    10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0080 : BasePool := (.node gPool8p72_pool72_part_0078
    gPool8p72_pool72_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0081 : BasePool := (.leaf ⟨((-3851, 9160, 1168), (-4168,
    -595, -9076), (-8240, -3980, 4045)), 1,
    3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0082 : BasePool := (.leaf ⟨((8435, 80, -5380), (304,
    -9995,
    328), (-5372, -440, -8429)), 1, 3, 19,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0083 : BasePool := (.node gPool8p72_pool72_part_0081
    gPool8p72_pool72_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0084 : BasePool := (.node gPool8p72_pool72_part_0080
    gPool8p72_pool72_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0085 : BasePool := (.leaf ⟨((8939, -4000, 2048), (-4448,
    -8525, 2764), (640, -3380, -9395)),
    1, 3, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0086 : BasePool := (.leaf ⟨((9515, -280, 3080), (-2296,
    -7315, 6428), (2072, -6820, -7021)), 1, 3,
    21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0087 : BasePool := (.node gPool8p72_pool72_part_0085
    gPool8p72_pool72_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0088 : BasePool := (.leaf ⟨((9605, -580, -2740), (1324,
    -7685, 6268), (-2468, -6380, -7301)), 1,
    3, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0089 : BasePool := (.leaf ⟨((8939, 2048, -4000), (640,
    -9395, -3380), (-4448, 2764, -8525)), 1, 4, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0090 : BasePool := (.node gPool8p72_pool72_part_0088
    gPool8p72_pool72_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0091 : BasePool := (.node gPool8p72_pool72_part_0087
    gPool8p72_pool72_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0092 : BasePool := (.node gPool8p72_pool72_part_0084
    gPool8p72_pool72_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0093 : BasePool := (.node gPool8p72_pool72_part_0077
    gPool8p72_pool72_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0094 : BasePool := (.leaf ⟨((9515, 3080, -280), (2072,
    -7021, -6820), (-2296,
    6428, -7315)), 1, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0095 : BasePool := (.leaf ⟨((8435, -5380, 80), (-5372,
    -8429, -440), (304, 328,
    -9995)), 1, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0096 : BasePool := (.node gPool8p72_pool72_part_0094
    gPool8p72_pool72_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0097 : BasePool := (.leaf ⟨((-3851, 1168, 9160), (-8240,
    4045, -3980), (-4168,
    -9076, -595)), 1, 4, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0098 : BasePool := (.leaf ⟨((-7675, -3100, -5620), (6412,
    -4091, -6500), (-284,
    -8588, 5125)), 1, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0099 : BasePool := (.node gPool8p72_pool72_part_0097
    gPool8p72_pool72_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0100 : BasePool := (.node gPool8p72_pool72_part_0096
    gPool8p72_pool72_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0101 : BasePool := (.leaf ⟨((-5947, -4204, 6860), (-4796,
    -4997,
    -7220), (6460, -7580, 955)), 1, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0102 : BasePool := (.leaf ⟨((7699, 1768, -6140), (1240,
    -9845,
    -1280), (-6268, 224, -7795)), 1, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0103 : BasePool := (.node gPool8p72_pool72_part_0101
    gPool8p72_pool72_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0104 : BasePool := (.leaf ⟨((-3443, 8224, 4540), (-9376,
    -3307, -1120), (580, -4640, 8845)), 1, 4, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0105 : BasePool := (.leaf ⟨((1939, -5852, -7880), (2660,
    8045,
    -5320), (9448, -1064, 3115)), 1, 4, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0106 : BasePool := (.node gPool8p72_pool72_part_0104
    gPool8p72_pool72_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0107 : BasePool := (.node gPool8p72_pool72_part_0103
    gPool8p72_pool72_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0108 : BasePool := (.node gPool8p72_pool72_part_0100
    gPool8p72_pool72_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0109 : BasePool := (.leaf ⟨((-9965, -680,
    580), (-872, 8821, -4640), (-196, -4672, -8845)), 1, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0110 : BasePool := (.leaf ⟨((-325, 7700, 6380),
    (9988, -59, 580), (484, 6388, -7685)), 1, 4, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0111 : BasePool := (.node gPool8p72_pool72_part_0109
    gPool8p72_pool72_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0112 : BasePool := (.leaf ⟨((-8051, -3632, -4700),
    (2320, 5365, -8120), (5468, -7624, -3475)), 1, 4, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0113 : BasePool := (.leaf ⟨((-9395, -2540, 2320),
    (-3308, 4819, -8120), (944, -8392, -5365)), 1, 4, 24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0114 : BasePool := (.node gPool8p72_pool72_part_0112
    gPool8p72_pool72_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0115 : BasePool := (.node gPool8p72_pool72_part_0111
    gPool8p72_pool72_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0116 : BasePool := (.leaf ⟨((5165,
    -8536, -748), (5720, 4085, -7120), (6380, 3248, 6989)), 1, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0117 : BasePool := (.leaf ⟨((965, 9332,
    3476), (-9020, 2299, -3668), (-4220, -2780, 8635)), 1, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0118 : BasePool := (.node gPool8p72_pool72_part_0116
    gPool8p72_pool72_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0119 : BasePool := (.leaf ⟨((-2765,
    9376, -2132), (-8320, -3445, -4360), (-4820, 568, 8749)), 1, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0120 : BasePool := (.leaf ⟨((-6635,
    -7088, 2416), (-4880, 6541, 5788), (-5680, 2660, -7795)), 1, 5, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0121 : BasePool := (.node gPool8p72_pool72_part_0119
    gPool8p72_pool72_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0122 : BasePool := (.node gPool8p72_pool72_part_0118
    gPool8p72_pool72_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0123 : BasePool := (.node gPool8p72_pool72_part_0115
    gPool8p72_pool72_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0124 : BasePool := (.node gPool8p72_pool72_part_0108
    gPool8p72_pool72_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0125 : BasePool := (.node gPool8p72_pool72_part_0093
    gPool8p72_pool72_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0126 : BasePool := (.node gPool8p72_pool72_part_0062
    gPool8p72_pool72_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0127 : BasePool := (.leaf ⟨((-725, 232, 9976), (-1400,
    9901,
    -332), (-9880, -1420,
    -685)), 1, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0128 : BasePool := (.leaf ⟨((-9605, -2540, 1180), (1180,
    -7493, -6524), (2540, -6124,
    7493)), 1, 5, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0129 : BasePool := (.node gPool8p72_pool72_part_0127
    gPool8p72_pool72_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0130 : BasePool := (.leaf ⟨((-9485, 352, -3164), (-1120,
    8939, 4352), (2980, 4480,
    -8435)), 1, 5, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0131 : BasePool := (.leaf ⟨((965, -8788, -4684), (-8380,
    -3259, 4388), (-5380, 3500,
    -7675)), 1, 5, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0132 : BasePool := (.node gPool8p72_pool72_part_0130
    gPool8p72_pool72_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0133 : BasePool := (.node gPool8p72_pool72_part_0129
    gPool8p72_pool72_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0134 : BasePool := (.leaf ⟨((-7955, 580, 6040), (6020,
    -493,
    7976), (760,
    9976, 43)), 1, 5, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0135 : BasePool := (.leaf ⟨((-6955, 1352, 7064), (-1960,
    -9811, -52), (6920, -1420,
    7085)), 1, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0136 : BasePool := (.node gPool8p72_pool72_part_0134
    gPool8p72_pool72_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0137 : BasePool := (.leaf ⟨((-7405, -2584, 6212), (-1880,
    -8075, -5600), (6460,
    -5312, 5491)), 1, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0138 : BasePool := (.leaf ⟨((4915, -7664, -4148), (-4880,
    1525, -8600), (7220, 6248,
    -2989)), 1, 6, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0139 : BasePool := (.node gPool8p72_pool72_part_0137
    gPool8p72_pool72_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0140 : BasePool := (.node gPool8p72_pool72_part_0136
    gPool8p72_pool72_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0141 : BasePool := (.node gPool8p72_pool72_part_0133
    gPool8p72_pool72_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0142 : BasePool := (.leaf ⟨((1555, -9512, -2684), (-9640,
    -2059,
    1712), (-2180, 2320, -9485)), 1, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0143 : BasePool := (.leaf ⟨((-1555, 680, 9860), (-7480,
    6443, -1624),
    (-6460, -7624, -493)), 1, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0144 : BasePool := (.node gPool8p72_pool72_part_0142
    gPool8p72_pool72_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0145 : BasePool := (.leaf ⟨((1285, -7004, -7028), (-8980,
    -3835,
    2180), (-4220, 6028, -6779)), 1, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0146 : BasePool := (.leaf ⟨((-725, 9976, 232), (9880,
    685,
    1420),
    (1400, 332, -9901)), 1, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0147 : BasePool := (.node gPool8p72_pool72_part_0145
    gPool8p72_pool72_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0148 : BasePool := (.node gPool8p72_pool72_part_0144
    gPool8p72_pool72_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0149 : BasePool := (.leaf ⟨((-9605, 1180, -2540), (2540,
    7493, -6124), (1180, -6524, -7493)), 1, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0150 : BasePool := (.leaf ⟨((5165, -748, -8536), (6380,
    6989,
    3248), (5720, -7120, 4085)), 1, 6, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0151 : BasePool := (.node gPool8p72_pool72_part_0149
    gPool8p72_pool72_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0152 : BasePool := (.leaf ⟨((-8635, 308, -5044), (5020,
    1669,
    -8492), (580, -9860, -1595)), 1, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0153 : BasePool := (.leaf ⟨((-2765, -2132, 9376), (-4820,
    8749, 568),
    (-8320, -4360, -3445)), 1, 6, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0154 : BasePool := (.node gPool8p72_pool72_part_0152
    gPool8p72_pool72_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0155 : BasePool := (.node gPool8p72_pool72_part_0151
    gPool8p72_pool72_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0156 : BasePool := (.node gPool8p72_pool72_part_0148
    gPool8p72_pool72_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0157 : BasePool := (.node gPool8p72_pool72_part_0141
    gPool8p72_pool72_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0158 : BasePool := (.leaf ⟨((4045, -6380,
    -6560), (-8980, -4147, -1504), (-1760, 6496, -7403)), 1, 6, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0159 : BasePool := (.leaf ⟨((-1453, 3896,
    9100), (-9304, 2603, -2600), (-3380, -8840, 3245)), 2, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0160 : BasePool := (.node gPool8p72_pool72_part_0158
    gPool8p72_pool72_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0161 : BasePool := (.leaf ⟨((5075,
    -5800, -6380), (8488, 2059, 4880), (-1516, -7888, 5965)), 2, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0162 : BasePool := (.leaf ⟨((6805, -1760,
    -7120), (-7328, -1229, -6700), (304, 9772, -2125)), 2, 1, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0163 : BasePool := (.node gPool8p72_pool72_part_0161
    gPool8p72_pool72_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0164 : BasePool := (.node gPool8p72_pool72_part_0160
    gPool8p72_pool72_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0165 : BasePool := (.leaf ⟨((-8645, -1460, 4820), (3748,
    -8261, 4220), (3364, 5452, 7685)), 2, 1, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0166 : BasePool := (.leaf ⟨((9605, 2540, 1180), (-2108,
    3781, 9020), (1844, -8908, 4165)), 2, 1, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0167 : BasePool := (.node gPool8p72_pool72_part_0165
    gPool8p72_pool72_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0168 : BasePool := (.leaf ⟨((-1043, 6076, 7880), (-1724,
    7693, -6160), (-9800, -2000, 245)), 2, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0169 : BasePool := (.leaf ⟨((-7661, -2948, 5720), (1540,
    7795, 6080), (-6248, 5536, -5515)), 2, 1, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0170 : BasePool := (.node gPool8p72_pool72_part_0168
    gPool8p72_pool72_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0171 : BasePool := (.node gPool8p72_pool72_part_0167
    gPool8p72_pool72_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0172 : BasePool := (.node gPool8p72_pool72_part_0164
    gPool8p72_pool72_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0173 : BasePool := (.leaf ⟨((7795, 6160, -1180), (5872,
    -7829, -2080), (-2204, 928, -9715)), 2, 1,
    19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0174 : BasePool := (.leaf ⟨((6125, -5800, 5380), (-4168,
    -8149, -4040), (6724, 232, -7405)), 2, 1, 20,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0175 : BasePool := (.node gPool8p72_pool72_part_0173
    gPool8p72_pool72_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0176 : BasePool := (.leaf ⟨((7795, 3760, -5020), (592,
    7531,
    6560), (6244, -5408, 5645)), 2, 1, 20,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0177 : BasePool := (.leaf ⟨((-5573, 8236, 1100), (7036,
    3973, 5900), (4420, 4060, -8005)), 2, 1, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0178 : BasePool := (.node gPool8p72_pool72_part_0176
    gPool8p72_pool72_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0179 : BasePool := (.node gPool8p72_pool72_part_0175
    gPool8p72_pool72_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0180 : BasePool := (.leaf ⟨((-9677, 64, 2540), (2464,
    2677,
    9320), (-620, 9640, -2605)), 2, 1, 24,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0181 : BasePool := (.leaf ⟨((-7685, -6380, -580), (-6268,
    7301, 2740), (-1324, 2468, -9605)), 2, 1, 24,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0182 : BasePool := (.node gPool8p72_pool72_part_0180
    gPool8p72_pool72_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0183 : BasePool := (.leaf ⟨((-3307, 4640, 8224), (-1120,
    -8845, 4540), (9376, 580, 3443)), 2, 2, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0184 : BasePool := (.leaf ⟨((-4973, 3940, 7736), (2660,
    -7795, 5680), (8264, 4880, 2827)), 2, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0185 : BasePool := (.node gPool8p72_pool72_part_0183
    gPool8p72_pool72_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0186 : BasePool := (.node gPool8p72_pool72_part_0182
    gPool8p72_pool72_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0187 : BasePool := (.node gPool8p72_pool72_part_0179
    gPool8p72_pool72_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0188 : BasePool := (.node gPool8p72_pool72_part_0172
    gPool8p72_pool72_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0189 : BasePool := (.node gPool8p72_pool72_part_0157
    gPool8p72_pool72_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0190 : BasePool := (.leaf ⟨((2509, -7280, -6388), (-7888,
    -5365, 3016),
    (-5620, 4280, -7085)), 2, 2, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0191 : BasePool := (.leaf ⟨((8005, 4420, -4060), (5356,
    -8315, 1508),
    (-2708, -3380, -9019)), 2, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0192 : BasePool := (.node gPool8p72_pool72_part_0190
    gPool8p72_pool72_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0193 : BasePool := (.leaf ⟨((8075, 1880, -5600), (2584,
    7405,
    6212), (5312, -6460, 5491)), 2, 2, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0194 : BasePool := (.leaf ⟨((1285, 1420, -9820), (8764,
    -4805, 452),
    (-4652, -8660, -1861)), 2, 2, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0195 : BasePool := (.node gPool8p72_pool72_part_0193
    gPool8p72_pool72_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0196 : BasePool := (.node gPool8p72_pool72_part_0192
    gPool8p72_pool72_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0197 : BasePool := (.leaf ⟨((7085, 6920, 1420), (7064,
    -6955, -1352), (52, 1960, -9811)), 2, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0198 : BasePool := (.leaf ⟨((2957, 4220, -8576), (-6020,
    7795,
    1760), (7424, 4640, 4843)), 2, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0199 : BasePool := (.node gPool8p72_pool72_part_0197
    gPool8p72_pool72_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0200 : BasePool := (.leaf ⟨((-7693, -4420, 4624), (-4420,
    -1555, -8840), (4624, -8840, -757)), 2, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0201 : BasePool := (.leaf ⟨((-8389, 20, 5452), (-5348,
    1915,
    -8236), (-1060, -9820, -1595)), 2, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0202 : BasePool := (.node gPool8p72_pool72_part_0200
    gPool8p72_pool72_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0203 : BasePool := (.node gPool8p72_pool72_part_0199
    gPool8p72_pool72_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0204 : BasePool := (.node gPool8p72_pool72_part_0196
    gPool8p72_pool72_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0205 : BasePool := (.leaf ⟨((-8813, -4700,
    584), (1060, -755, 9920), (-4616, 8800, 1163)), 2, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0206 : BasePool := (.leaf ⟨((-4091, 3100, 8588),
    (-6412, -7675, -284), (6500, -5620, 5125)), 2, 3, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0207 : BasePool := (.node gPool8p72_pool72_part_0205
    gPool8p72_pool72_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0208 : BasePool := (.leaf ⟨((-8315, -2780,
    4820), (-4364, 8635, -2548), (-3452, -4220, -8389)), 2, 3, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0209 : BasePool := (.leaf ⟨((1211, -5380,
    -8348), (-9748, 965, -2036), (1900, 8380, -5125)), 2, 3, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0210 : BasePool := (.node gPool8p72_pool72_part_0208
    gPool8p72_pool72_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0211 : BasePool := (.node gPool8p72_pool72_part_0207
    gPool8p72_pool72_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0212 : BasePool := (.leaf ⟨((6203, -4540, -6404), (-4820,
    -8645, 1460), (-6196, 2180, -7547)), 2, 3, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0213 : BasePool := (.leaf ⟨((4165, -6020, -6820), (-7924,
    -6085, 532), (-4468, 5180, -7301)), 2, 3, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0214 : BasePool := (.node gPool8p72_pool72_part_0212
    gPool8p72_pool72_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0215 : BasePool := (.leaf ⟨((6101, -7480, 2632), (7832,
    5165, -3476), (1240, 4180, 9005)), 2, 3, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0216 : BasePool := (.leaf ⟨((-3205, -580, 9460), (8620,
    3973, 3164), (-3940, 9164, -773)), 2, 5, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0217 : BasePool := (.node gPool8p72_pool72_part_0215
    gPool8p72_pool72_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0218 : BasePool := (.node gPool8p72_pool72_part_0214
    gPool8p72_pool72_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0219 : BasePool := (.node gPool8p72_pool72_part_0211
    gPool8p72_pool72_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0220 : BasePool := (.node gPool8p72_pool72_part_0204
    gPool8p72_pool72_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0221 : BasePool := (.leaf ⟨((-3245, 9400, 1100), (-280,
    1067, -9944), (-9460, -3256, -83)),
    2, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0222 : BasePool := (.leaf ⟨((9005, -1516, -4088), (20,
    9395,
    -3440), (4360, 3088, 8459)), 2, 5, 13,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0223 : BasePool := (.node gPool8p72_pool72_part_0221
    gPool8p72_pool72_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0224 : BasePool := (.leaf ⟨((-7955, 5992, 956), (-6040,
    -7669, -2192), (-580, -2320, 9715)), 2, 5,
    13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0225 : BasePool := (.leaf ⟨((-2245, 9380, -2660), (-3500,
    -3323, -8764), (-9100, -1036, 4027)), 2, 5,
    17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0226 : BasePool := (.node gPool8p72_pool72_part_0224
    gPool8p72_pool72_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0227 : BasePool := (.node gPool8p72_pool72_part_0223
    gPool8p72_pool72_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0228 : BasePool := (.leaf ⟨((5555, 6740, -4880), (-7340,
    6733, 944), (3920, 3056,
    8683)), 2, 5, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0229 : BasePool := (.leaf ⟨((9005, 2600, -3500), (-4360,
    5333, -7256), (-20, 8056, 5933)),
    2, 5, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0230 : BasePool := (.node gPool8p72_pool72_part_0228
    gPool8p72_pool72_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0231 : BasePool := (.leaf ⟨((-9995, 400, 200), (-400,
    -9997,
    4), (200, -4, 10003)), 2, 5,
    21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0232 : BasePool := (.leaf ⟨((4795, -8468, 2324), (-8260,
    -3451, 4468), (-2980, -4060, -8645)), 2, 6, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0233 : BasePool := (.node gPool8p72_pool72_part_0231
    gPool8p72_pool72_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0234 : BasePool := (.node gPool8p72_pool72_part_0230
    gPool8p72_pool72_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0235 : BasePool := (.node gPool8p72_pool72_part_0227
    gPool8p72_pool72_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0236 : BasePool := (.leaf ⟨((6355, -4820, -6040), (-340,
    -7987, 6016), (-7720, -3616,
    -5237)), 2, 6, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0237 : BasePool := (.leaf ⟨((-9605, 580, -2740), (-2740,
    -3973, 8764), (-580, 9164,
    3973)), 2, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0238 : BasePool := (.node gPool8p72_pool72_part_0236
    gPool8p72_pool72_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0239 : BasePool := (.leaf ⟨((2675, -3172, -9104), (-6500,
    -7571, 728), (-7120, 5720,
    -4085)), 2, 6, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0240 : BasePool := (.leaf ⟨((-2995, 6800, 6700), (2320,
    -6293, 7424), (9260, 3776, 307)),
    2, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0241 : BasePool := (.node gPool8p72_pool72_part_0239
    gPool8p72_pool72_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0242 : BasePool := (.node gPool8p72_pool72_part_0238
    gPool8p72_pool72_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0243 : BasePool := (.leaf ⟨((-6955, 7064, -1352), (6920,
    7085, 1420), (1960, 52,
    -9811)), 2, 6, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0244 : BasePool := (.leaf ⟨((-5645, 6244, 5408), (5020,
    7795, -3760), (-6560, 592, -7531)),
    2, 6, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0245 : BasePool := (.node gPool8p72_pool72_part_0243
    gPool8p72_pool72_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0246 : BasePool := (.leaf ⟨((-4435, -76, 8968), (7220,
    -5965, 3520), (5320, 8032, 2699)),
    2, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0247 : BasePool := (.leaf ⟨((-7675, -6412, -284), (3100,
    -4091, 8588), (-5620, 6500, 5125)), 2, 6,
    13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0248 : BasePool := (.node gPool8p72_pool72_part_0246
    gPool8p72_pool72_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0249 : BasePool := (.node gPool8p72_pool72_part_0245
    gPool8p72_pool72_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0250 : BasePool := (.node gPool8p72_pool72_part_0242
    gPool8p72_pool72_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0251 : BasePool := (.node gPool8p72_pool72_part_0235
    gPool8p72_pool72_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0252 : BasePool := (.node gPool8p72_pool72_part_0220
    gPool8p72_pool72_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0253 : BasePool := (.node gPool8p72_pool72_part_0189
    gPool8p72_pool72_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0254 : BasePool := (.node gPool8p72_pool72_part_0126
    gPool8p72_pool72_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0255 : BasePool := (.leaf ⟨((-3245, 52, 9464),
    (-7540, -6061, -2552), (5720, -7960, 2005)), 2, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0256 : BasePool := (.leaf ⟨((-755, -6800, -7300),
    (9040, -3563, 2384), (-4220, -6416, 6413)), 2, 6, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0257 : BasePool := (.node gPool8p72_pool72_part_0255
    gPool8p72_pool72_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0258 : BasePool := (.leaf ⟨((4805, -8660,
    -1420), (452, 1861, -9820), (8764, 4652, 1285)), 3, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0259 : BasePool := (.leaf ⟨((-8147, 1004, -5720),
    (5804, 1747, -7960), (200, -9800, -2005)), 3, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0260 : BasePool := (.node gPool8p72_pool72_part_0258
    gPool8p72_pool72_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0261 : BasePool := (.node gPool8p72_pool72_part_0257
    gPool8p72_pool72_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0262 : BasePool := (.leaf ⟨((1285,
    -9820, 1420), (-4652, -1861, -8660), (8764, 452, -4805)), 3, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0263 : BasePool := (.leaf ⟨((4819, -1708,
    -8600), (6740, -5555, 4880), (-5608, -8144, -1525)), 3, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0264 : BasePool := (.node gPool8p72_pool72_part_0262
    gPool8p72_pool72_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0265 : BasePool := (.leaf ⟨((2509,
    -6388, -7280), (-5620, -7085, 4280), (-7888, 3016, -5365)), 3, 1, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0266 : BasePool := (.leaf ⟨((9515,
    -3080, -280), (-2072, -7021, 6820), (-2296, -6428, -7315)), 3, 1, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0267 : BasePool := (.node gPool8p72_pool72_part_0265
    gPool8p72_pool72_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0268 : BasePool := (.node gPool8p72_pool72_part_0264
    gPool8p72_pool72_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0269 : BasePool := (.node gPool8p72_pool72_part_0261
    gPool8p72_pool72_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0270 : BasePool := (.leaf ⟨((8819, 3940, -2608), (-4708,
    7795, -4144), (400, 4880, 8725)), 3, 2, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0271 : BasePool := (.leaf ⟨((-9677, 2540, 64), (620,
    2605,
    -9640), (-2464, -9320, -2677)), 3, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0272 : BasePool := (.node gPool8p72_pool72_part_0270
    gPool8p72_pool72_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0273 : BasePool := (.leaf ⟨((-9485, -2320, -2180),
    (-3056,
    8555, 4192), (892, 4640, -8819)), 3, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0274 : BasePool := (.leaf ⟨((-7379, -3160, -5972),
    (-6472,
    5845, 4904), (1940, 7480, -6355)), 3, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0275 : BasePool := (.node gPool8p72_pool72_part_0273
    gPool8p72_pool72_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0276 : BasePool := (.node gPool8p72_pool72_part_0272
    gPool8p72_pool72_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0277 : BasePool := (.leaf ⟨((7795, -1180, 6160), (2204,
    9715, -928), (-5872, 2080, 7829)), 3, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0278 : BasePool := (.leaf ⟨((-1043, 7880, 6076), (9800,
    -245, 2000), (1724, 6160, -7693)), 3, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0279 : BasePool := (.node gPool8p72_pool72_part_0277
    gPool8p72_pool72_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0280 : BasePool := (.leaf ⟨((-4165, -3980, 8180), (-3364,
    -7685, -5452), (8452, -5020, 1861)), 3, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0281 : BasePool := (.leaf ⟨((6805, -7120, -1760), (-304,
    2125, -9772), (7328, 6700, 1229)), 3, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0282 : BasePool := (.node gPool8p72_pool72_part_0280
    gPool8p72_pool72_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0283 : BasePool := (.node gPool8p72_pool72_part_0279
    gPool8p72_pool72_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0284 : BasePool := (.node gPool8p72_pool72_part_0276
    gPool8p72_pool72_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0285 : BasePool := (.node gPool8p72_pool72_part_0269
    gPool8p72_pool72_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0286 : BasePool := (.leaf ⟨((9605, 1180, 2540), (-1844,
    -4165, 8908), (2108, -9020,
    -3781)), 3, 2, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0287 : BasePool := (.leaf ⟨((-8645, 4820, -1460), (-3364,
    -7685, -5452), (-3748, -4220,
    8261)), 3, 2, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0288 : BasePool := (.node gPool8p72_pool72_part_0286
    gPool8p72_pool72_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0289 : BasePool := (.leaf ⟨((-1453, 9100, 3896), (3380,
    -3245, 8840), (9304, 2600,
    -2603)), 3, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0290 : BasePool := (.leaf ⟨((-7675, 700, 6380), (-6028,
    2629, -7540), (-2204, -9628,
    -1595)), 3, 4, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0291 : BasePool := (.node gPool8p72_pool72_part_0289
    gPool8p72_pool72_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0292 : BasePool := (.node gPool8p72_pool72_part_0288
    gPool8p72_pool72_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0293 : BasePool := (.leaf ⟨((-4091, 8588, 3100), (-6500,
    -5125, 5620),
    (6412, 284, 7675)), 3, 4, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0294 : BasePool := (.leaf ⟨((-8813, 584, -4700), (4616,
    -1163, -8800), (-1060,
    -9920, 755)), 3, 4, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0295 : BasePool := (.node gPool8p72_pool72_part_0293
    gPool8p72_pool72_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0296 : BasePool := (.leaf ⟨((-8203, 304, 5720), (-5104,
    4147, -7540), (-2600,
    -9100, -3245)), 3, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0297 : BasePool := (.leaf ⟨((-8389, 5452, 20), (1060,
    1595,
    9820), (5348, 8236,
    -1915)), 3, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0298 : BasePool := (.node gPool8p72_pool72_part_0296
    gPool8p72_pool72_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0299 : BasePool := (.node gPool8p72_pool72_part_0295
    gPool8p72_pool72_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0300 : BasePool := (.node gPool8p72_pool72_part_0292
    gPool8p72_pool72_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0301 : BasePool := (.leaf ⟨((9203, 196, 3920), (196,
    -10003,
    40),
    (3920, 40, -9205)), 3, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0302 : BasePool := (.leaf ⟨((-8525, -1900, -4880),
    (-5228,
    3629, 7720), (304,
    9128, -4085)), 3, 4, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0303 : BasePool := (.node gPool8p72_pool72_part_0301
    gPool8p72_pool72_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0304 : BasePool := (.leaf ⟨((2957, -8576, 4220), (-7424,
    -4843, -4640),
    (6020, -1760, -7795)), 3, 4, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0305 : BasePool := (.leaf ⟨((-563, -8716, -4880), (-9716,
    1613, -1760),
    (2320, 4640, -8555)), 3, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0306 : BasePool := (.node gPool8p72_pool72_part_0304
    gPool8p72_pool72_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0307 : BasePool := (.node gPool8p72_pool72_part_0303
    gPool8p72_pool72_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0308 : BasePool := (.leaf ⟨((-7693, 4624, -4420), (-4624,
    757, 8840), (4420, 8840, 1555)), 3, 4, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0309 : BasePool := (.leaf ⟨((7085, 1420, 6920), (-52,
    9811,
    -1960), (-7064, 1352, 6955)), 3, 4, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0310 : BasePool := (.node gPool8p72_pool72_part_0308
    gPool8p72_pool72_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0311 : BasePool := (.leaf ⟨((4165, -7924, 4468), (6020,
    6085, 5180), (-6820, 532, 7301)), 3, 5, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0312 : BasePool := (.leaf ⟨((-8315, 668, 5524), (-1420,
    9349,
    -3268), (-5380, -3500, -7675)), 3, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0313 : BasePool := (.node gPool8p72_pool72_part_0311
    gPool8p72_pool72_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0314 : BasePool := (.node gPool8p72_pool72_part_0310
    gPool8p72_pool72_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0315 : BasePool := (.node gPool8p72_pool72_part_0307
    gPool8p72_pool72_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0316 : BasePool := (.node gPool8p72_pool72_part_0300
    gPool8p72_pool72_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0317 : BasePool := (.node gPool8p72_pool72_part_0285
    gPool8p72_pool72_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0318 : BasePool := (.leaf ⟨((-3245, 9464, 52), (5720,
    2005,
    -7960), (-7540, -2552, -6061)), 3, 5, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0319 : BasePool := (.leaf ⟨((-9845, -1768, -224), (1240,
    -7699, 6268), (-1280, 6140, 7795)), 3, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0320 : BasePool := (.node gPool8p72_pool72_part_0318
    gPool8p72_pool72_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0321 : BasePool := (.leaf ⟨((235, 4928, 8704), (-9920,
    1229,
    -428), (-1280, -8620, 4915)), 3, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0322 : BasePool := (.leaf ⟨((-7675, -284, -6412), (-5620,
    5125, 6500), (3100, 8588, -4091)), 3, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0323 : BasePool := (.node gPool8p72_pool72_part_0321
    gPool8p72_pool72_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0324 : BasePool := (.node gPool8p72_pool72_part_0320
    gPool8p72_pool72_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0325 : BasePool := (.leaf ⟨((8645, 2980, -4060), (-4940,
    6587, -5684), (980, 6916, 7163)), 3, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0326 : BasePool := (.leaf ⟨((-9365, 2864, -2048), (-80,
    5645, 8260), (3520, 7748, -5261)), 3, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0327 : BasePool := (.node gPool8p72_pool72_part_0325
    gPool8p72_pool72_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0328 : BasePool := (.leaf ⟨((-9605, -2740, 580), (-580,
    3973, 9164), (-2740, 8764, -3973)), 3, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0329 : BasePool := (.leaf ⟨((-6955, -1352, 7064), (1960,
    -9811, 52), (6920, 1420, 7085)), 3, 5, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0330 : BasePool := (.node gPool8p72_pool72_part_0328
    gPool8p72_pool72_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0331 : BasePool := (.node gPool8p72_pool72_part_0327
    gPool8p72_pool72_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0332 : BasePool := (.node gPool8p72_pool72_part_0324
    gPool8p72_pool72_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0333 : BasePool := (.leaf ⟨((-5645, 5408, 6244), (-6560,
    -7531, 592), (5020, -3760, 7795)), 3, 5, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0334 : BasePool := (.leaf ⟨((-2995, 6700, 6800), (9260,
    307,
    3776), (2320, 7424, -6293)), 3, 5, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0335 : BasePool := (.node gPool8p72_pool72_part_0333
    gPool8p72_pool72_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0336 : BasePool := (.leaf ⟨((4795, 2324, -8468), (-2980,
    -8645, -4060), (-8260, 4468, -3451)), 3, 5, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0337 : BasePool := (.leaf ⟨((6355, -6040, -4820), (-7720,
    -5237, -3616), (-340, 6016, -7987)), 3, 5, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0338 : BasePool := (.node gPool8p72_pool72_part_0336
    gPool8p72_pool72_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0339 : BasePool := (.node gPool8p72_pool72_part_0335
    gPool8p72_pool72_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0340 : BasePool := (.leaf ⟨((-8525, 2624, -4532), (-5120,
    -5995, 6160), (-1100, 7568, 6451)), 3, 6,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0341 : BasePool := (.leaf ⟨((-2245, -2660, 9380), (-9100,
    4027, -1036), (-3500, -8764, -3323)), 3, 6, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0342 : BasePool := (.node gPool8p72_pool72_part_0340
    gPool8p72_pool72_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0343 : BasePool := (.leaf ⟨((-9995, 200, 400), (200,
    10003,
    -4), (-400, 4, -9997)), 3, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0344 : BasePool := (.leaf ⟨((9005, -4088, -1516), (4360,
    8459, 3088), (20, -3440, 9395)), 3, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0345 : BasePool := (.node gPool8p72_pool72_part_0343
    gPool8p72_pool72_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0346 : BasePool := (.node gPool8p72_pool72_part_0342
    gPool8p72_pool72_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0347 : BasePool := (.node gPool8p72_pool72_part_0339
    gPool8p72_pool72_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0348 : BasePool := (.node gPool8p72_pool72_part_0332
    gPool8p72_pool72_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0349 : BasePool := (.leaf ⟨((-7955, 956, 5992), (-580,
    9715,
    -2320), (-6040, -2192,
    -7669)), 3, 6, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0350 : BasePool := (.leaf ⟨((-1715, 9056, 3892), (4480,
    4235, -7880), (-8780, 392,
    -4781)), 3, 6, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0351 : BasePool := (.node gPool8p72_pool72_part_0349
    gPool8p72_pool72_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0352 : BasePool := (.leaf ⟨((6395, 6460, -4180), (-7220,
    6917, -356), (2660,
    3244, 9083)), 3, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0353 : BasePool := (.leaf ⟨((-2765, 3764, 8848), (8780,
    -2765, 3920), (3920, 8848,
    -2539)), 3, 6, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0354 : BasePool := (.node gPool8p72_pool72_part_0352
    gPool8p72_pool72_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0355 : BasePool := (.node gPool8p72_pool72_part_0351
    gPool8p72_pool72_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0356 : BasePool := (.leaf ⟨((3115, -3880, -8680), (-6328,
    5971, -4940),
    (7096, 7028, -595)), 4, 1, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0357 : BasePool := (.leaf ⟨((8243, 5524, -1280), (3476,
    -6707, -6560), (-4480,
    4960, -7445)), 4, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0358 : BasePool := (.node gPool8p72_pool72_part_0356
    gPool8p72_pool72_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0359 : BasePool := (.leaf ⟨((3949, -8968, -2020), (-5800,
    -725, -8120),
    (7132, 4376, -5485)), 4, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0360 : BasePool := (.leaf ⟨((-7493, 6476, -1420), (4676,
    3643, -8060),
    (-4700, -6700, -5755)), 4, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0361 : BasePool := (.node gPool8p72_pool72_part_0359
    gPool8p72_pool72_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0362 : BasePool := (.node gPool8p72_pool72_part_0358
    gPool8p72_pool72_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0363 : BasePool := (.node gPool8p72_pool72_part_0355
    gPool8p72_pool72_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0364 : BasePool := (.leaf ⟨((-811, -5048, -8600),
    (9640, -2605, 620), (-2552, -8236, 5075)), 4, 1, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0365 : BasePool := (.leaf ⟨((5771, 928, -8120), (-1280,
    -9715, -2020), (-8072, 2204, -5485)), 4, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0366 : BasePool := (.node gPool8p72_pool72_part_0364
    gPool8p72_pool72_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0367 : BasePool := (.leaf ⟨((6971, -5972, -3980),
    (260, 5755, -8180), (7172, 5596, 4165)), 4, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0368 : BasePool := (.leaf ⟨((-2933, 9056, 3080), (-5056,
    1267, -8540), (-8120, -4060, 4205)), 4, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0369 : BasePool := (.node gPool8p72_pool72_part_0367
    gPool8p72_pool72_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0370 : BasePool := (.node gPool8p72_pool72_part_0366
    gPool8p72_pool72_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0371 : BasePool := (.leaf ⟨((6955, -1960,
    6920), (1352, 9811, 1420), (-7064, -52, 7085)), 4, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0372 : BasePool := (.leaf ⟨((7693, 1724, -6160),
    (-6076, -1043, -7880), (-2000, 9800, 245)), 4, 1, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0373 : BasePool := (.node gPool8p72_pool72_part_0371
    gPool8p72_pool72_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0374 : BasePool := (.leaf ⟨((-4589, 7748,
    -4360), (8060, 1555, -5720), (-3752, -6136, -6955)), 4, 1, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0375 : BasePool := (.leaf ⟨((-133, -9644,
    -2660), (9956, 133, -980), (980, -2660, 9595)), 4, 1, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0376 : BasePool := (.node gPool8p72_pool72_part_0374
    gPool8p72_pool72_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0377 : BasePool := (.node gPool8p72_pool72_part_0373
    gPool8p72_pool72_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0378 : BasePool := (.node gPool8p72_pool72_part_0370
    gPool8p72_pool72_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0379 : BasePool := (.node gPool8p72_pool72_part_0363
    gPool8p72_pool72_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0380 : BasePool := (.node gPool8p72_pool72_part_0348
    gPool8p72_pool72_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0381 : BasePool := (.node gPool8p72_pool72_part_0317
    gPool8p72_pool72_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0382 : BasePool := (.leaf ⟨((-133, -2660, -9644), (980,
    9595, -2660), (9956, -980, 133)), 4,
    2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0383 : BasePool := (.leaf ⟨((6955, 6920, -1960), (-7064,
    7085, -52), (1352, 1420, 9811)), 4, 2, 8,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0384 : BasePool := (.node gPool8p72_pool72_part_0382
    gPool8p72_pool72_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0385 : BasePool := (.leaf ⟨((8939, 4480, 352), (-4352,
    8435,
    3164), (1120, -2980, 9485)), 4, 2, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0386 : BasePool := (.leaf ⟨((5509, -5380, -6388), (2188,
    8315, -5116), (8060, 1420, 5755)), 4, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0387 : BasePool := (.node gPool8p72_pool72_part_0385
    gPool8p72_pool72_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0388 : BasePool := (.node gPool8p72_pool72_part_0384
    gPool8p72_pool72_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0389 : BasePool := (.leaf ⟨((-7379, 4280, 5228), (-6728,
    -5365, -5104), (620, -7280, 6835)), 4, 2,
    14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0390 : BasePool := (.leaf ⟨((-3629, -1900, 9128), (-5228,
    8525, -304), (-7720, -4880, -4085)), 4, 2, 15,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0391 : BasePool := (.node gPool8p72_pool72_part_0389
    gPool8p72_pool72_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0392 : BasePool := (.leaf ⟨((-5491, 4060, 7312), (4388,
    8845, -1616), (-7120, 2320, -6635)), 4, 2,
    19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0393 : BasePool := (.leaf ⟨((-7675, -3620, -5300), (6356,
    -5435, -5492), (-892, -7580, 6469)), 4, 2, 19,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0394 : BasePool := (.node gPool8p72_pool72_part_0392
    gPool8p72_pool72_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0395 : BasePool := (.node gPool8p72_pool72_part_0391
    gPool8p72_pool72_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0396 : BasePool := (.node gPool8p72_pool72_part_0388
    gPool8p72_pool72_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0397 : BasePool := (.leaf ⟨((-661, -9440, -3248), (9248,
    -1805, 3364), (-3760, -2780,
    8845)), 4, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0398 : BasePool := (.leaf ⟨((9589, 1760, -2248), (-2752,
    7795, -5636), (760, 6020, 7955)),
    4, 2, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0399 : BasePool := (.node gPool8p72_pool72_part_0397
    gPool8p72_pool72_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0400 : BasePool := (.leaf ⟨((-8077, -1280, 5764), (-1760,
    9845, -280), (-5636, -1240,
    -8173)), 4, 2, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0401 : BasePool := (.leaf ⟨((8203, 2600, -5104), (5720,
    -3245, 7540), (304, -9100,
    -4147)), 4, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0402 : BasePool := (.node gPool8p72_pool72_part_0400
    gPool8p72_pool72_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0403 : BasePool := (.node gPool8p72_pool72_part_0399
    gPool8p72_pool72_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0404 : BasePool := (.leaf ⟨((4403, -8780, -1904), (4940,
    595, 8680),
    (-7504, -4760, 4597)), 4, 3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0405 : BasePool := (.leaf ⟨((9611, -1760, 2152), (2048,
    -755, -9764),
    (1880, 9820, -365)), 4, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0406 : BasePool := (.node gPool8p72_pool72_part_0404
    gPool8p72_pool72_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0407 : BasePool := (.leaf ⟨((3661, 2900, -8848), (-7252,
    -5075,
    -4664), (-5840, 8120, 245)), 4, 3, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0408 : BasePool := (.leaf ⟨((-7795, -4220, -4640), (4,
    -7405, 6728),
    (-6272, 5240, 5771)), 4, 3, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0409 : BasePool := (.node gPool8p72_pool72_part_0407
    gPool8p72_pool72_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0410 : BasePool := (.node gPool8p72_pool72_part_0406
    gPool8p72_pool72_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0411 : BasePool := (.node gPool8p72_pool72_part_0403
    gPool8p72_pool72_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0412 : BasePool := (.node gPool8p72_pool72_part_0396
    gPool8p72_pool72_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0413 : BasePool := (.leaf ⟨((9901, 1400,
    332), (-232, -725, 9976), (1420, -9880, -685)), 4, 3, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0414 : BasePool := (.leaf ⟨((-7021, 6820, -2072),
    (6428, 7315, 2296), (3080, 280, -9515)), 4, 3, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0415 : BasePool := (.node gPool8p72_pool72_part_0413
    gPool8p72_pool72_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0416 : BasePool := (.leaf ⟨((-7021, -2072, 6820),
    (-3080, 9515, -280), (-6428, -2296, -7315)), 4, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0417 : BasePool := (.leaf ⟨((-7795, -4640, -4220),
    (6272, -5771, -5240), (-4, -6728, 7405)), 4, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0418 : BasePool := (.node gPool8p72_pool72_part_0416
    gPool8p72_pool72_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0419 : BasePool := (.node gPool8p72_pool72_part_0415
    gPool8p72_pool72_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0420 : BasePool := (.leaf ⟨((9901, 332,
    1400), (-1420, 685, 9880), (232, -9976, 725)), 4, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0421 : BasePool := (.leaf ⟨((-3443, 2624, 9020),
    (-2624, -9493, 1760), (9020, -1760, 3955)), 4, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0422 : BasePool := (.node gPool8p72_pool72_part_0420
    gPool8p72_pool72_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0423 : BasePool := (.leaf ⟨((8173, -5764,
    -280), (-5636, -8077, 1760), (-1240, -1280, -9845)), 4, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0424 : BasePool := (.leaf ⟨((-8389, 5452,
    -20), (1060, 1595, -9820), (-5348, -8236, -1915)), 4, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0425 : BasePool := (.node gPool8p72_pool72_part_0423
    gPool8p72_pool72_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0426 : BasePool := (.node gPool8p72_pool72_part_0422
    gPool8p72_pool72_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0427 : BasePool := (.node gPool8p72_pool72_part_0419
    gPool8p72_pool72_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0428 : BasePool := (.leaf ⟨((4403, -1904, -8780), (7504,
    -4597, 4760), (-4940, -8680, -595)), 4, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0429 : BasePool := (.leaf ⟨((-3853, 7504, 5380), (496,
    -5653, 8240), (9220, 3440, 1805)), 4, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0430 : BasePool := (.node gPool8p72_pool72_part_0428
    gPool8p72_pool72_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0431 : BasePool := (.leaf ⟨((5125, -7900, 3380), (-3508,
    1669, 9220), (-7844, -5908, -1915)), 4, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0432 : BasePool := (.leaf ⟨((-6773, 7064, -2080), (7336,
    6227, -2740), (-640, -3380, -9395)), 4, 4, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0433 : BasePool := (.node gPool8p72_pool72_part_0431
    gPool8p72_pool72_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0434 : BasePool := (.node gPool8p72_pool72_part_0430
    gPool8p72_pool72_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0435 : BasePool := (.leaf ⟨((8203, -5104, 2600), (-304,
    4147, 9100), (-5720, -7540, 3245)), 4, 4,
    21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0436 : BasePool := (.leaf ⟨((-7987, 6016, 340), (3616,
    5237,
    -7720), (-4820, -6040, -6355)), 4, 4, 21,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0437 : BasePool := (.node gPool8p72_pool72_part_0435
    gPool8p72_pool72_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0438 : BasePool := (.leaf ⟨((8435, -80, 5380), (-5072,
    3221,
    8000), (-1796, -9472, 2675)), 4, 4, 22,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0439 : BasePool := (.leaf ⟨((6805, -1312, -7216), (-6560,
    -5491, -5188), (-3280, 8260, -4595)), 4, 5, 1,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0440 : BasePool := (.node gPool8p72_pool72_part_0438
    gPool8p72_pool72_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0441 : BasePool := (.node gPool8p72_pool72_part_0437
    gPool8p72_pool72_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0442 : BasePool := (.node gPool8p72_pool72_part_0434
    gPool8p72_pool72_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0443 : BasePool := (.node gPool8p72_pool72_part_0427
    gPool8p72_pool72_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0444 : BasePool := (.node gPool8p72_pool72_part_0412
    gPool8p72_pool72_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0445 : BasePool := (.leaf ⟨((8275, 4376, -3532), (1880,
    -8075,
    -5600), (-5300, 3968, -7501)), 4, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0446 : BasePool := (.leaf ⟨((9925, -1252, 164), (-1100,
    -9211,
    -3748), (620, 3700, -9275)), 4, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0447 : BasePool := (.node gPool8p72_pool72_part_0445
    gPool8p72_pool72_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0448 : BasePool := (.leaf ⟨((5485, -3256, -7708), (-3080,
    -9355, 1760), (-7780, 1408, -6131)), 4, 5, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0449 : BasePool := (.leaf ⟨((-5755, 5596, -5972), (-8180,
    -4165, 3980), (-260, 7172, 6971)), 4, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0450 : BasePool := (.node gPool8p72_pool72_part_0448
    gPool8p72_pool72_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0451 : BasePool := (.node gPool8p72_pool72_part_0447
    gPool8p72_pool72_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0452 : BasePool := (.leaf ⟨((-2605, 8620, 4360),
    (-6740, 1613, -7216), (-6920, -4816, 5387)), 4, 5, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0453 : BasePool := (.leaf ⟨((1555, -9880, 260), (9880,
    1547, -304), (260, 304, 9997)), 4, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0454 : BasePool := (.node gPool8p72_pool72_part_0452
    gPool8p72_pool72_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0455 : BasePool := (.leaf ⟨((9005, -4088, 1516), (4360,
    8459, -3088), (-20, 3440, 9395)), 4, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0456 : BasePool := (.leaf ⟨((-6635, 6128, 4304), (5680,
    371,
    8228), (4880, 7900, -3725)), 4, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0457 : BasePool := (.node gPool8p72_pool72_part_0455
    gPool8p72_pool72_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0458 : BasePool := (.node gPool8p72_pool72_part_0454
    gPool8p72_pool72_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0459 : BasePool := (.node gPool8p72_pool72_part_0451
    gPool8p72_pool72_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0460 : BasePool := (.leaf ⟨((-8435, 5372,
    -304), (-5380, -8429, 328), (-80, 440, 9995)), 4, 5, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0461 : BasePool := (.leaf ⟨((-3245, -1576, 9332),
    (280, 9845, 1760), (-9460, 832, -3149)), 4, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0462 : BasePool := (.node gPool8p72_pool72_part_0460
    gPool8p72_pool72_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0463 : BasePool := (.leaf ⟨((5515, -8296, -928),
    (680, 1555, -9860), (8320, 5372, 1421)), 4, 5, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0464 : BasePool := (.leaf ⟨((395, 4960, 8680), (9920,
    883,
    -956), (-1240, 8644, -4883)), 4, 5, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0465 : BasePool := (.node gPool8p72_pool72_part_0463
    gPool8p72_pool72_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0466 : BasePool := (.node gPool8p72_pool72_part_0462
    gPool8p72_pool72_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0467 : BasePool := (.leaf ⟨((8555, 2320, -4640),
    (-1520, 9677, 2036), (4960, -1036, 8627)), 4, 5, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0468 : BasePool := (.leaf ⟨((-7795, -6020, -1760),
    (4220, -2957, -8576), (4640, -7424, 4843)), 4, 5, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0469 : BasePool := (.node gPool8p72_pool72_part_0467
    gPool8p72_pool72_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0470 : BasePool := (.leaf ⟨((-8435, -304,
    5372), (-80, 9995, 440), (-5380, 328, -8429)), 4, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0471 : BasePool := (.leaf ⟨((-3245, 9332, -1576),
    (-9460, -3149, 832), (280, 1760, 9845)), 4, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0472 : BasePool := (.node gPool8p72_pool72_part_0470
    gPool8p72_pool72_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0473 : BasePool := (.node gPool8p72_pool72_part_0469
    gPool8p72_pool72_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0474 : BasePool := (.node gPool8p72_pool72_part_0466
    gPool8p72_pool72_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0475 : BasePool := (.node gPool8p72_pool72_part_0459
    gPool8p72_pool72_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0476 : BasePool := (.leaf ⟨((-4595, 8480, 2660), (4640,
    4843, -7424), (-7580, -2176, -6157)), 4, 6, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0477 : BasePool := (.leaf ⟨((1675, 392, -9856), (9800,
    1069,
    1708), (1120, -9940, -205)), 4, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0478 : BasePool := (.node gPool8p72_pool72_part_0476
    gPool8p72_pool72_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0479 : BasePool := (.leaf ⟨((-7795, -1760, -6020), (4640,
    4843, -7424), (4220, -8576, -2957)), 4, 6, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0480 : BasePool := (.leaf ⟨((-6635, 4304, 6128), (4880,
    -3725, 7900), (5680, 8228, 371)), 4, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0481 : BasePool := (.node gPool8p72_pool72_part_0479
    gPool8p72_pool72_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0482 : BasePool := (.node gPool8p72_pool72_part_0478
    gPool8p72_pool72_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0483 : BasePool := (.leaf ⟨((9005, 1516, -4088), (-20,
    9395,
    3440), (4360, -3088, 8459)), 4, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0484 : BasePool := (.leaf ⟨((7885, 2864, -5452), (-5680,
    6805, -4640), (2380, 6752, 6989)), 4, 6, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0485 : BasePool := (.node gPool8p72_pool72_part_0483
    gPool8p72_pool72_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0486 : BasePool := (.leaf ⟨((9925, 164, -1252), (620,
    -9275,
    3700), (-1100, -3748, -9211)), 4, 6, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0487 : BasePool := (.leaf ⟨((6805, -7216, -1312), (-3280,
    -4595, 8260), (-6560, -5188, -5491)), 4, 6, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0488 : BasePool := (.node gPool8p72_pool72_part_0486
    gPool8p72_pool72_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0489 : BasePool := (.node gPool8p72_pool72_part_0485
    gPool8p72_pool72_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0490 : BasePool := (.node gPool8p72_pool72_part_0482
    gPool8p72_pool72_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0491 : BasePool := (.leaf ⟨((-5755, -5972, 5596), (-260,
    6971, 7172), (-8180, 3980, -4165)), 4, 6,
    24, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0492 : BasePool := (.leaf ⟨((3335, -6670, -6670), (9338,
    3335, 1334), (1334, -6670, 7337)), 1, 2, 0,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0493 : BasePool := (.node gPool8p72_pool72_part_0491
    gPool8p72_pool72_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0494 : BasePool := (.leaf ⟨((3335, 6670, 6670), (-9430,
    2185, 2530), (230, -7130, 7015)), 4, 0, 0,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0495 : BasePool := (.leaf ⟨((-493, -1624, -9860), (9976,
    493, -580), (580, -9860, 1595)), 2, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0496 : BasePool := (.node gPool8p72_pool72_part_0494
    gPool8p72_pool72_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0497 : BasePool := (.node gPool8p72_pool72_part_0493
    gPool8p72_pool72_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0498 : BasePool := (.leaf ⟨((6931, 580, -7192), (-4292,
    -7685, -4756), (-5800, 6380, -5075)), 2, 2,
    18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0499 : BasePool := (.leaf ⟨((-1421, -928, -9860), (2320,
    -9715, 580), (-9628, -2204, 1595)), 3, 1, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0500 : BasePool := (.node gPool8p72_pool72_part_0498
    gPool8p72_pool72_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0501 : BasePool := (.leaf ⟨((6931, -7192, 580), (-5800,
    -5075, 6380), (-4292, -4756, -7685)), 3, 1,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0502 : BasePool := (.leaf ⟨((-3795, 4140, 8280), (-9108,
    -69, -4140), (-1656, -9108, 3795)), 0, 1, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0503 : BasePool := (.node gPool8p72_pool72_part_0501
    gPool8p72_pool72_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0504 : BasePool := (.node gPool8p72_pool72_part_0500
    gPool8p72_pool72_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0505 : BasePool := (.node gPool8p72_pool72_part_0497
    gPool8p72_pool72_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0506 : BasePool := (.node gPool8p72_pool72_part_0490
    gPool8p72_pool72_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0507 : BasePool := (.node gPool8p72_pool72_part_0475
    gPool8p72_pool72_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0508 : BasePool := (.node gPool8p72_pool72_part_0444
    gPool8p72_pool72_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0509 : BasePool := (.node gPool8p72_pool72_part_0381
    gPool8p72_pool72_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p72_pool72_part_0510 : BasePool := (.node gPool8p72_pool72_part_0254
    gPool8p72_pool72_part_0509)

/-- Generated certificate root. -/
noncomputable def pool72 : BasePool := gPool8p72_pool72_part_0510

theorem pool72_ok : poolValid 23 29 dirs23 dirs29 pool72 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
