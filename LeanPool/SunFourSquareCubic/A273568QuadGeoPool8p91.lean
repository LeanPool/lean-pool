/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p91 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool91` for the quad geo pool8p91 case. -/
noncomputable abbrev gPool8p91_pool91_part_0000 : BasePool := (.leaf ⟨((-7685, 6196, -1628), (580,
    3205, 9460), (6380, 7172, -2821)), 1, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0001 : BasePool := (.leaf ⟨((8821, -872, 4640), (-680,
    -9965,
    -580), (4672, 196, -8845)), 2, 1, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0002 : BasePool := (.node gPool8p91_pool91_part_0000
    gPool8p91_pool91_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0003 : BasePool := (.leaf ⟨((-2765, -3920, 8780), (8848,
    2539,
    3920), (-3764, 8848, 2765)), 2, 1, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0004 : BasePool := (.leaf ⟨((-7379, 3028, -6040), (6700,
    2125, -7120),
    (-872, -9296, -3595)), 2, 1, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0005 : BasePool := (.node gPool8p91_pool91_part_0003
    gPool8p91_pool91_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0006 : BasePool := (.node gPool8p91_pool91_part_0002
    gPool8p91_pool91_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0007 : BasePool := (.leaf ⟨((-9541, 1412, -2660), (2900,
    1925, -9380), (-812, -9716, -2245)), 2, 1, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0008 : BasePool := (.leaf ⟨((7955, -580, 6040), (956,
    -9715,
    -2192), (5992, 2320, -7669)), 2, 2, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0009 : BasePool := (.node gPool8p91_pool91_part_0007
    gPool8p91_pool91_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0010 : BasePool := (.leaf ⟨((6355, 7480, 1940), (4904,
    -5845,
    6472), (5972, -3160, -7379)), 2, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0011 : BasePool := (.leaf ⟨((6955, -6920, -1960), (7064,
    7085, 52),
    (1352, -1420, 9811)), 2, 2, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0012 : BasePool := (.node gPool8p91_pool91_part_0010
    gPool8p91_pool91_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0013 : BasePool := (.node gPool8p91_pool91_part_0009
    gPool8p91_pool91_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0014 : BasePool := (.node gPool8p91_pool91_part_0006
    gPool8p91_pool91_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0015 : BasePool := (.leaf ⟨((-133, 2660, -9644),
    (-980, 9595, 2660), (9956, 980, 133)), 2, 2, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0016 : BasePool := (.leaf ⟨((6355, 7720, -340), (2936,
    -2005, 9352), (7148, -6040, -3539)), 2, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0017 : BasePool := (.node gPool8p91_pool91_part_0015
    gPool8p91_pool91_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0018 : BasePool := (.leaf ⟨((-493, -6460, 7624),
    (9860, -1555, -680), (1624, 7480, 6443)), 2, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0019 : BasePool := (.leaf ⟨((8723, -4360, 2236), (4840,
    6955, -5320), (764, 5720, 8173)), 2, 3, 21, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0020 : BasePool := (.node gPool8p91_pool91_part_0018
    gPool8p91_pool91_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0021 : BasePool := (.node gPool8p91_pool91_part_0017
    gPool8p91_pool91_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0022 : BasePool := (.leaf ⟨((5485, 7708, -3256),
    (7780, -6131, -1408), (-3080, -1760, -9355)), 2, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0023 : BasePool := (.leaf ⟨((-8645, -1460, 4820),
    (-2180, -7547, -6196), (4540, -6404, 6203)), 2, 5, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0024 : BasePool := (.node gPool8p91_pool91_part_0022
    gPool8p91_pool91_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0025 : BasePool := (.leaf ⟨((8555, -2320,
    -4640), (1520, 9677, -2036), (4960, 1036, 8627)), 2, 6, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0026 : BasePool := (.leaf ⟨((5965, 7732, -2176),
    (-7220, 6349, 2768), (3520, -80, 9365)), 2, 6, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0027 : BasePool := (.node gPool8p91_pool91_part_0025
    gPool8p91_pool91_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0028 : BasePool := (.node gPool8p91_pool91_part_0024
    gPool8p91_pool91_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0029 : BasePool := (.node gPool8p91_pool91_part_0021
    gPool8p91_pool91_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0030 : BasePool := (.node gPool8p91_pool91_part_0014
    gPool8p91_pool91_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0031 : BasePool := (.leaf ⟨((3245, 8756, 3592), (-8180,
    685,
    5720), (4760, -4792, 7381)), 2, 6, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0032 : BasePool := (.leaf ⟨((-7885, -980, 6080), (5972,
    -3629, 7160), (1504, 9272, 3445)), 3, 1, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0033 : BasePool := (.node gPool8p91_pool91_part_0031
    gPool8p91_pool91_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0034 : BasePool := (.leaf ⟨((-8243, -4480, -3476), (1280,
    -7445, 6560), (-5524, 4960, 6707)), 3, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0035 : BasePool := (.leaf ⟨((-8173, -5720, 764), (5320,
    -6955, 4840), (-2236, 4360, 8723)), 3, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0036 : BasePool := (.node gPool8p91_pool91_part_0034
    gPool8p91_pool91_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0037 : BasePool := (.node gPool8p91_pool91_part_0033
    gPool8p91_pool91_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0038 : BasePool := (.leaf ⟨((-3851, -9160, 1168), (4168,
    -595, 9076), (-8240, 3980, 4045)), 3, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0039 : BasePool := (.leaf ⟨((2411, 4000, -8848), (-9248,
    3725, -836), (2960, 8380, 4595)), 3, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0040 : BasePool := (.node gPool8p91_pool91_part_0038
    gPool8p91_pool91_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0041 : BasePool := (.leaf ⟨((5237, 7720, -3616), (6040,
    -6355, -4820), (-6016, 340, -7987)), 3, 3, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0042 : BasePool := (.leaf ⟨((-9965, -580, -680), (196,
    -8845, 4672), (-872, 4640, 8821)), 3, 3, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0043 : BasePool := (.node gPool8p91_pool91_part_0041
    gPool8p91_pool91_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0044 : BasePool := (.node gPool8p91_pool91_part_0040
    gPool8p91_pool91_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0045 : BasePool := (.node gPool8p91_pool91_part_0037
    gPool8p91_pool91_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0046 : BasePool := (.leaf ⟨((1939, 7880, -5852), (-9448,
    3115, 1064), (2660, 5320, 8045)), 3, 3,
    19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0047 : BasePool := (.leaf ⟨((-9019, 580, 4292), (3892,
    5435,
    7444), (-1900, 8380, -5125)), 3, 3, 20,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0048 : BasePool := (.node gPool8p91_pool91_part_0046
    gPool8p91_pool91_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0049 : BasePool := (.leaf ⟨((-9043, 4024, 1460), (-1576,
    43,
    -9880), (-3980, -9160, 595)), 3, 4, 20,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0050 : BasePool := (.leaf ⟨((6349, 2768, -7220), (80,
    -9365,
    -3520), (-7732, 2176, -5965)), 3, 4, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0051 : BasePool := (.node gPool8p91_pool91_part_0049
    gPool8p91_pool91_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0052 : BasePool := (.node gPool8p91_pool91_part_0048
    gPool8p91_pool91_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0053 : BasePool := (.leaf ⟨((2827, 8264, -4880), (7736,
    -4973, -3940), (-5680, -2660, -7795)), 3,
    4, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0054 : BasePool := (.leaf ⟨((-6635, -2416, -7088), (5680,
    -7795, -2660), (-4880, -5788, 6541)), 3, 5,
    4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0055 : BasePool := (.node gPool8p91_pool91_part_0053
    gPool8p91_pool91_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0056 : BasePool := (.leaf ⟨((7085, 3016, -6388), (-4280,
    -5365, -7280), (-5620, 7888, -2509)), 3,
    6, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0057 : BasePool := (.leaf ⟨((5075, -812, -8584), (-7700,
    -4909, -4088), (-3880, 8680, -3115)), 3, 6, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0058 : BasePool := (.node gPool8p91_pool91_part_0056
    gPool8p91_pool91_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0059 : BasePool := (.node gPool8p91_pool91_part_0055
    gPool8p91_pool91_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0060 : BasePool := (.node gPool8p91_pool91_part_0052
    gPool8p91_pool91_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0061 : BasePool := (.node gPool8p91_pool91_part_0045
    gPool8p91_pool91_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0062 : BasePool := (.node gPool8p91_pool91_part_0030
    gPool8p91_pool91_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0063 : BasePool := (.leaf ⟨((4805, 5620, 6740), (-7780,
    -827, 6236),
    (4060, -8236, 3973)), 3, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0064 : BasePool := (.leaf ⟨((5995, 7568, -2624), (-6160,
    6451, 4532), (5120,
    -1100, 8525)), 3, 6, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0065 : BasePool := (.node gPool8p91_pool91_part_0063
    gPool8p91_pool91_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0066 : BasePool := (.leaf ⟨((5165, 8536, -748), (-5720,
    4085, 7120), (6380,
    -3248, 6989)), 3, 6, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0067 : BasePool := (.leaf ⟨((-6125, -5380, -5800), (5884,
    1805, -7888), (5288,
    -8240, 2059)), 4, 2, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0068 : BasePool := (.node gPool8p91_pool91_part_0066
    gPool8p91_pool91_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0069 : BasePool := (.node gPool8p91_pool91_part_0065
    gPool8p91_pool91_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0070 : BasePool := (.leaf ⟨((-4165, -8180, -3980), (8452,
    -1861,
    -5020), (3364, -5452, 7685)), 4, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0071 : BasePool := (.leaf ⟨((6805, 1760, -7120), (7328,
    -1229,
    6700), (304, -9772, -2125)), 4, 4, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0072 : BasePool := (.node gPool8p91_pool91_part_0070
    gPool8p91_pool91_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0073 : BasePool := (.leaf ⟨((-9605, 1940, -2020), (2428,
    2171, -9460), (-1396, -9572, -2555)), 4, 4, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0074 : BasePool := (.leaf ⟨((-5075, -7192, -4756), (-200,
    -5419, 8408), (-8620, 4360, 2605)), 4, 5, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0075 : BasePool := (.node gPool8p91_pool91_part_0073
    gPool8p91_pool91_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0076 : BasePool := (.node gPool8p91_pool91_part_0072
    gPool8p91_pool91_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0077 : BasePool := (.node gPool8p91_pool91_part_0069
    gPool8p91_pool91_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0078 : BasePool := (.leaf ⟨((-7885,
    -5972, 1504), (-980, 3629, 9272), (-6080, 7160, -3445)), 4, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0079 : BasePool := (.leaf ⟨((-2245, -5180,
    8260), (3500, 7483, 5644), (-9100, 4156, 133)), 4, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0080 : BasePool := (.node gPool8p91_pool91_part_0078
    gPool8p91_pool91_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0081 : BasePool := (.leaf ⟨((4165, -4468,
    -7924), (6820, 7301, -532), (6020, -5180, 6085)), 4, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0082 : BasePool := (.leaf ⟨((-5645, -6244, 5408),
    (-5020, 7795, 3760), (-6560, -592, -7531)), 4, 5, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0083 : BasePool := (.node gPool8p91_pool91_part_0081
    gPool8p91_pool91_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0084 : BasePool := (.node gPool8p91_pool91_part_0080
    gPool8p91_pool91_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0085 : BasePool := (.leaf ⟨((7795,
    -5020, -3760), (-1180, 4717, -8744), (6160, 7256, 3083)), 4, 5, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0086 : BasePool := (.leaf ⟨((7675, 4388,
    -4684), (3500, 3259, 8788), (5380, -8380, 965)), 4, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0087 : BasePool := (.node gPool8p91_pool91_part_0085
    gPool8p91_pool91_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0088 : BasePool := (.leaf ⟨((-9395, 944,
    3308), (-2320, 5365, -8120), (-2540, -8392, -4819)), 4, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0089 : BasePool := (.leaf ⟨((7795, -6268,
    224), (-6140, -7699, -1768), (1280, 1240, -9845)), 4, 6, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0090 : BasePool := (.node gPool8p91_pool91_part_0088
    gPool8p91_pool91_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0091 : BasePool := (.node gPool8p91_pool91_part_0087
    gPool8p91_pool91_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0092 : BasePool := (.node gPool8p91_pool91_part_0084
    gPool8p91_pool91_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0093 : BasePool := (.node gPool8p91_pool91_part_0077
    gPool8p91_pool91_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0094 : BasePool := (.leaf ⟨((-1595, -5044, 8492), (580,
    -8635, -5020), (9860, -308, 1669)), 4, 6, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0095 : BasePool := (.leaf ⟨((-4805, 3788, 7916), (-8540,
    59,
    -5212), (-2020, -9260, 3205)), 4, 6, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0096 : BasePool := (.node gPool8p91_pool91_part_0094
    gPool8p91_pool91_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0097 : BasePool := (.leaf ⟨((-5075, -8120, 2900), (-8584,
    5075, -812), (-812, -2900, -9541)), 2, 2, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0098 : BasePool := (.leaf ⟨((-4915, -4880, -7220),
    (-1280,
    -7795, 6140), (-8620, 3940, 3205)), 4, 0, 6,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0099 : BasePool := (.node gPool8p91_pool91_part_0097
    gPool8p91_pool91_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0100 : BasePool := (.node gPool8p91_pool91_part_0096
    gPool8p91_pool91_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0101 : BasePool := (.leaf ⟨((3445, -8480, -4040), (8576,
    4595, -2332), (3832, -2660, 8851)),
    1, 2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0102 : BasePool := (.leaf ⟨((2125, 7120, 6700), (-304,
    -6805, 7328), (9772, -1760, -1229)), 1, 2,
    11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0103 : BasePool := (.node gPool8p91_pool91_part_0101
    gPool8p91_pool91_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0104 : BasePool := (.leaf ⟨((9349, -3500, -668), (3268,
    7675, 5524), (-1420, -5380, 8315)), 1,
    2, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0105 : BasePool := (.leaf ⟨((571, -6740, 7372), (9628,
    -1595, -2204), (2660, 7220, 6395)), 1, 3, 6,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0106 : BasePool := (.node gPool8p91_pool91_part_0104
    gPool8p91_pool91_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0107 : BasePool := (.node gPool8p91_pool91_part_0103
    gPool8p91_pool91_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0108 : BasePool := (.node gPool8p91_pool91_part_0100
    gPool8p91_pool91_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0109 : BasePool := (.leaf ⟨((9925, 1156, 508), (-620,
    955,
    9940), (1100, -9892,
    1019)), 1, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0110 : BasePool := (.leaf ⟨((-4085, -4880, -7720), (304,
    -8525, 5228), (-9128, 1900,
    3629)), 2, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0111 : BasePool := (.node gPool8p91_pool91_part_0109
    gPool8p91_pool91_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0112 : BasePool := (.leaf ⟨((365, 9820, -1880), (-9764,
    755,
    2048), (2152, 1760,
    9611)), 4, 2, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0113 : BasePool := (.leaf ⟨((7685, -4220, -4820), (4756,
    -1285, 8708), (-4292, -8980,
    1019)), 4, 2, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0114 : BasePool := (.node gPool8p91_pool91_part_0112
    gPool8p91_pool91_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0115 : BasePool := (.node gPool8p91_pool91_part_0111
    gPool8p91_pool91_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0116 : BasePool := (.leaf ⟨((-955, 9820, 1660), (9716,
    1285,
    -2012),
    (-2188, 1420, -9659)), 4, 2, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0117 : BasePool := (.leaf ⟨((-1453, 7720, 6196), (9800,
    2005, -200),
    (-1396, 6040, -7853)), 4, 2, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0118 : BasePool := (.node gPool8p91_pool91_part_0116
    gPool8p91_pool91_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0119 : BasePool := (.leaf ⟨((2555, 9580, -1340), (-8516,
    2885,
    4388), (4588, 20, 8891)), 4, 3, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0120 : BasePool := (.leaf ⟨((-4085, -7720, 4880), (-2264,
    6035, 7652),
    (-8848, 2020, -4211)), 4, 3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0121 : BasePool := (.node gPool8p91_pool91_part_0119
    gPool8p91_pool91_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0122 : BasePool := (.node gPool8p91_pool91_part_0118
    gPool8p91_pool91_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0123 : BasePool := (.node gPool8p91_pool91_part_0115
    gPool8p91_pool91_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0124 : BasePool := (.node gPool8p91_pool91_part_0108
    gPool8p91_pool91_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0125 : BasePool := (.node gPool8p91_pool91_part_0093
    gPool8p91_pool91_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0126 : BasePool := (.node gPool8p91_pool91_part_0062
    gPool8p91_pool91_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0127 : BasePool := (.leaf ⟨((-8051, 4960, -3268), (-3968,
    -395, 9176), (4420, 8680, 2285)), 2, 2, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0128 : BasePool := (.leaf ⟨((7987, 5684, -2000), (-1484,
    -1363, -9800), (-5840, 8120, -245)), 3, 4, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0129 : BasePool := (.node gPool8p91_pool91_part_0127
    gPool8p91_pool91_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0130 : BasePool := (.leaf ⟨((5965, -76, 8032), (7220,
    4435,
    -5320), (-3520, 8968, 2699)), 3, 5, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0131 : BasePool := (.leaf ⟨((-2165, -4480, -8680), (4256,
    -8435, 3292), (-8792, -2980, 3731)), 4, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0132 : BasePool := (.node gPool8p91_pool91_part_0130
    gPool8p91_pool91_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0133 : BasePool := (.node gPool8p91_pool91_part_0129
    gPool8p91_pool91_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0134 : BasePool := (.leaf ⟨((-1715, -8780, -4480), (9580,
    -2555, 1340), (-2320, -4060, 8845)), 2, 0, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0135 : BasePool := (.leaf ⟨((5771, -6520, -4928), (-6728,
    -365, -7396), (4640, 7580, -4595)), 2, 3, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0136 : BasePool := (.node gPool8p91_pool91_part_0134
    gPool8p91_pool91_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0137 : BasePool := (.leaf ⟨((-245, -6640, 7480), (10000,
    -13, 316), (-200, 7484, 6637)), 3, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0138 : BasePool := (.leaf ⟨((8845, 4640, -580), (-32,
    1301,
    9920), (4676, -8768, 1165)), 4, 4, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0139 : BasePool := (.node gPool8p91_pool91_part_0137
    gPool8p91_pool91_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0140 : BasePool := (.node gPool8p91_pool91_part_0136
    gPool8p91_pool91_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0141 : BasePool := (.node gPool8p91_pool91_part_0133
    gPool8p91_pool91_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0142 : BasePool := (.leaf ⟨((-4805, -8660, 1420), (8540,
    -4987, -1516), (2020, 484, 9787)), 1, 5,
    21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0143 : BasePool := (.leaf ⟨((6931, -580, -7192), (4292,
    -7685, 4756), (-5800, -6380, -5075)), 4, 2, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0144 : BasePool := (.node gPool8p91_pool91_part_0142
    gPool8p91_pool91_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0145 : BasePool := (.leaf ⟨((8837, -3700, -2884), (-260,
    5755, -8180), (4684, 7300, 4987)), 1, 2, 10,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0146 : BasePool := (.leaf ⟨((-7661, -5720, -2948),
    (-6248,
    5515, 5536), (-1540, 6080, -7795)), 1, 2, 23,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0147 : BasePool := (.node gPool8p91_pool91_part_0145
    gPool8p91_pool91_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0148 : BasePool := (.node gPool8p91_pool91_part_0144
    gPool8p91_pool91_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0149 : BasePool := (.leaf ⟨((1165, -4676, -8768), (580,
    8845, -4640), (9920, 32, 1301)), 1,
    5, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0150 : BasePool := (.leaf ⟨((4525, 5452, -7064), (-3700,
    -6061, -7048), (-8120, 5800, -725)), 1, 5,
    10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0151 : BasePool := (.node gPool8p91_pool91_part_0149
    gPool8p91_pool91_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0152 : BasePool := (.leaf ⟨((965, -724, 9932), (-9020,
    4165,
    1180), (-4220, -9068, -251)), 1, 6,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0153 : BasePool := (.leaf ⟨((5491, 7120, 4388), (7312,
    -6635, 1616), (4060, 2320, -8845)), 2, 2, 21,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0154 : BasePool := (.node gPool8p91_pool91_part_0152
    gPool8p91_pool91_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0155 : BasePool := (.node gPool8p91_pool91_part_0151
    gPool8p91_pool91_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0156 : BasePool := (.node gPool8p91_pool91_part_0148
    gPool8p91_pool91_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0157 : BasePool := (.node gPool8p91_pool91_part_0141
    gPool8p91_pool91_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0158 : BasePool := (.leaf ⟨((5365, -6728, -5104), (7480,
    979, 6572), (-3920,
    -7340, 5555)), 2, 5, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0159 : BasePool := (.leaf ⟨((5995, -8000, -400), (5120,
    3443, 7876), (-6160, -4924,
    6157)), 2, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0160 : BasePool := (.node gPool8p91_pool91_part_0158
    gPool8p91_pool91_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0161 : BasePool := (.leaf ⟨((-9205, -1880, 3440), (-2776,
    9325, -2332), (-2768,
    -3100, -9101)), 3, 3, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0162 : BasePool := (.leaf ⟨((7675, 6356, 892), (-3620,
    5435,
    -7580), (-5300, 5492,
    6469)), 3, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0163 : BasePool := (.node gPool8p91_pool91_part_0161
    gPool8p91_pool91_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0164 : BasePool := (.node gPool8p91_pool91_part_0160
    gPool8p91_pool91_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0165 : BasePool := (.leaf ⟨((6779, -2180, -7028), (-6028,
    3835, -7004),
    (4220, 8980, 1285)), 4, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0166 : BasePool := (.leaf ⟨((-5515, -680, 8320), (-8296,
    1555, -5372), (-928,
    -9860, -1421)), 4, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0167 : BasePool := (.node gPool8p91_pool91_part_0165
    gPool8p91_pool91_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0168 : BasePool := (.leaf ⟨((9541, 812, 2900), (1540,
    -9595,
    -2380), (2588,
    2716, -9275)), 4, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0169 : BasePool := (.leaf ⟨((5947, 6460, -4796), (-6860,
    955, -7220), (-4204, 7580,
    4997)), 1, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0170 : BasePool := (.node gPool8p91_pool91_part_0168
    gPool8p91_pool91_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0171 : BasePool := (.node gPool8p91_pool91_part_0167
    gPool8p91_pool91_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0172 : BasePool := (.node gPool8p91_pool91_part_0164
    gPool8p91_pool91_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0173 : BasePool := (.leaf ⟨((-755, -9860, -1520), (-8572,
    1421,
    -4960), (5104, 928, -8555)), 1, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0174 : BasePool := (.leaf ⟨((-5365, 8120, -2320), (8392,
    4819, -2540),
    (-944, -3308, -9395)), 1, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0175 : BasePool := (.node gPool8p91_pool91_part_0173
    gPool8p91_pool91_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0176 : BasePool := (.leaf ⟨((1555, 7480, -6460), (9656,
    245,
    2608),
    (2108, -6640, -7181)), 2, 2, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0177 : BasePool := (.leaf ⟨((-6955, -5720, -4360),
    (-5320,
    8173, -2236),
    (4840, 764, -8723)), 3, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0178 : BasePool := (.node gPool8p91_pool91_part_0176
    gPool8p91_pool91_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0179 : BasePool := (.node gPool8p91_pool91_part_0175
    gPool8p91_pool91_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0180 : BasePool := (.leaf ⟨((235, 7168, 6976), (-1280,
    -6899,
    7132), (9920, -1060, 755)), 1, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0181 : BasePool := (.leaf ⟨((-6349, -5068, 5840), (-6860,
    205, -7280),
    (3568, -8624, -3605)), 1, 4, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0182 : BasePool := (.node gPool8p91_pool91_part_0180
    gPool8p91_pool91_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0183 : BasePool := (.leaf ⟨((-4987, 8540, -1516), (-8660,
    -4805,
    1420), (484, 2020, 9787)), 1, 2, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0184 : BasePool := (.leaf ⟨((-685, -9880, -1420), (-9976,
    725, -232),
    (332, 1400, -9901)), 1, 3, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0185 : BasePool := (.node gPool8p91_pool91_part_0183
    gPool8p91_pool91_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0186 : BasePool := (.node gPool8p91_pool91_part_0182
    gPool8p91_pool91_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0187 : BasePool := (.node gPool8p91_pool91_part_0179
    gPool8p91_pool91_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0188 : BasePool := (.node gPool8p91_pool91_part_0172
    gPool8p91_pool91_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0189 : BasePool := (.node gPool8p91_pool91_part_0157
    gPool8p91_pool91_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0190 : BasePool := (.leaf ⟨((-6989,
    -3248, -6380), (-400, -8725, 4880), (-7148, 3664, 5965)), 1, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0191 : BasePool := (.leaf ⟨((365, -9976,
    668), (1880, 725, 9800), (-9820, -232, 1901)), 1, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0192 : BasePool := (.node gPool8p91_pool91_part_0190
    gPool8p91_pool91_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0193 : BasePool := (.leaf ⟨((7085, 5288,
    -4684), (4280, -8491, -3112), (-5620, 200, -8275)), 1, 6, 22, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0194 : BasePool := (.leaf ⟨((3595, 8680,
    -3440), (6040, -4973, -6236), (-7120, 164, -7027)), 1, 6, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0195 : BasePool := (.node gPool8p91_pool91_part_0193
    gPool8p91_pool91_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0196 : BasePool := (.node gPool8p91_pool91_part_0192
    gPool8p91_pool91_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0197 : BasePool := (.leaf ⟨((-2605, -6280, -7340),
    (-3560,
    -6443, 6776), (-8980, 4376, -557)), 2, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0198 : BasePool := (.leaf ⟨((-8435, -3164, 4352), (-2980,
    9485, 1120), (-4480, -352, -8939)), 2, 6, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0199 : BasePool := (.node gPool8p91_pool91_part_0197
    gPool8p91_pool91_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0200 : BasePool := (.leaf ⟨((1805, -5312, -8284), (-640,
    8341, -5488), (9820, 1520, 1165)), 3, 6, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0201 : BasePool := (.leaf ⟨((-8459, 3440, 4088), (3088,
    9395, -1516), (-4360, -20, -9005)), 4, 2, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0202 : BasePool := (.node gPool8p91_pool91_part_0200
    gPool8p91_pool91_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0203 : BasePool := (.node gPool8p91_pool91_part_0199
    gPool8p91_pool91_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0204 : BasePool := (.node gPool8p91_pool91_part_0196
    gPool8p91_pool91_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0205 : BasePool := (.leaf ⟨((3731, 1180, 9208), (-1508,
    -9715, 1856), (9160, -2080, -3445)), 4, 2,
    6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0206 : BasePool := (.leaf ⟨((3221, 4672, 8240), (8320,
    2765,
    -4820), (-4528, 8404, -2995)), 3, 4, 2,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0207 : BasePool := (.node gPool8p91_pool91_part_0205
    gPool8p91_pool91_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0208 : BasePool := (.leaf ⟨((-9975, -630, -450), (18,
    5625,
    -8274), (774, -8250, -5607)), 0, 3, 5,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0209 : BasePool := (.leaf ⟨((8505, 4470, -2790), (-5250,
    7641, -3762), (450, 4662, 8841)), 0, 5, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0210 : BasePool := (.node gPool8p91_pool91_part_0208
    gPool8p91_pool91_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0211 : BasePool := (.node gPool8p91_pool91_part_0207
    gPool8p91_pool91_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0212 : BasePool := (.leaf ⟨((5845, 6472, -4904), (3160,
    -7379, -5972), (-7480, 1940, -6355)), 1, 5,
    2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0213 : BasePool := (.leaf ⟨((-9325, -3620, -200), (356,
    -365, -9992), (3608, -9320, 469)), 4, 2, 21,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0214 : BasePool := (.node gPool8p91_pool91_part_0212
    gPool8p91_pool91_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0215 : BasePool := (.leaf ⟨((8275, -4684, -3112), (-5620,
    -7085, -4280), (-200, 5288, -8491)), 4, 5,
    2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0216 : BasePool := (.leaf ⟨((-3245, 4760, 8180), (-7400,
    -6667, 944), (5900, -5744, 5683)), 4, 5, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0217 : BasePool := (.node gPool8p91_pool91_part_0215
    gPool8p91_pool91_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0218 : BasePool := (.node gPool8p91_pool91_part_0214
    gPool8p91_pool91_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0219 : BasePool := (.node gPool8p91_pool91_part_0211
    gPool8p91_pool91_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0220 : BasePool := (.node gPool8p91_pool91_part_0204
    gPool8p91_pool91_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0221 : BasePool := (.leaf ⟨((7445, 6016, -2912), (1280,
    2995, 9460), (6560,
    -7412, 1459)), 4, 5, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0222 : BasePool := (.leaf ⟨((-9515, -1624, -2632), (3080,
    -4205, -8540), (280,
    -8932, 4499)), 4, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0223 : BasePool := (.node gPool8p91_pool91_part_0221
    gPool8p91_pool91_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0224 : BasePool := (.leaf ⟨((5075, -8120, -2900), (6776,
    1675, 7168), (-5332,
    -5600, 6349)), 4, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0225 : BasePool := (.leaf ⟨((-5675, -5992, -5656),
    (-1400,
    7469, -6508), (8120,
    -2900, -5075)), 4, 5, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0226 : BasePool := (.node gPool8p91_pool91_part_0224
    gPool8p91_pool91_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0227 : BasePool := (.node gPool8p91_pool91_part_0223
    gPool8p91_pool91_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0228 : BasePool := (.leaf ⟨((4887, 8730, 66), (2034,
    -1065,
    -9738), (-8490, 4770, -2295)), 0, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0229 : BasePool := (.leaf ⟨((1723, 620, 9836), (-9820,
    955,
    1660),
    (-836, -9940, 773)), 4, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0230 : BasePool := (.node gPool8p91_pool91_part_0228
    gPool8p91_pool91_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0231 : BasePool := (.leaf ⟨((8075, -5312, 2584), (5600,
    5491, -6212),
    (1880, 6460, 7405)), 4, 5, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0232 : BasePool := (.leaf ⟨((-59, 9988, 580), (7700,
    -325,
    6380), (6388, 484,
    -7685)), 1, 1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0233 : BasePool := (.node gPool8p91_pool91_part_0231
    gPool8p91_pool91_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0234 : BasePool := (.node gPool8p91_pool91_part_0230
    gPool8p91_pool91_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0235 : BasePool := (.node gPool8p91_pool91_part_0227
    gPool8p91_pool91_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0236 : BasePool := (.leaf ⟨((7955, 6020, -760), (5636,
    -7795,
    -2752), (-2248, 1760, -9589)), 1, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0237 : BasePool := (.leaf ⟨((7531, -6560, 592), (5408,
    5645,
    -6244),
    (3760, 5020, 7795)), 1, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0238 : BasePool := (.node gPool8p91_pool91_part_0236
    gPool8p91_pool91_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0239 : BasePool := (.leaf ⟨((-6349, 7340, 2432), (-5932,
    -2605,
    -7624), (-4960, -6280, 6005)), 1, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0240 : BasePool := (.leaf ⟨((-3973, 9164, -580), (8764,
    3973,
    2740), (2740, 580, -9605)), 1, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0241 : BasePool := (.node gPool8p91_pool91_part_0239
    gPool8p91_pool91_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0242 : BasePool := (.node gPool8p91_pool91_part_0238
    gPool8p91_pool91_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0243 : BasePool := (.leaf ⟨((-1229, -7328, 6700),
    (-1760, 6805, 7120), (-9772, -304, -2125)), 1, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0244 : BasePool := (.leaf ⟨((-7379, 472, -6740), (-6520,
    -3115, 6920), (-1772, 9496, 2605)), 1, 4, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0245 : BasePool := (.node gPool8p91_pool91_part_0243
    gPool8p91_pool91_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0246 : BasePool := (.leaf ⟨((5125, 7900, 3380), (3508,
    1669, -9220), (-7844, 5908, -1915)), 2, 1, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0247 : BasePool := (.leaf ⟨((955, -6860, 7220), (5468,
    -5701,
    -6140), (8324, 4532, 3205)), 2, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0248 : BasePool := (.node gPool8p91_pool91_part_0246
    gPool8p91_pool91_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0249 : BasePool := (.node gPool8p91_pool91_part_0245
    gPool8p91_pool91_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0250 : BasePool := (.node gPool8p91_pool91_part_0242
    gPool8p91_pool91_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0251 : BasePool := (.node gPool8p91_pool91_part_0235
    gPool8p91_pool91_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0252 : BasePool := (.node gPool8p91_pool91_part_0220
    gPool8p91_pool91_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0253 : BasePool := (.node gPool8p91_pool91_part_0189
    gPool8p91_pool91_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0254 : BasePool := (.node gPool8p91_pool91_part_0126
    gPool8p91_pool91_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0255 : BasePool := (.leaf ⟨((965, 4220, -9020), (-9932,
    -251, -1180), (-724, 9068, 4165)), 2, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0256 : BasePool := (.leaf ⟨((-4045, 6380, -6560), (-4204,
    5075, 7528), (8128, 5800, 629)), 2, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0257 : BasePool := (.node gPool8p91_pool91_part_0255
    gPool8p91_pool91_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0258 : BasePool := (.leaf ⟨((8627, 4880, -1364), (560,
    -3595, -9320), (-5036, 7960, -3373)), 2, 2, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0259 : BasePool := (.leaf ⟨((-9083, 4180, 356), (-2660,
    -6395, 7220), (3244, 6460, 6917)), 2, 2, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0260 : BasePool := (.node gPool8p91_pool91_part_0258
    gPool8p91_pool91_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0261 : BasePool := (.node gPool8p91_pool91_part_0257
    gPool8p91_pool91_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0262 : BasePool := (.leaf ⟨((2411, -4000, 8848), (9248,
    3725, -836), (-2960, 8380, 4595)), 2, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0263 : BasePool := (.leaf ⟨((8747, 4280, 2296), (1240,
    2605,
    -9580), (-4696, 8660, 1747)), 2, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0264 : BasePool := (.node gPool8p91_pool91_part_0262
    gPool8p91_pool91_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0265 : BasePool := (.leaf ⟨((7301, -6820, 532), (4468,
    4165,
    -7924), (5180, 6020, 6085)), 2, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0266 : BasePool := (.leaf ⟨((6005,
    -6280, 4960), (7624, 2605, -5932), (2432, 7340, 6349)), 2, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0267 : BasePool := (.node gPool8p91_pool91_part_0265
    gPool8p91_pool91_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0268 : BasePool := (.node gPool8p91_pool91_part_0264
    gPool8p91_pool91_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0269 : BasePool := (.node gPool8p91_pool91_part_0261
    gPool8p91_pool91_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0270 : BasePool := (.leaf ⟨((-1525, 8600, -4880), (6248,
    -2989, -7220), (-7664, -4148, -4915)), 2, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0271 : BasePool := (.leaf ⟨((9275, -3700, -620), (-3748,
    -9211, -1100), (-164, 1252, -9925)), 2, 4, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0272 : BasePool := (.node gPool8p91_pool91_part_0270
    gPool8p91_pool91_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0273 : BasePool := (.leaf ⟨((-3595, 560, -9320), (-9008,
    2419, 3620), (2456, 9692, -365)), 2, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0274 : BasePool := (.leaf ⟨((-1363, 5684, -8120), (-9716,
    -2387, -40), (-1960, 7880, 5845)), 2, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0275 : BasePool := (.node gPool8p91_pool91_part_0273
    gPool8p91_pool91_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0276 : BasePool := (.node gPool8p91_pool91_part_0272
    gPool8p91_pool91_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0277 : BasePool := (.leaf ⟨((7675, -6356, -892), (3620,
    5435, -7580), (5300, 5492, 6469)), 2, 6, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0278 : BasePool := (.leaf ⟨((-3347, 6920, -6404), (680,
    6955, 7160), (9404, 1960, -2797)), 3, 3, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0279 : BasePool := (.node gPool8p91_pool91_part_0277
    gPool8p91_pool91_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0280 : BasePool := (.leaf ⟨((-7483, -5180, -4156),
    (-3500,
    -2245, 9100), (-5644, 8260, -133)), 3, 3, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0281 : BasePool := (.leaf ⟨((-109, 6520, -7588), (1912,
    -7435, -6416), (-9820, -1520, -1165)), 3, 3, 22,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0282 : BasePool := (.node gPool8p91_pool91_part_0280
    gPool8p91_pool91_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0283 : BasePool := (.node gPool8p91_pool91_part_0279
    gPool8p91_pool91_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0284 : BasePool := (.node gPool8p91_pool91_part_0276
    gPool8p91_pool91_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0285 : BasePool := (.node gPool8p91_pool91_part_0269
    gPool8p91_pool91_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0286 : BasePool := (.leaf ⟨((2699, -9632, 200), (-8000,
    -2125, 5620),
    (-5368, -1676, -8275)), 3, 4, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0287 : BasePool := (.leaf ⟨((8051, -3968, -4420), (4960,
    395, 8680),
    (-3268, -9176, 2285)), 3, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0288 : BasePool := (.node gPool8p91_pool91_part_0286
    gPool8p91_pool91_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0289 : BasePool := (.leaf ⟨((6931, 4292, 5800), (5380,
    2285,
    -8120),
    (-4808, 8744, -725)), 3, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0290 : BasePool := (.leaf ⟨((9709, 1412, -1960), (-700,
    -6125, -7880),
    (-2312, 7784, -5845)), 4, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0291 : BasePool := (.node gPool8p91_pool91_part_0289
    gPool8p91_pool91_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0292 : BasePool := (.node gPool8p91_pool91_part_0288
    gPool8p91_pool91_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0293 : BasePool := (.leaf ⟨((-6149, -2332, -7540), (7700,
    325, -6380), (1732, -9724, 1595)), 4, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0294 : BasePool := (.leaf ⟨((-6349, 5068, -5840), (6860,
    205,
    -7280), (-3568, -8624, -3605)), 4, 1, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0295 : BasePool := (.node gPool8p91_pool91_part_0293
    gPool8p91_pool91_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0296 : BasePool := (.leaf ⟨((-6035, 2780, -7480), (-4964,
    6035, 6248), (6248, 7480, -2261)), 4, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0297 : BasePool := (.leaf ⟨((-3973, 580, -9164), (2740,
    9605,
    -580), (8764, -2740, -3973)), 4, 2, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0298 : BasePool := (.node gPool8p91_pool91_part_0296
    gPool8p91_pool91_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0299 : BasePool := (.node gPool8p91_pool91_part_0295
    gPool8p91_pool91_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0300 : BasePool := (.node gPool8p91_pool91_part_0292
    gPool8p91_pool91_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0301 : BasePool := (.leaf ⟨((-9659, -1420,
    -2188), (-2012, -1285, 9716), (-1660, 9820, 955)), 4, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0302 : BasePool := (.leaf ⟨((5933, -20, 8056),
    (-3500, 9005, 2600), (-7256, -4360, 5333)), 4, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0303 : BasePool := (.node gPool8p91_pool91_part_0301
    gPool8p91_pool91_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0304 : BasePool := (.leaf ⟨((773, 9460, -3164),
    (-3940, 3205, 8620), (9164, 580, 3973)), 4, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0305 : BasePool := (.leaf ⟨((-3445, 3832, -8576), (4040,
    8851, 2332), (8480, -2660, -4595)), 4, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0306 : BasePool := (.node gPool8p91_pool91_part_0304
    gPool8p91_pool91_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0307 : BasePool := (.node gPool8p91_pool91_part_0303
    gPool8p91_pool91_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0308 : BasePool := (.leaf ⟨((-6955, 6712,
    2584), (-4840, -1709, -8588), (-5320, -7220, 4435)), 4, 6, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0309 : BasePool := (.leaf ⟨((6955, 5320,
    4840), (-6920, 3115, 6520), (1960, -7880, 5845)), 1, 0, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0310 : BasePool := (.node gPool8p91_pool91_part_0308
    gPool8p91_pool91_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0311 : BasePool := (.leaf ⟨((-1767, 4194,
    8910), (-5130, 7335, -4470), (-8406, -5358, 855)), 0, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0312 : BasePool := (.leaf ⟨((-1595, 7540,
    -6380), (-7540, 3245, 5720), (6380, 5720, 5165)), 1, 0, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0313 : BasePool := (.node gPool8p91_pool91_part_0311
    gPool8p91_pool91_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0314 : BasePool := (.node gPool8p91_pool91_part_0310
    gPool8p91_pool91_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0315 : BasePool := (.node gPool8p91_pool91_part_0307
    gPool8p91_pool91_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0316 : BasePool := (.node gPool8p91_pool91_part_0300
    gPool8p91_pool91_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0317 : BasePool := (.node gPool8p91_pool91_part_0285
    gPool8p91_pool91_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0318 : BasePool := (.leaf ⟨((-8645, -1460, -4820), (3748,
    -8261, -4220), (-3364, -5452, 7685)), 1,
    1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0319 : BasePool := (.leaf ⟨((7571, -3172, 5720), (6500,
    2675, -7120), (728, 9104, 4085)), 1, 1, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0320 : BasePool := (.node gPool8p91_pool91_part_0318
    gPool8p91_pool91_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0321 : BasePool := (.leaf ⟨((4147, -304, 9100), (-5104,
    8203, 2600), (-7540, -5720, 3245)), 3, 1,
    10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0322 : BasePool := (.leaf ⟨((8557, 4376, -2780), (3224,
    -8693, -3760), (-4060, 2320, -8845)), 3, 1, 20,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0323 : BasePool := (.node gPool8p91_pool91_part_0321
    gPool8p91_pool91_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0324 : BasePool := (.node gPool8p91_pool91_part_0320
    gPool8p91_pool91_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0325 : BasePool := (.leaf ⟨((-3445, 4360, -8320), (568,
    -8749, -4820), (-9376, -2132,
    2765)), 3, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0326 : BasePool := (.leaf ⟨((5365, -7280, -4280), (5104,
    6835, -5228), (6728, 620, 7379)),
    1, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0327 : BasePool := (.node gPool8p91_pool91_part_0325
    gPool8p91_pool91_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0328 : BasePool := (.leaf ⟨((5893, -2540, -7676), (7300,
    5755, 3700), (3476, -7780, 5243)),
    1, 2, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0329 : BasePool := (.leaf ⟨((-7015, -230, -7130), (1978,
    9545, -2254), (6854, -2990, -6647)), 4, 3,
    0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0330 : BasePool := (.node gPool8p91_pool91_part_0328
    gPool8p91_pool91_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0331 : BasePool := (.node gPool8p91_pool91_part_0327
    gPool8p91_pool91_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0332 : BasePool := (.node gPool8p91_pool91_part_0324
    gPool8p91_pool91_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0333 : BasePool := (.leaf ⟨((8845, -1340, 4480), (-4060,
    2555, 8780), (-2320,
    -9580, 1715)), 1, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0334 : BasePool := (.leaf ⟨((-4915, 7220, 4880), (8620,
    3205, 3940), (1280, 6140,
    -7795)), 1, 0, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0335 : BasePool := (.node gPool8p91_pool91_part_0333
    gPool8p91_pool91_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0336 : BasePool := (.leaf ⟨((3177, -9486, -150), (-8730,
    -2985, 3870), (-3714,
    -1098, -9225)), 0, 4, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0337 : BasePool := (.leaf ⟨((-6395, 4180, 6460), (-7676,
    -2885, -5732), (-532,
    -8620, 5051)), 1, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0338 : BasePool := (.node gPool8p91_pool91_part_0336
    gPool8p91_pool91_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0339 : BasePool := (.node gPool8p91_pool91_part_0335
    gPool8p91_pool91_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0340 : BasePool := (.leaf ⟨((1595, -9820, -1060), (-8236,
    -1915,
    5348), (-5452, 20, -8389)), 1, 3, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0341 : BasePool := (.leaf ⟨((1805, 9248, -3364), (-9440,
    661, -3248),
    (-2780, 3760, 8845)), 1, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0342 : BasePool := (.node gPool8p91_pool91_part_0340
    gPool8p91_pool91_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0343 : BasePool := (.leaf ⟨((-595, -9160, 3980), (-9880,
    -43, -1576),
    (1460, -4024, -9043)), 1, 6, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0344 : BasePool := (.leaf ⟨((4309, -8680, 2488), (-6712,
    -1235, 7316),
    (-6040, -4820, -6355)), 3, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0345 : BasePool := (.node gPool8p91_pool91_part_0343
    gPool8p91_pool91_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0346 : BasePool := (.node gPool8p91_pool91_part_0342
    gPool8p91_pool91_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0347 : BasePool := (.node gPool8p91_pool91_part_0339
    gPool8p91_pool91_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0348 : BasePool := (.node gPool8p91_pool91_part_0332
    gPool8p91_pool91_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0349 : BasePool := (.leaf ⟨((371, -8228,
    -5680), (7900, 3725, -4880), (6128, -4304, 6635)), 3, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0350 : BasePool := (.leaf ⟨((-6355, 6040,
    -4820), (-2488, 4309, 8680), (7316, 6712, -1235)), 4, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0351 : BasePool := (.node gPool8p91_pool91_part_0349
    gPool8p91_pool91_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0352 : BasePool := (.leaf ⟨((1715, 9712,
    1684), (2320, -2059, 9512), (9580, -1240, -2605)), 4, 6, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0353 : BasePool := (.leaf ⟨((2995, 1280, 9460),
    (6016, 7445, -2912), (-7412, 6560, 1459)), 3, 2, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0354 : BasePool := (.node gPool8p91_pool91_part_0352
    gPool8p91_pool91_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0355 : BasePool := (.node gPool8p91_pool91_part_0351
    gPool8p91_pool91_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0356 : BasePool := (.leaf ⟨((-6317, 4556,
    6280), (-7756, -3917, -4960), (200, -8000, 6005)), 3, 4, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0357 : BasePool := (.leaf ⟨((-9101, -3100,
    2768), (2332, -9325, -2776), (3440, -1880, 9205)), 4, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0358 : BasePool := (.node gPool8p91_pool91_part_0356
    gPool8p91_pool91_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0359 : BasePool := (.leaf ⟨((2005,
    7720, 6040), (-9800, 1453, 1396), (200, -6196, 7853)), 1, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0360 : BasePool := (.leaf ⟨((4435, 7220,
    5320), (7220, -6395, 2660), (5320, 2660, -8045)), 3, 0, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0361 : BasePool := (.node gPool8p91_pool91_part_0359
    gPool8p91_pool91_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0362 : BasePool := (.node gPool8p91_pool91_part_0358
    gPool8p91_pool91_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0363 : BasePool := (.node gPool8p91_pool91_part_0355
    gPool8p91_pool91_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0364 : BasePool := (.leaf ⟨((-6955, -5720, 4360), (-5320,
    8173, 2236), (-4840, -764, -8723)), 4, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0365 : BasePool := (.leaf ⟨((-499, -2660, -9632), (8932,
    4205, -1624), (4480, -8680, 2165)), 4, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0366 : BasePool := (.node gPool8p91_pool91_part_0364
    gPool8p91_pool91_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0367 : BasePool := (.leaf ⟨((-7493, -1420, -6476),
    (-4700,
    -5755, 6700), (-4676, 8060, 3643)), 3, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0368 : BasePool := (.leaf ⟨((-5299, -8480, 332), (8032,
    -4885, 3424), (-2740, 2080, 9395)), 3, 3, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0369 : BasePool := (.node gPool8p91_pool91_part_0367
    gPool8p91_pool91_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0370 : BasePool := (.node gPool8p91_pool91_part_0366
    gPool8p91_pool91_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0371 : BasePool := (.leaf ⟨((4165, -8092, 4156), (2380,
    5381, 8092), (-8780, -2380, 4165)), 3, 6,
    5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0372 : BasePool := (.leaf ⟨((-6349, -5840, 5068), (-3568,
    -3605, -8624), (6860, -7280, 205)), 4, 2, 4,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0373 : BasePool := (.node gPool8p91_pool91_part_0371
    gPool8p91_pool91_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0374 : BasePool := (.leaf ⟨((-2995, 1420, -9440), (9484,
    -685, -3112), (-1088, -9880, -1141)), 4, 3,
    8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0375 : BasePool := (.leaf ⟨((6157, -400, -7876), (6160,
    -5995, 5120), (-4924, -8000, -3443)), 4, 3, 22,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0376 : BasePool := (.node gPool8p91_pool91_part_0374
    gPool8p91_pool91_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0377 : BasePool := (.node gPool8p91_pool91_part_0373
    gPool8p91_pool91_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0378 : BasePool := (.node gPool8p91_pool91_part_0370
    gPool8p91_pool91_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0379 : BasePool := (.node gPool8p91_pool91_part_0363
    gPool8p91_pool91_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0380 : BasePool := (.node gPool8p91_pool91_part_0348
    gPool8p91_pool91_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0381 : BasePool := (.node gPool8p91_pool91_part_0317
    gPool8p91_pool91_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0382 : BasePool := (.leaf ⟨((7213, -4984, 4820), (1784,
    -5387, -8240), (6700, 6800, -2995)), 4, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0383 : BasePool := (.leaf ⟨((8837, 4684, -260), (-2884,
    4987,
    -8180), (-3700, 7300, 5755)), 4, 4, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0384 : BasePool := (.node gPool8p91_pool91_part_0382
    gPool8p91_pool91_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0385 : BasePool := (.leaf ⟨((9779, 928, -1900), (-1760,
    8555, -4880), (1172, 5104, 8525)), 3, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0386 : BasePool := (.leaf ⟨((9101, -2020, 3632), (3868,
    7315,
    -5624), (-1520, 6520, 7435)), 1, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0387 : BasePool := (.node gPool8p91_pool91_part_0385
    gPool8p91_pool91_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0388 : BasePool := (.node gPool8p91_pool91_part_0384
    gPool8p91_pool91_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0389 : BasePool := (.leaf ⟨((1675, 9800, 1120),
    (-9352, 1939, -2980), (-3136, -548, 9485)), 3, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0390 : BasePool := (.leaf ⟨((-8203, 4696, -3280),
    (4904, 2797, -8260), (-2960, -8380, -4595)), 3, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0391 : BasePool := (.node gPool8p91_pool91_part_0389
    gPool8p91_pool91_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0392 : BasePool := (.leaf ⟨((-1067, -280,
    9944), (9400, 3245, 1100), (-3256, 9460, -83)), 4, 2, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0393 : BasePool := (.leaf ⟨((7955, -6020, 760),
    (-5636, -7795, -2752), (2248, 1760, -9589)), 4, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0394 : BasePool := (.node gPool8p91_pool91_part_0392
    gPool8p91_pool91_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0395 : BasePool := (.node gPool8p91_pool91_part_0391
    gPool8p91_pool91_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0396 : BasePool := (.node gPool8p91_pool91_part_0388
    gPool8p91_pool91_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0397 : BasePool := (.leaf ⟨((-1229, 6700, -7328), (-9772,
    -2125, -304), (-1760, 7120, 6805)), 1, 3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0398 : BasePool := (.leaf ⟨((6469, 7580, -892), (-5492,
    5435, 6356), (5300, -3620, 7675)), 4, 3, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0399 : BasePool := (.node gPool8p91_pool91_part_0397
    gPool8p91_pool91_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0400 : BasePool := (.leaf ⟨((-2059, 2320, -9512), (-7888,
    5365, 3016), (5800, 8120, 725)), 4, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0401 : BasePool := (.leaf ⟨((-3451, 8468, 4060), (2900,
    5075, -8120), (-8932, -1624, -4205)), 2, 4, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0402 : BasePool := (.node gPool8p91_pool91_part_0400
    gPool8p91_pool91_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0403 : BasePool := (.node gPool8p91_pool91_part_0399
    gPool8p91_pool91_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0404 : BasePool := (.leaf ⟨((5075, -7192, 4756), (-5800,
    -6931, -4292), (6380, -580, -7685)), 2, 6, 19,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0405 : BasePool := (.leaf ⟨((-7015, 230, 7130), (-1978,
    9545, -2254), (-6854, -2990, -6647)), 1, 2, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0406 : BasePool := (.node gPool8p91_pool91_part_0404
    gPool8p91_pool91_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0407 : BasePool := (.leaf ⟨((-1805, 5380, 8240), (2780,
    8315, -4820), (-9440, 1420, -2995)), 2, 0, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0408 : BasePool := (.leaf ⟨((9605, 2540, -1180), (2740,
    -9395, 2080), (-580, -2320, -9715)), 1, 0, 11,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0409 : BasePool := (.node gPool8p91_pool91_part_0407
    gPool8p91_pool91_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0410 : BasePool := (.node gPool8p91_pool91_part_0406
    gPool8p91_pool91_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0411 : BasePool := (.node gPool8p91_pool91_part_0403
    gPool8p91_pool91_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0412 : BasePool := (.node gPool8p91_pool91_part_0396
    gPool8p91_pool91_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0413 : BasePool := (.leaf ⟨((8845, 1340, -4480), (4060,
    2555, 8780), (2320,
    -9580, 1715)), 4, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0414 : BasePool := (.leaf ⟨((6951, 450, -7182), (3510,
    8505,
    3930), (6282, -5250,
    5751)), 0, 2, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0415 : BasePool := (.node gPool8p91_pool91_part_0413
    gPool8p91_pool91_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0416 : BasePool := (.leaf ⟨((6345, -1554, -7578), (6090,
    7047, 3654), (4770, -6930,
    5415)), 0, 6, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0417 : BasePool := (.leaf ⟨((-8315, 3380, -4420), (3380,
    -3245, -8840), (-4420, -8840,
    1555)), 4, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0418 : BasePool := (.node gPool8p91_pool91_part_0416
    gPool8p91_pool91_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0419 : BasePool := (.node gPool8p91_pool91_part_0415
    gPool8p91_pool91_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0420 : BasePool := (.leaf ⟨((6643, 3280, 6724), (3280,
    6805,
    -6560),
    (-6724, 6560, 3443)), 1, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0421 : BasePool := (.leaf ⟨((-5419, 200, 8408), (7192,
    -5075, 4756), (4360,
    8620, 2605)), 1, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0422 : BasePool := (.node gPool8p91_pool91_part_0420
    gPool8p91_pool91_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0423 : BasePool := (.leaf ⟨((-6349, 5840, -5068), (3568,
    -3605, -8624),
    (-6860, -7280, 205)), 1, 3, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0424 : BasePool := (.leaf ⟨((3725, 4880, -7900), (4304,
    6635, 6128), (8228,
    -5680, 371)), 1, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0425 : BasePool := (.node gPool8p91_pool91_part_0423
    gPool8p91_pool91_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0426 : BasePool := (.node gPool8p91_pool91_part_0422
    gPool8p91_pool91_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0427 : BasePool := (.node gPool8p91_pool91_part_0419
    gPool8p91_pool91_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0428 : BasePool := (.leaf ⟨((7547, 1460, 6404), (2180,
    8645,
    -4540), (-6196, 4820, 6203)), 1, 3, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0429 : BasePool := (.leaf ⟨((-3205, 7220, 6140), (-8324,
    955,
    -5468), (-4532, -6860, 5701)), 1, 3, 20, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0430 : BasePool := (.node gPool8p91_pool91_part_0428
    gPool8p91_pool91_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0431 : BasePool := (.leaf ⟨((9227, 2600, 2864), (-1240,
    9005, -4180), (-3664, 3500, 8627)), 1, 3, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0432 : BasePool := (.leaf ⟨((2059, 2320, -9512), (1712,
    9485,
    2684), (9640, -2180, 1555)), 1, 3, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0433 : BasePool := (.node gPool8p91_pool91_part_0431
    gPool8p91_pool91_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0434 : BasePool := (.node gPool8p91_pool91_part_0430
    gPool8p91_pool91_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0435 : BasePool := (.leaf ⟨((4997, -5380, -6796),
    (-4820, 4795, -7340), (7204, 6940, -197)), 1, 3, 23, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0436 : BasePool := (.leaf ⟨((6149, -1732, 7700), (-7540,
    1595, 6380), (-2332, -9724, -325)), 1, 4, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0437 : BasePool := (.node gPool8p91_pool91_part_0435
    gPool8p91_pool91_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0438 : BasePool := (.leaf ⟨((-3115, 9320, 1880), (8312,
    1709, 5300), (4616, 3212, -8275)), 1, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0439 : BasePool := (.leaf ⟨((-6149, 2332, 7540), (-7700,
    325,
    -6380), (-1732, -9724, 1595)), 1, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0440 : BasePool := (.node gPool8p91_pool91_part_0438
    gPool8p91_pool91_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0441 : BasePool := (.node gPool8p91_pool91_part_0437
    gPool8p91_pool91_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0442 : BasePool := (.node gPool8p91_pool91_part_0434
    gPool8p91_pool91_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0443 : BasePool := (.node gPool8p91_pool91_part_0427
    gPool8p91_pool91_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0444 : BasePool := (.node gPool8p91_pool91_part_0412
    gPool8p91_pool91_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0445 : BasePool := (.leaf ⟨((-8525, 304, -5228), (-4880,
    -4085, 7720), (-1900, 9128, 3629)), 1, 5, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0446 : BasePool := (.leaf ⟨((7795, -1280, -6140), (-6080,
    -3947, -6896), (-1540, 9104, -3853)), 1, 5, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0447 : BasePool := (.node gPool8p91_pool91_part_0445
    gPool8p91_pool91_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0448 : BasePool := (.leaf ⟨((-4165, -724, 9068), (9020,
    965,
    4220), (-1180, 9932, 251)), 1, 5, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0449 : BasePool := (.leaf ⟨((8525, -4756, 2192), (-620,
    -5075, -8600), (5200, 7192, -4619)), 1, 5, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0450 : BasePool := (.node gPool8p91_pool91_part_0448
    gPool8p91_pool91_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0451 : BasePool := (.node gPool8p91_pool91_part_0447
    gPool8p91_pool91_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0452 : BasePool := (.leaf ⟨((7085, -6388, -3016), (-5620,
    -2509, -7888), (4280, 7280, -5365)), 1, 6, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0453 : BasePool := (.leaf ⟨((-9659, 2188, -1420), (-1660,
    -955, 9820), (2012, 9716, 1285)), 2, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0454 : BasePool := (.node gPool8p91_pool91_part_0452
    gPool8p91_pool91_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0455 : BasePool := (.leaf ⟨((7301, -4732, -4940), (-4940,
    -8645, 980), (-4732, 1724, -8645)), 2, 1, 10,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0456 : BasePool := (.leaf ⟨((5909, 5312, -6080), (-6080,
    7885, 980), (5312, 3116, 7885)), 2, 1, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0457 : BasePool := (.node gPool8p91_pool91_part_0455
    gPool8p91_pool91_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0458 : BasePool := (.node gPool8p91_pool91_part_0454
    gPool8p91_pool91_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0459 : BasePool := (.node gPool8p91_pool91_part_0451
    gPool8p91_pool91_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0460 : BasePool := (.leaf ⟨((-499, 7868, 6160), (-700,
    6125,
    -7880), (-9968, -824, 245)), 2,
    1, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0461 : BasePool := (.leaf ⟨((7795, -6020, 1760), (5636,
    7955, 2248), (-2752, -760, 9589)), 2, 2, 7,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0462 : BasePool := (.node gPool8p91_pool91_part_0460
    gPool8p91_pool91_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0463 : BasePool := (.leaf ⟨((9461, 2960, -1352), (3248,
    -8845, 3364), (-200, -3620, -9325)), 2, 2,
    19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0464 : BasePool := (.leaf ⟨((-5771, -4640, 6728), (6272,
    -7795, 4), (5240, 4220, 7405)), 2, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0465 : BasePool := (.node gPool8p91_pool91_part_0463
    gPool8p91_pool91_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0466 : BasePool := (.node gPool8p91_pool91_part_0462
    gPool8p91_pool91_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0467 : BasePool := (.leaf ⟨((-5771, -4640, 6728), (-4928,
    -4595, -7396), (6520, -7580, 365)), 2, 3,
    2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0468 : BasePool := (.leaf ⟨((7661, -1540, -6248), (-2948,
    7795, -5536), (5720, 6080, 5515)), 2, 3, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0469 : BasePool := (.node gPool8p91_pool91_part_0467
    gPool8p91_pool91_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0470 : BasePool := (.leaf ⟨((-3973, 3164, 8620), (-9164,
    -773, -3940), (-580, -9460, 3205)), 2, 4,
    20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0471 : BasePool := (.leaf ⟨((-4205, 8932, -1624), (-2660,
    499, 9632), (8680, 4480, 2165)), 2, 5, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0472 : BasePool := (.node gPool8p91_pool91_part_0470
    gPool8p91_pool91_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0473 : BasePool := (.node gPool8p91_pool91_part_0469
    gPool8p91_pool91_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0474 : BasePool := (.node gPool8p91_pool91_part_0466
    gPool8p91_pool91_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0475 : BasePool := (.node gPool8p91_pool91_part_0459
    gPool8p91_pool91_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0476 : BasePool := (.leaf ⟨((-3205, -2092, 9244), (3940,
    8581, 3308), (-8620,
    4700, -1925)), 2, 5, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0477 : BasePool := (.leaf ⟨((-2005, 2936, 9352), (7720,
    6355, -340), (-6040, 7148,
    -3539)), 2, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0478 : BasePool := (.node gPool8p91_pool91_part_0476
    gPool8p91_pool91_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0479 : BasePool := (.leaf ⟨((7315, -5528, 4004), (280,
    -5621, -8272), (6820, 6160,
    -3955)), 2, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0480 : BasePool := (.leaf ⟨((-3725, -836, 9248), (-8380,
    4595, -2960), (-4000, -8848,
    -2411)), 2, 6, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0481 : BasePool := (.node gPool8p91_pool91_part_0479
    gPool8p91_pool91_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0482 : BasePool := (.node gPool8p91_pool91_part_0478
    gPool8p91_pool91_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0483 : BasePool := (.leaf ⟨((-6805, 1760, 7120), (-1760,
    9037, -3916),
    (-7120, -3916, -5837)), 2, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0484 : BasePool := (.leaf ⟨((-7085, -1928, -6796), (6920,
    -3829, -6128),
    (-1420, -9040, 4045)), 2, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0485 : BasePool := (.node gPool8p91_pool91_part_0483
    gPool8p91_pool91_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0486 : BasePool := (.leaf ⟨((5645, 4892, -6656), (6940,
    -7181, 608),
    (-4480, -4960, -7445)), 2, 6, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0487 : BasePool := (.leaf ⟨((-7085, 52, 7064), (1420,
    9811,
    1352), (-6920,
    1960, -6955)), 2, 6, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0488 : BasePool := (.node gPool8p91_pool91_part_0486
    gPool8p91_pool91_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0489 : BasePool := (.node gPool8p91_pool91_part_0485
    gPool8p91_pool91_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0490 : BasePool := (.node gPool8p91_pool91_part_0482
    gPool8p91_pool91_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0491 : BasePool := (.leaf ⟨((2677, -2464, -9320), (-64,
    -9677, 2540), (-9640, -620, -2605)), 3, 1, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0492 : BasePool := (.leaf ⟨((-5947, 4204, 6860), (4796,
    -4997,
    7220), (6460, 7580, 955)), 3, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0493 : BasePool := (.node gPool8p91_pool91_part_0491
    gPool8p91_pool91_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0494 : BasePool := (.leaf ⟨((7955, 6040, -580), (5992,
    -7669,
    2320), (956, -2192, -9715)), 3, 1, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0495 : BasePool := (.leaf ⟨((-5741, 7580, 3112), (4388,
    -365, 8984),
    (6920, 6520, -3115)), 3, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0496 : BasePool := (.node gPool8p91_pool91_part_0494
    gPool8p91_pool91_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0497 : BasePool := (.node gPool8p91_pool91_part_0493
    gPool8p91_pool91_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0498 : BasePool := (.leaf ⟨((7955, 580, -6040), (-956,
    -9715, -2192), (-5992, 2320, -7669)), 3, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0499 : BasePool := (.leaf ⟨((-7379, 1772, 6520), (6740,
    2605,
    6920), (-472, 9496, -3115)), 3, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0500 : BasePool := (.node gPool8p91_pool91_part_0498
    gPool8p91_pool91_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0501 : BasePool := (.leaf ⟨((9925, 1100, -620), (-1252,
    9211,
    -3700), (164, 3748, 9275)), 3, 4, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0502 : BasePool := (.leaf ⟨((-1925, 4700, 8620), (-3308,
    -8581, 3940),
    (9244, -2092, 3205)), 3, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0503 : BasePool := (.node gPool8p91_pool91_part_0501
    gPool8p91_pool91_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0504 : BasePool := (.node gPool8p91_pool91_part_0500
    gPool8p91_pool91_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0505 : BasePool := (.node gPool8p91_pool91_part_0497
    gPool8p91_pool91_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0506 : BasePool := (.node gPool8p91_pool91_part_0490
    gPool8p91_pool91_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0507 : BasePool := (.node gPool8p91_pool91_part_0475
    gPool8p91_pool91_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0508 : BasePool := (.node gPool8p91_pool91_part_0444
    gPool8p91_pool91_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0509 : BasePool := (.node gPool8p91_pool91_part_0381
    gPool8p91_pool91_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p91_pool91_part_0510 : BasePool := (.node gPool8p91_pool91_part_0254
    gPool8p91_pool91_part_0509)

/-- Generated certificate root. -/
noncomputable def pool91 : BasePool := gPool8p91_pool91_part_0510

theorem pool91_ok : poolValid 23 29 dirs23 dirs29 pool91 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
