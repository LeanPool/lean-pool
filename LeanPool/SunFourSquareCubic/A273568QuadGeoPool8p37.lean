/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p37 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool37` for the quad geo pool8p37 case. -/
noncomputable abbrev gPool8p37_pool37_part_0000 : BasePool := (.leaf ⟨((5125, -6700, -5380), (5620,
    -2125, 8000), (-6500, -7120, 2675)), 4, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0001 : BasePool := (.leaf ⟨((3115, 6920, -6520), (-5320,
    6955, 4840), (7880, 1960, 5845)), 4, 0, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0002 : BasePool := (.node gPool8p37_pool37_part_0000
    gPool8p37_pool37_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0003 : BasePool := (.leaf ⟨((1805, 640, 9820), (3440,
    -9395, -20), (9220, 3380, -1915)), 4, 0, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0004 : BasePool := (.leaf ⟨((1555, -4420, 8840), (-4420,
    -8315,
    -3380), (8840, -3380, -3245)), 4, 0, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0005 : BasePool := (.node gPool8p37_pool37_part_0003
    gPool8p37_pool37_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0006 : BasePool := (.node gPool8p37_pool37_part_0002
    gPool8p37_pool37_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0007 : BasePool := (.leaf ⟨((9657, -174, 2610),
    (-2010, 5895, 7830), (-1674, -8082, 5655)), 0, 1, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0008 : BasePool := (.leaf ⟨((1065, 6570, -7470), (9054,
    -3753, -2010), (-4122, -6546, -6345)), 0, 1, 12, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0009 : BasePool := (.node gPool8p37_pool37_part_0007
    gPool8p37_pool37_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0010 : BasePool := (.leaf ⟨((-729, 9978, 90),
    (9678, 729, -2430), (-2430, -90, -9705)), 0, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0011 : BasePool := (.leaf ⟨((297, -8154, 5790), (-2610,
    -5655, -7830), (9654, -1278, -2295)), 0, 1, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0012 : BasePool := (.node gPool8p37_pool37_part_0010
    gPool8p37_pool37_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0013 : BasePool := (.node gPool8p37_pool37_part_0009
    gPool8p37_pool37_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0014 : BasePool := (.node gPool8p37_pool37_part_0006
    gPool8p37_pool37_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0015 : BasePool := (.leaf ⟨((-7575,
    4050, 5130), (6534, 4887, 5790), (-162, 7734, -6345)), 0, 1, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0016 : BasePool := (.leaf ⟨((-4551, -18,
    -8910), (-1782, -9801, 930), (-8730, 2010, 4455)), 0, 1, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0017 : BasePool := (.node gPool8p37_pool37_part_0015
    gPool8p37_pool37_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0018 : BasePool := (.leaf ⟨((-7143,
    -6930, -1026), (-6426, 7065, -2982), (2790, -1470, -9495)), 0, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0019 : BasePool := (.leaf ⟨((-9783,
    2010, 594), (2094, 9495, 2358), (-90, 2430, -9705)), 0, 3, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0020 : BasePool := (.node gPool8p37_pool37_part_0018
    gPool8p37_pool37_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0021 : BasePool := (.node gPool8p37_pool37_part_0017
    gPool8p37_pool37_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0022 : BasePool := (.leaf ⟨((-7113, -990, -6966), (-6534,
    -2745, 7062), (-2610, 9570, 1305)), 0, 3, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0023 : BasePool := (.leaf ⟨((5481, 7710, -3258), (-6090,
    6345, 4770), (5742, -630, 8169)), 0, 3, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0024 : BasePool := (.node gPool8p37_pool37_part_0022
    gPool8p37_pool37_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0025 : BasePool := (.leaf ⟨((297, 4470, -8946), (6846,
    -6615, -3078), (-7290, -6030, -3255)), 0, 3, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0026 : BasePool := (.leaf ⟨((-2631, 2430, -9342), (-1350,
    9495, 2850), (9558, 2010, -2169)), 0, 3, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0027 : BasePool := (.node gPool8p37_pool37_part_0025
    gPool8p37_pool37_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0028 : BasePool := (.node gPool8p37_pool37_part_0024
    gPool8p37_pool37_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0029 : BasePool := (.node gPool8p37_pool37_part_0021
    gPool8p37_pool37_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0030 : BasePool := (.node gPool8p37_pool37_part_0014
    gPool8p37_pool37_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0031 : BasePool := (.leaf ⟨((-6201, -3090, 7218), (-4710,
    -5895, -6570), (6282, -7470,
    2199)), 0, 3, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0032 : BasePool := (.leaf ⟨((5607, -8250, 774), (8274,
    5625,
    18), (-450, 630, 9975)), 0,
    3, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0033 : BasePool := (.node gPool8p37_pool37_part_0031
    gPool8p37_pool37_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0034 : BasePool := (.leaf ⟨((-5895, -7830, 2010), (-8082,
    5655, -1674), (174, -2610, -9657)),
    0, 3, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0035 : BasePool := (.leaf ⟨((3063, 8910, 3366), (-3366,
    -2295, 9138), (8910, -3930, 2295)), 0, 3,
    23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0036 : BasePool := (.node gPool8p37_pool37_part_0034
    gPool8p37_pool37_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0037 : BasePool := (.node gPool8p37_pool37_part_0033
    gPool8p37_pool37_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0038 : BasePool := (.leaf ⟨((-7143, 6930, -1026), (6426,
    7065, 2982), (2790, 1470,
    -9495)), 0, 3, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0039 : BasePool := (.leaf ⟨((5895, -7710, 2430), (-6954,
    -3303, 6390), (-4122, -5454,
    -7305)), 0, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0040 : BasePool := (.node gPool8p37_pool37_part_0038
    gPool8p37_pool37_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0041 : BasePool := (.leaf ⟨((-3879, -6978, 6030), (-9222,
    2871, -2610), (90,
    -6570, -7545)), 0, 4, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0042 : BasePool := (.leaf ⟨((2745, -8910, -3630), (-9306,
    -3417, 1350), (-2442,
    3006, -9225)), 0, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0043 : BasePool := (.node gPool8p37_pool37_part_0041
    gPool8p37_pool37_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0044 : BasePool := (.node gPool8p37_pool37_part_0040
    gPool8p37_pool37_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0045 : BasePool := (.node gPool8p37_pool37_part_0037
    gPool8p37_pool37_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0046 : BasePool := (.leaf ⟨((1431, -2958, 9450), (8358,
    5481, 450), (-5310, 7830, 3255)), 0, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0047 : BasePool := (.leaf ⟨((585, 7470, -6630), (-7146,
    4953,
    4950), (6978, 4446, 5625)), 0, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0048 : BasePool := (.node gPool8p37_pool37_part_0046
    gPool8p37_pool37_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0049 : BasePool := (.leaf ⟨((-5463, 6534, 5250), (1890,
    -5145,
    8370), (8166, 5562, 1575)), 0, 4, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0050 : BasePool := (.leaf ⟨((-5481, 8358, -450), (-2958,
    -1431, 9450),
    (7830, 5310, 3255)), 0, 4, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0051 : BasePool := (.node gPool8p37_pool37_part_0049
    gPool8p37_pool37_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0052 : BasePool := (.node gPool8p37_pool37_part_0048
    gPool8p37_pool37_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0053 : BasePool := (.leaf ⟨((-2871, -9222, -2610), (6222,
    279, -7830), (7290, -3870, 5655)), 0, 4, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0054 : BasePool := (.leaf ⟨((1593, -6174, -7710), (9450,
    3225,
    -630), (2874, -7182, 6345)), 0, 4, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0055 : BasePool := (.node gPool8p37_pool37_part_0053
    gPool8p37_pool37_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0056 : BasePool := (.leaf ⟨((3255, 8370, -4410), (-8550,
    4599, 2418), (4050, 2982, 8649)), 0, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0057 : BasePool := (.leaf ⟨((-4455, -8814, 1602), (-2010,
    2727,
    9414), (-8730, 3870, -2985)), 0, 6, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0058 : BasePool := (.node gPool8p37_pool37_part_0056
    gPool8p37_pool37_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0059 : BasePool := (.node gPool8p37_pool37_part_0055
    gPool8p37_pool37_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0060 : BasePool := (.node gPool8p37_pool37_part_0052
    gPool8p37_pool37_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0061 : BasePool := (.node gPool8p37_pool37_part_0045
    gPool8p37_pool37_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0062 : BasePool := (.node gPool8p37_pool37_part_0030
    gPool8p37_pool37_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0063 : BasePool := (.leaf ⟨((-855, -4470, 8910), (-9570,
    2871, 522), (-2790, -8478, -4521)), 0, 6, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0064 : BasePool := (.leaf ⟨((7545, -90, 6570), (-6030,
    3879,
    6978), (-2610, -9222, 2871)), 0, 6, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0065 : BasePool := (.node gPool8p37_pool37_part_0063
    gPool8p37_pool37_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0066 : BasePool := (.leaf ⟨((-6345, 7734, -162), (-5790,
    -4887, -6534), (-5130, -4050, 7575)), 0, 6, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0067 : BasePool := (.leaf ⟨((1305, 8730, 4710), (-2610,
    -4281, 8658), (9570, -2358, 1719)), 0, 6, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0068 : BasePool := (.node gPool8p37_pool37_part_0066
    gPool8p37_pool37_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0069 : BasePool := (.node gPool8p37_pool37_part_0065
    gPool8p37_pool37_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0070 : BasePool := (.leaf ⟨((5075, 8600, -620), (-8120,
    4525, -3700), (-2900, 2380, 9275)), 2, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0071 : BasePool := (.leaf ⟨((9365, -80, 3520), (80,
    -9995,
    -440), (3520, 440, -9355)), 4, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0072 : BasePool := (.node gPool8p37_pool37_part_0070
    gPool8p37_pool37_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0073 : BasePool := (.leaf ⟨((-5365, 2320, -8120), (-3920,
    -9205, -40), (-7480, 3160, 5845)), 4, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0074 : BasePool := (.leaf ⟨((-7315, 6520, 2020), (280,
    3245,
    -9460), (-6820, -6860, -2555)), 4, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0075 : BasePool := (.node gPool8p37_pool37_part_0073
    gPool8p37_pool37_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0076 : BasePool := (.node gPool8p37_pool37_part_0072
    gPool8p37_pool37_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0077 : BasePool := (.node gPool8p37_pool37_part_0069
    gPool8p37_pool37_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0078 : BasePool := (.leaf ⟨((3245, 9100, -2600), (-9100,
    2245, -3500), (-2600, 3500, 9005)), 4, 0,
    16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0079 : BasePool := (.leaf ⟨((-5845, -8120, 40), (-7480,
    5365, -3920), (3160, -2320, -9205)), 4, 0, 23,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0080 : BasePool := (.node gPool8p37_pool37_part_0078
    gPool8p37_pool37_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0081 : BasePool := (.leaf ⟨((-5625, -8250, -630), (-2334,
    2313, -9450), (7938, -5166, -3225)), 0, 1,
    2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0082 : BasePool := (.leaf ⟨((1305, 6090, -7830), (9006,
    2583, 3510), (4158, -7506, -5145)), 0, 1, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0083 : BasePool := (.node gPool8p37_pool37_part_0081
    gPool8p37_pool37_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0084 : BasePool := (.node gPool8p37_pool37_part_0080
    gPool8p37_pool37_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0085 : BasePool := (.leaf ⟨((-9513, 3066, -450), (-3090,
    -9495, 630), (-234, 738, 9975)), 0,
    1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0086 : BasePool := (.leaf ⟨((2745, 8910, 3630), (9306,
    -3417, 1350), (2442, 3006, -9225)), 0, 1, 11,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0087 : BasePool := (.node gPool8p37_pool37_part_0085
    gPool8p37_pool37_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0088 : BasePool := (.leaf ⟨((-4551, 1782, -8730), (-18,
    9801, 2010), (8910, 930, -4455)), 0, 1, 16,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0089 : BasePool := (.leaf ⟨((4743, -7626, -4410), (5250,
    -1575, 8370), (-7074, -6282, 3255)), 0, 1, 19,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0090 : BasePool := (.node gPool8p37_pool37_part_0088
    gPool8p37_pool37_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0091 : BasePool := (.node gPool8p37_pool37_part_0087
    gPool8p37_pool37_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0092 : BasePool := (.node gPool8p37_pool37_part_0084
    gPool8p37_pool37_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0093 : BasePool := (.node gPool8p37_pool37_part_0077
    gPool8p37_pool37_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0094 : BasePool := (.leaf ⟨((3465, -6930, 6330), (-6534,
    3063, 6930),
    (-6738, -6534, -3465)), 0, 1, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0095 : BasePool := (.leaf ⟨((2439, -8898, -3870), (-7302,
    -4311, 5310),
    (-6390, 1530, -7545)), 0, 1, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0096 : BasePool := (.node gPool8p37_pool37_part_0094
    gPool8p37_pool37_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0097 : BasePool := (.leaf ⟨((-1767, -8406, -5130),
    (-8910,
    -855,
    4470), (-4194, 5358, -7335)), 0, 1, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0098 : BasePool := (.leaf ⟨((-3321, -9330, 1422), (8490,
    -2295,
    4770), (-4122, 2790, 8679)), 0, 2, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0099 : BasePool := (.node gPool8p37_pool37_part_0097
    gPool8p37_pool37_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0100 : BasePool := (.node gPool8p37_pool37_part_0096
    gPool8p37_pool37_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0101 : BasePool := (.leaf ⟨((-2583, -3510, 9006),
    (-7506, -5145, -4158), (6090, -7830, -1305)), 0, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0102 : BasePool := (.leaf ⟨((-4617, -7470, 4794),
    (-8406, 5415, 342), (-2850, -3870, -8775)), 0, 2, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0103 : BasePool := (.node gPool8p37_pool37_part_0101
    gPool8p37_pool37_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0104 : BasePool := (.leaf ⟨((-3063, -6930,
    -6534), (-6534, -3465, 6738), (-6930, 6330, -3465)), 0, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0105 : BasePool := (.leaf ⟨((3177, 3510,
    -8814), (-6786, -5655, -4698), (-6630, 7470, 585)), 0, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0106 : BasePool := (.node gPool8p37_pool37_part_0104
    gPool8p37_pool37_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0107 : BasePool := (.node gPool8p37_pool37_part_0103
    gPool8p37_pool37_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0108 : BasePool := (.node gPool8p37_pool37_part_0100
    gPool8p37_pool37_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0109 : BasePool := (.leaf ⟨((2439, 3870, -8898), (6390,
    -7545, -1530), (-7302, -5310, -4311)), 0, 2, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0110 : BasePool := (.leaf ⟨((4599, 8550, -2418), (-8370,
    3255, -4410), (-2982, 4050, 8649)), 0, 2, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0111 : BasePool := (.node gPool8p37_pool37_part_0109
    gPool8p37_pool37_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0112 : BasePool := (.leaf ⟨((-2631, -2430, 9342), (1350,
    9495, 2850), (-9558, 2010, -2169)), 0, 2, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0113 : BasePool := (.leaf ⟨((-2871, -2610, 9222), (-7290,
    -5655, -3870), (6222, -7830, -279)), 0, 2, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0114 : BasePool := (.node gPool8p37_pool37_part_0112
    gPool8p37_pool37_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0115 : BasePool := (.node gPool8p37_pool37_part_0111
    gPool8p37_pool37_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0116 : BasePool := (.leaf ⟨((-279, -7830, 6222), (3870,
    5655, 7290), (-9222, 2610, 2871)), 0, 3, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0117 : BasePool := (.leaf ⟨((393, -9810, 1926), (7974,
    -855,
    -5982), (6030, 1770, 7785)), 0, 3, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0118 : BasePool := (.node gPool8p37_pool37_part_0116
    gPool8p37_pool37_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0119 : BasePool := (.leaf ⟨((-5145, 7830, 3510), (-4158,
    1305, -9006), (-7506, -6090, 2583)), 0, 3, 23,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0120 : BasePool := (.leaf ⟨((-6489, 7290, 2202), (450,
    3255,
    -9450), (-7602, -6030, -2439)), 0, 3, 23,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0121 : BasePool := (.node gPool8p37_pool37_part_0119
    gPool8p37_pool37_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0122 : BasePool := (.node gPool8p37_pool37_part_0118
    gPool8p37_pool37_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0123 : BasePool := (.node gPool8p37_pool37_part_0115
    gPool8p37_pool37_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0124 : BasePool := (.node gPool8p37_pool37_part_0108
    gPool8p37_pool37_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0125 : BasePool := (.node gPool8p37_pool37_part_0093
    gPool8p37_pool37_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0126 : BasePool := (.node gPool8p37_pool37_part_0062
    gPool8p37_pool37_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0127 : BasePool := (.leaf ⟨((-1305, -2610, 9570), (-6966,
    7113, 990), (-7062, -6534, -2745)), 0, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0128 : BasePool := (.leaf ⟨((6009, 6138, -5130), (2862,
    -7641,
    -5790), (-7470, 2010, -6345)), 0, 4, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0129 : BasePool := (.node gPool8p37_pool37_part_0127
    gPool8p37_pool37_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0130 : BasePool := (.leaf ⟨((-7113, -6966, 990), (-2610,
    1305, -9570), (6534, -7062, -2745)), 0, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0131 : BasePool := (.leaf ⟨((-3063, 6534, -6930), (6930,
    -3465,
    -6330), (-6534, -6738, -3465)), 0, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0132 : BasePool := (.node gPool8p37_pool37_part_0130
    gPool8p37_pool37_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0133 : BasePool := (.node gPool8p37_pool37_part_0129
    gPool8p37_pool37_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0134 : BasePool := (.leaf ⟨((-297, 6846, -7290),
    (-4470, -6615, -6030), (-8946, 3078, 3255)), 0, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0135 : BasePool := (.leaf ⟨((3225, 9450, 630), (-5166,
    2313, -8250), (-7938, 2334, 5625)), 0, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0136 : BasePool := (.node gPool8p37_pool37_part_0134
    gPool8p37_pool37_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0137 : BasePool := (.leaf ⟨((-4281, 8658, 2610),
    (-2358, 1719, -9570), (-8730, -4710, 1305)), 0, 4, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0138 : BasePool := (.leaf ⟨((-1287, -9234, -3630),
    (-8550, -825, 5130), (-5034, 3762, -7785)), 0, 4, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0139 : BasePool := (.node gPool8p37_pool37_part_0137
    gPool8p37_pool37_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0140 : BasePool := (.node gPool8p37_pool37_part_0136
    gPool8p37_pool37_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0141 : BasePool := (.node gPool8p37_pool37_part_0133
    gPool8p37_pool37_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0142 : BasePool := (.leaf ⟨((297, -8946, -4470), (-7290,
    -3255, 6030), (-6846, 3078, -6615)), 0, 4, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0143 : BasePool := (.leaf ⟨((4455, -8190, -3630), (-7686,
    -5577, 3150), (-4602, 1386, -8775)), 0, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0144 : BasePool := (.node gPool8p37_pool37_part_0142
    gPool8p37_pool37_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0145 : BasePool := (.leaf ⟨((9225, -1350, 3630), (-3186,
    -7977, 5130), (2202, -5886, -7785)), 0, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0146 : BasePool := (.leaf ⟨((2169, 9558, 2010), (-9342,
    2631, -2430), (-2850, -1350, 9495)), 0, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0147 : BasePool := (.node gPool8p37_pool37_part_0145
    gPool8p37_pool37_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0148 : BasePool := (.node gPool8p37_pool37_part_0144
    gPool8p37_pool37_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0149 : BasePool := (.leaf ⟨((3465, 6930, -6330), (6534,
    3063, 6930), (6738, -6534, -3465)), 0, 4,
    19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0150 : BasePool := (.leaf ⟨((-4521, 8478, 2790), (522,
    -2871, 9570), (8910, 4470, 855)), 0, 4, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0151 : BasePool := (.node gPool8p37_pool37_part_0149
    gPool8p37_pool37_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0152 : BasePool := (.leaf ⟨((7767, -6306, 90), (-4710,
    -5895, -6570), (4194, 5058, -7545)), 0, 4, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0153 : BasePool := (.leaf ⟨((231, 7542, -6570), (-5742,
    5481, 6090), (8190, 3630, 4455)), 0, 4, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0154 : BasePool := (.node gPool8p37_pool37_part_0152
    gPool8p37_pool37_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0155 : BasePool := (.node gPool8p37_pool37_part_0151
    gPool8p37_pool37_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0156 : BasePool := (.node gPool8p37_pool37_part_0148
    gPool8p37_pool37_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0157 : BasePool := (.node gPool8p37_pool37_part_0141
    gPool8p37_pool37_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0158 : BasePool := (.leaf ⟨((-6087, -7434, -2790), (6030,
    -6615, 4470), (-5166, 1038,
    8505)), 0, 4, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0159 : BasePool := (.leaf ⟨((3255, -7074, -6282), (-4410,
    4743, -7626), (8370, 5250,
    -1575)), 0, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0160 : BasePool := (.node gPool8p37_pool37_part_0158
    gPool8p37_pool37_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0161 : BasePool := (.leaf ⟨((5895, -5058, 6306), (6570,
    7545, -90), (-4710, 4194,
    7767)), 0, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0162 : BasePool := (.leaf ⟨((855, -9570, 2790), (-4470,
    -2871, -8478), (8910, -522,
    -4521)), 0, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0163 : BasePool := (.node gPool8p37_pool37_part_0161
    gPool8p37_pool37_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0164 : BasePool := (.node gPool8p37_pool37_part_0160
    gPool8p37_pool37_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0165 : BasePool := (.leaf ⟨((-4455, 5778, -6846), (6570,
    7305, 1890),
    (6090, -3654, -7047)), 0, 5, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0166 : BasePool := (.leaf ⟨((-9495, 1470, -2790), (-150,
    8631, 5058),
    (3150, 4842, -8169)), 0, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0167 : BasePool := (.node gPool8p37_pool37_part_0165
    gPool8p37_pool37_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0168 : BasePool := (.leaf ⟨((-8775, 4602, 1386), (3630,
    4455, 8190),
    (3150, 7686, -5577)), 0, 5, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0169 : BasePool := (.leaf ⟨((1575, 6282, -7626), (-8370,
    -3255, -4410),
    (-5250, 7074, 4743)), 0, 6, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0170 : BasePool := (.node gPool8p37_pool37_part_0168
    gPool8p37_pool37_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0171 : BasePool := (.node gPool8p37_pool37_part_0167
    gPool8p37_pool37_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0172 : BasePool := (.node gPool8p37_pool37_part_0164
    gPool8p37_pool37_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0173 : BasePool := (.leaf ⟨((2745, 6534, -7062),
    (990, 7113, 6966), (9570, -2610, 1305)), 0, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0174 : BasePool := (.leaf ⟨((1575, -6282, 7626), (8370,
    -3255, -4410), (5250, 7074, 4743)), 0, 6, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0175 : BasePool := (.node gPool8p37_pool37_part_0173
    gPool8p37_pool37_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0176 : BasePool := (.leaf ⟨((5895, 7710, -2430),
    (-2010, 4311, 8802), (7830, -4698, 4089)), 0, 6, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0177 : BasePool := (.leaf ⟨((8505, -3510, 3930), (-450,
    6951, 7182), (-5250, -6282, 5751)), 0, 6, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0178 : BasePool := (.node gPool8p37_pool37_part_0176
    gPool8p37_pool37_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0179 : BasePool := (.node gPool8p37_pool37_part_0175
    gPool8p37_pool37_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0180 : BasePool := (.leaf ⟨((-2985, -9306,
    -2142), (-6930, 567, 7194), (-6570, 3630, -6615)), 0, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0181 : BasePool := (.leaf ⟨((8505, -4470,
    -2790), (5250, 7641, 3762), (450, -4662, 8841)), 0, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0182 : BasePool := (.node gPool8p37_pool37_part_0180
    gPool8p37_pool37_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0183 : BasePool := (.leaf ⟨((-9705, 1998,
    1386), (-1530, -585, -9870), (-1890, -9786, 873)), 0, 6, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0184 : BasePool := (.leaf ⟨((-6615, 1038,
    -7434), (4470, 8505, -2790), (6030, -5166, -6087)), 0, 6, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0185 : BasePool := (.node gPool8p37_pool37_part_0183
    gPool8p37_pool37_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0186 : BasePool := (.node gPool8p37_pool37_part_0182
    gPool8p37_pool37_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0187 : BasePool := (.node gPool8p37_pool37_part_0179
    gPool8p37_pool37_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0188 : BasePool := (.node gPool8p37_pool37_part_0172
    gPool8p37_pool37_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0189 : BasePool := (.node gPool8p37_pool37_part_0157
    gPool8p37_pool37_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0190 : BasePool := (.leaf ⟨((-4795, -140, -8780), (7340,
    -5555, -3920), (-4820, -8320, 2765)), 4,
    0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0191 : BasePool := (.leaf ⟨((-1305, 2610, -9570), (6966,
    7113, 990), (7062, -6534, -2745)), 0, 1, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0192 : BasePool := (.node gPool8p37_pool37_part_0190
    gPool8p37_pool37_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0193 : BasePool := (.leaf ⟨((-2361, 9702, -630), (9198,
    2439, 3090), (3150, 150, -9495)), 0, 1, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0194 : BasePool := (.leaf ⟨((585, -7470, 6630), (7146,
    4953,
    4950), (-6978, 4446, 5625)), 0, 1, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0195 : BasePool := (.node gPool8p37_pool37_part_0193
    gPool8p37_pool37_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0196 : BasePool := (.node gPool8p37_pool37_part_0192
    gPool8p37_pool37_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0197 : BasePool := (.leaf ⟨((2727, -8814, -3870), (-2010,
    -4455, 8730), (-9414, -1602, -2985)), 0,
    1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0198 : BasePool := (.leaf ⟨((-441, -9138, 4050), (3738,
    3609, 8550), (-9270, 1890, 3255)), 0, 1, 16,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0199 : BasePool := (.node gPool8p37_pool37_part_0197
    gPool8p37_pool37_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0200 : BasePool := (.leaf ⟨((-9351, 582, -3510), (-2418,
    6201, 7470), (2610, 7830, -5655)), 0, 1, 24,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0201 : BasePool := (.leaf ⟨((4887, -8730, 66), (-2034,
    -1065, 9738), (-8490, -4770, -2295)), 0, 2, 2,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0202 : BasePool := (.node gPool8p37_pool37_part_0200
    gPool8p37_pool37_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0203 : BasePool := (.node gPool8p37_pool37_part_0199
    gPool8p37_pool37_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0204 : BasePool := (.node gPool8p37_pool37_part_0196
    gPool8p37_pool37_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0205 : BasePool := (.leaf ⟨((9495, -2430, 2010), (-2358,
    -9705, -594), (2094, 90,
    -9783)), 0, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0206 : BasePool := (.leaf ⟨((7335, 6570, -1770), (-1422,
    -1065, -9846), (-6654, 7470,
    153)), 0, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0207 : BasePool := (.node gPool8p37_pool37_part_0205
    gPool8p37_pool37_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0208 : BasePool := (.leaf ⟨((-5145, -7830, -3510), (4158,
    1305, -9006), (7506,
    -6090, 2583)), 0, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0209 : BasePool := (.leaf ⟨((-5625, -630, -8250), (7938,
    -3225, -5166), (-2334,
    -9450, 2313)), 0, 2, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0210 : BasePool := (.node gPool8p37_pool37_part_0208
    gPool8p37_pool37_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0211 : BasePool := (.node gPool8p37_pool37_part_0207
    gPool8p37_pool37_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0212 : BasePool := (.leaf ⟨((2985, 8730, 3870), (1602,
    -4455, 8814),
    (9414, -2010, -2727)), 0, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0213 : BasePool := (.leaf ⟨((3303, 7710, -5454), (6954,
    -5895, -4122),
    (-6390, -2430, -7305)), 0, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0214 : BasePool := (.node gPool8p37_pool37_part_0212
    gPool8p37_pool37_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0215 : BasePool := (.leaf ⟨((3417, 8910, -3006), (-9306,
    2745,
    -2442), (-1350, 3630, 9225)), 0, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0216 : BasePool := (.leaf ⟨((5625, 4950, -6630), (5454,
    -8247,
    -1530), (-6222, -2754, -7335)), 0, 4, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0217 : BasePool := (.node gPool8p37_pool37_part_0215
    gPool8p37_pool37_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0218 : BasePool := (.node gPool8p37_pool37_part_0214
    gPool8p37_pool37_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0219 : BasePool := (.node gPool8p37_pool37_part_0211
    gPool8p37_pool37_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0220 : BasePool := (.node gPool8p37_pool37_part_0204
    gPool8p37_pool37_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0221 : BasePool := (.leaf ⟨((-5577,
    1386, -8190), (-3150, 8775, 3630), (7686, 4602, -4455)), 0, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0222 : BasePool := (.leaf ⟨((-1065,
    -8730, -4770), (-2034, 4887, -8490), (9738, 66, -2295)), 0, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0223 : BasePool := (.node gPool8p37_pool37_part_0221
    gPool8p37_pool37_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0224 : BasePool := (.leaf ⟨((-5751, -6282, 5250), (7182,
    -6951, -450), (3930, 3510, 8505)), 0, 4, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0225 : BasePool := (.leaf ⟨((-7785, 3762, -5034), (-5130,
    825, 8550), (3630, 9234, 1287)), 0, 5, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0226 : BasePool := (.node gPool8p37_pool37_part_0224
    gPool8p37_pool37_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0227 : BasePool := (.node gPool8p37_pool37_part_0223
    gPool8p37_pool37_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0228 : BasePool := (.leaf ⟨((-6345, 5790, -5130), (2010,
    7641, 6138), (7470, 2862, -6009)), 0, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0229 : BasePool := (.leaf ⟨((3255, 8946, 3078), (7290,
    -297,
    -6846), (-6030, 4470, -6615)), 0, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0230 : BasePool := (.node gPool8p37_pool37_part_0228
    gPool8p37_pool37_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0231 : BasePool := (.leaf ⟨((-3255, 450, -9450), (-7830,
    5481, 2958), (5310, 8358, -1431)), 0, 5, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0232 : BasePool := (.leaf ⟨((855,
    -4446, 8922), (3510, -8247, -4446), (9330, 3510, 855)), 0, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0233 : BasePool := (.node gPool8p37_pool37_part_0231
    gPool8p37_pool37_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0234 : BasePool := (.node gPool8p37_pool37_part_0230
    gPool8p37_pool37_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0235 : BasePool := (.node gPool8p37_pool37_part_0227
    gPool8p37_pool37_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0236 : BasePool := (.leaf ⟨((6345, 7578, 1554), (4770,
    -5415, 6930), (6090, -3654, -7047)), 0, 5, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0237 : BasePool := (.leaf ⟨((-1065, -9918, -774), (8730,
    -1305, 4710), (-4770, -174, 8793)), 0, 5, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0238 : BasePool := (.node gPool8p37_pool37_part_0236
    gPool8p37_pool37_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0239 : BasePool := (.leaf ⟨((3255, -4410, 8370), (-4050,
    -8649, -2982), (8550, -2418, -4599)), 0, 5, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0240 : BasePool := (.leaf ⟨((-7335, 1422, -6654), (-6570,
    1065, 7470), (1770, 9846, 153)), 0, 5, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0241 : BasePool := (.node gPool8p37_pool37_part_0239
    gPool8p37_pool37_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0242 : BasePool := (.node gPool8p37_pool37_part_0238
    gPool8p37_pool37_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0243 : BasePool := (.leaf ⟨((-5655, 6786, 4698), (7290,
    6777, -1014), (-3870, 2850, -8775)), 0, 5, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0244 : BasePool := (.leaf ⟨((-4455, -8910, 930), (8730,
    -4551, -1782), (2010, 18, 9801)), 0, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0245 : BasePool := (.node gPool8p37_pool37_part_0243
    gPool8p37_pool37_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0246 : BasePool := (.leaf ⟨((1305, 4710, -8730), (-9570,
    -1719, -2358), (-2610, 8658, 4281)), 0, 6, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0247 : BasePool := (.leaf ⟨((-855, 4470, -8910), (9570,
    2871, 522), (2790, -8478, -4521)), 0, 6, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0248 : BasePool := (.node gPool8p37_pool37_part_0246
    gPool8p37_pool37_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0249 : BasePool := (.node gPool8p37_pool37_part_0245
    gPool8p37_pool37_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0250 : BasePool := (.node gPool8p37_pool37_part_0242
    gPool8p37_pool37_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0251 : BasePool := (.node gPool8p37_pool37_part_0235
    gPool8p37_pool37_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0252 : BasePool := (.node gPool8p37_pool37_part_0220
    gPool8p37_pool37_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0253 : BasePool := (.node gPool8p37_pool37_part_0189
    gPool8p37_pool37_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0254 : BasePool := (.node gPool8p37_pool37_part_0126
    gPool8p37_pool37_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0255 : BasePool := (.leaf ⟨((4455, -2010, 8730), (930,
    9801,
    1782), (-8910, 18, 4551)), 0, 6, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0256 : BasePool := (.leaf ⟨((8505, -450, 5250), (-3510,
    6951, 6282),
    (-3930, -7182, 5751)), 0, 6, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0257 : BasePool := (.node gPool8p37_pool37_part_0255
    gPool8p37_pool37_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0258 : BasePool := (.leaf ⟨((-9225, 2442, -3006), (3630,
    2745,
    -8910), (-1350, -9306, -3417)), 0, 6, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0259 : BasePool := (.leaf ⟨((-3947, -6896, 6080), (-9104,
    3853,
    -1540), (-1280, -6140, -7795)), 2, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0260 : BasePool := (.node gPool8p37_pool37_part_0258
    gPool8p37_pool37_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0261 : BasePool := (.node gPool8p37_pool37_part_0257
    gPool8p37_pool37_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0262 : BasePool := (.leaf ⟨((325, -7700, 6380),
    (2332, -6149, -7540), (9724, 1732, 1595)), 2, 1, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0263 : BasePool := (.leaf ⟨((1939, 9352, -2980), (-9800,
    1675, -1120), (-548, 3136, 9485)), 2, 1, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0264 : BasePool := (.node gPool8p37_pool37_part_0262
    gPool8p37_pool37_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0265 : BasePool := (.leaf ⟨((-5333, 8056, 2600), (-7256,
    -5933, 3500), (4360, -20, 9005)), 2, 1, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0266 : BasePool := (.leaf ⟨((-6131, 7792, 1340), (-6640,
    -5995,
    4480), (4292, 1856, 8845)), 2, 1, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0267 : BasePool := (.node gPool8p37_pool37_part_0265
    gPool8p37_pool37_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0268 : BasePool := (.node gPool8p37_pool37_part_0264
    gPool8p37_pool37_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0269 : BasePool := (.node gPool8p37_pool37_part_0261
    gPool8p37_pool37_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0270 : BasePool := (.leaf ⟨((-6931, -5608,
    4540), (5800, -8075, -1120), (4292, 1856, 8845)), 2, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0271 : BasePool := (.leaf ⟨((8315, -5380, 1420),
    (-2188, -5509, -8060), (5116, 6388, -5755)), 2, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0272 : BasePool := (.node gPool8p37_pool37_part_0270
    gPool8p37_pool37_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0273 : BasePool := (.leaf ⟨((2771, 9428,
    -1880), (-2540, 2605, 9320), (9272, -2104, 3115)), 2, 1, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0274 : BasePool := (.leaf ⟨((-7403, 6496,
    1760), (1504, 4147, -8980), (-6560, -6380, -4045)), 2, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0275 : BasePool := (.node gPool8p37_pool37_part_0273
    gPool8p37_pool37_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0276 : BasePool := (.node gPool8p37_pool37_part_0272
    gPool8p37_pool37_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0277 : BasePool := (.leaf ⟨((781, -3392, 9380), (-1280,
    -9365, -3280), (9892, -944, -1165)), 2, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0278 : BasePool := (.leaf ⟨((2803, 9604, 80), (9596,
    -2797,
    -440), (-400, 200, -9995)), 2, 1, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0279 : BasePool := (.node gPool8p37_pool37_part_0277
    gPool8p37_pool37_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0280 : BasePool := (.leaf ⟨((9811, -1352, -1420), (1960,
    6955, 6920), (52, -7064, 7085)), 2, 1, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0281 : BasePool := (.leaf ⟨((-43,
    -4024, 9160), (-1576, -9043, -3980), (9880, -1460, -595)), 2, 1, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0282 : BasePool := (.node gPool8p37_pool37_part_0280
    gPool8p37_pool37_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0283 : BasePool := (.node gPool8p37_pool37_part_0279
    gPool8p37_pool37_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0284 : BasePool := (.node gPool8p37_pool37_part_0276
    gPool8p37_pool37_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0285 : BasePool := (.node gPool8p37_pool37_part_0269
    gPool8p37_pool37_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0286 : BasePool := (.leaf ⟨((-3661, 7052, -6080), (8180,
    -685, -5720), (-4448, -7064, -5515)), 2,
    1, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0287 : BasePool := (.leaf ⟨((-1459, -9460, -2912),
    (-7412,
    2995, -6016), (6560, 1280, -7445)), 2, 2,
    2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0288 : BasePool := (.node gPool8p37_pool37_part_0286
    gPool8p37_pool37_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0289 : BasePool := (.leaf ⟨((235, -9920, 1280), (-6976,
    755,
    7132), (-7168, -1060, -6899)), 2, 2,
    3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0290 : BasePool := (.leaf ⟨((-1163, 8800, 4616), (9920,
    755,
    1060), (584, 4700, -8813)), 2, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0291 : BasePool := (.node gPool8p37_pool37_part_0289
    gPool8p37_pool37_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0292 : BasePool := (.node gPool8p37_pool37_part_0288
    gPool8p37_pool37_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0293 : BasePool := (.leaf ⟨((-6125, 5380, -5800), (-5884,
    1805, 7888), (5288, 8240, 2059)), 2, 2,
    7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0294 : BasePool := (.leaf ⟨((7571, -4060, 5128), (1828,
    8845, 4304), (-6280, -2320, 7435)), 2, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0295 : BasePool := (.node gPool8p37_pool37_part_0293
    gPool8p37_pool37_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0296 : BasePool := (.leaf ⟨((-6989, -6380, 3248), (748,
    -5165, -8536), (7120, -5720, 4085)), 2, 2, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0297 : BasePool := (.leaf ⟨((-8747, 1240, -4696), (-4280,
    2605, 8660), (2296, 9580, -1747)), 2, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0298 : BasePool := (.node gPool8p37_pool37_part_0296
    gPool8p37_pool37_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0299 : BasePool := (.node gPool8p37_pool37_part_0295
    gPool8p37_pool37_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0300 : BasePool := (.node gPool8p37_pool37_part_0292
    gPool8p37_pool37_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0301 : BasePool := (.leaf ⟨((-3605, 2320, -9040), (-304,
    -9715, -2372), (-9328, -580,
    3571)), 2, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0302 : BasePool := (.leaf ⟨((461, -9580, 2848), (8852,
    1715,
    4336), (-4640, 2320, 8555)), 2,
    2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0303 : BasePool := (.node gPool8p37_pool37_part_0301
    gPool8p37_pool37_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0304 : BasePool := (.leaf ⟨((-7483, 6380, -1844), (-1060,
    1595, 9820), (6556, 7540, -517)), 2,
    2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0305 : BasePool := (.leaf ⟨((1141, 9880, 1088), (3112,
    685,
    -9484), (-9440, 1420, -2995)), 2, 2, 10,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0306 : BasePool := (.node gPool8p37_pool37_part_0304
    gPool8p37_pool37_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0307 : BasePool := (.node gPool8p37_pool37_part_0303
    gPool8p37_pool37_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0308 : BasePool := (.leaf ⟨((-2933, -3080, 9056), (8120,
    4205, 4060), (-5056, 8540, 1267)),
    2, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0309 : BasePool := (.leaf ⟨((-4525, 8120, 3700), (-3256,
    -5365, 7792), (8308, 2320, 5069)), 2, 2,
    11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0310 : BasePool := (.node gPool8p37_pool37_part_0308
    gPool8p37_pool37_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0311 : BasePool := (.leaf ⟨((-1421, 2320, -9628), (-6128,
    7435, 2696), (7780, 6280, 365)), 2, 2,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0312 : BasePool := (.leaf ⟨((4795, 5380, -6940), (8396,
    -5125, 1828), (-2572, -6700, -6971)), 2, 2, 11,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0313 : BasePool := (.node gPool8p37_pool37_part_0311
    gPool8p37_pool37_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0314 : BasePool := (.node gPool8p37_pool37_part_0310
    gPool8p37_pool37_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0315 : BasePool := (.node gPool8p37_pool37_part_0307
    gPool8p37_pool37_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0316 : BasePool := (.node gPool8p37_pool37_part_0300
    gPool8p37_pool37_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0317 : BasePool := (.node gPool8p37_pool37_part_0285
    gPool8p37_pool37_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0318 : BasePool := (.leaf ⟨((-1229, 8620, 4928), (428,
    -4915, 8704),
    (9920, 1280, 235)), 2, 2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0319 : BasePool := (.leaf ⟨((-8659, -40, -5012), (-4088,
    5845, 7016), (2900,
    8120, -5075)), 2, 2, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0320 : BasePool := (.node gPool8p37_pool37_part_0318
    gPool8p37_pool37_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0321 : BasePool := (.leaf ⟨((-5947, 6860, 4204), (6460,
    955,
    7580), (4796,
    7220, -4997)), 2, 2, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0322 : BasePool := (.leaf ⟨((6131, -7780, 1408), (-7708,
    -5485, 3256), (-1760,
    -3080, -9355)), 2, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0323 : BasePool := (.node gPool8p37_pool37_part_0321
    gPool8p37_pool37_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0324 : BasePool := (.node gPool8p37_pool37_part_0320
    gPool8p37_pool37_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0325 : BasePool := (.leaf ⟨((571, 9580, 2828), (1828,
    -2885,
    9404), (9820, -20, -1915)), 2, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0326 : BasePool := (.leaf ⟨((3245, -2380, 9160), (8716,
    4525, -1912),
    (-3688, 8600, 3541)), 2, 2, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0327 : BasePool := (.node gPool8p37_pool37_part_0325
    gPool8p37_pool37_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0328 : BasePool := (.leaf ⟨((-59, -9260, 3788), (-5212,
    -3205,
    -7916), (8540, -2020, -4805)), 2, 2, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0329 : BasePool := (.leaf ⟨((-9043, 3980, 1576), (1460,
    -595,
    9880), (4024, 9160, -43)), 2, 2, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0330 : BasePool := (.node gPool8p37_pool37_part_0328
    gPool8p37_pool37_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0331 : BasePool := (.node gPool8p37_pool37_part_0327
    gPool8p37_pool37_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0332 : BasePool := (.node gPool8p37_pool37_part_0324
    gPool8p37_pool37_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0333 : BasePool := (.leaf ⟨((-685, 5720,
    -8180), (7064, -5515, -4448), (-7052, -6080, -3661)), 2, 2, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0334 : BasePool := (.leaf ⟨((5125, 8380,
    -1900), (-7444, 5435, 3892), (4292, -580, 9019)), 2, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0335 : BasePool := (.node gPool8p37_pool37_part_0333
    gPool8p37_pool37_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0336 : BasePool := (.leaf ⟨((1019, -9940,
    508), (9892, 955, -1156), (1100, 620, 9925)), 2, 3, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0337 : BasePool := (.leaf ⟨((3851, 200, 9232), (8632,
    3475, -3676), (-3280, 9380, 1165)), 2, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0338 : BasePool := (.node gPool8p37_pool37_part_0336
    gPool8p37_pool37_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0339 : BasePool := (.node gPool8p37_pool37_part_0335
    gPool8p37_pool37_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0340 : BasePool := (.leaf ⟨((4651, 8680, -1768),
    (568, -2285, -9724), (-8840, 4420, -1555)), 2, 3, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0341 : BasePool := (.leaf ⟨((9541, -2900, 812), (-2588,
    -9275, -2716), (1540, 2380, -9595)), 2, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0342 : BasePool := (.node gPool8p37_pool37_part_0340
    gPool8p37_pool37_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0343 : BasePool := (.leaf ⟨((629, -5800, 8128),
    (7528, -5075, -4204), (6560, 6380, 4045)), 2, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0344 : BasePool := (.leaf ⟨((-7379, 6520, 1772), (472,
    3115, -9496), (-6740, -6920, -2605)), 2, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0345 : BasePool := (.node gPool8p37_pool37_part_0343
    gPool8p37_pool37_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0346 : BasePool := (.node gPool8p37_pool37_part_0342
    gPool8p37_pool37_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0347 : BasePool := (.node gPool8p37_pool37_part_0339
    gPool8p37_pool37_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0348 : BasePool := (.node gPool8p37_pool37_part_0332
    gPool8p37_pool37_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0349 : BasePool := (.leaf ⟨((365, 9320, -3620), (2456,
    -3595, -9008), (-9692, -560, -2419)), 2, 3, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0350 : BasePool := (.leaf ⟨((757, -80, -9976), (-8240,
    -5645, -580), (-5624, 8260, -493)), 2, 3, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0351 : BasePool := (.node gPool8p37_pool37_part_0349
    gPool8p37_pool37_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0352 : BasePool := (.leaf ⟨((2005, 7720, -6040), (-2936,
    6355, 7148), (9352, 340, 3539)), 2, 3, 22, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0353 : BasePool := (.leaf ⟨((-3115, -8680, 3880), (-4088,
    4909, 7700), (-8584, 812, -5075)), 2, 4, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0354 : BasePool := (.node gPool8p37_pool37_part_0352
    gPool8p37_pool37_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0355 : BasePool := (.node gPool8p37_pool37_part_0351
    gPool8p37_pool37_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0356 : BasePool := (.leaf ⟨((1723, -9764, 1340), (2764,
    -827, -9580), (9460, 2020, 2555)), 2, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0357 : BasePool := (.leaf ⟨((2605, -2540, 9320), (9428,
    2771, -1880), (-2104, 9272, 3115)), 2, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0358 : BasePool := (.node gPool8p37_pool37_part_0356
    gPool8p37_pool37_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0359 : BasePool := (.leaf ⟨((-3539, 9352, -340), (6040,
    2005, -7720), (-7148, -2936, -6355)), 2, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0360 : BasePool := (.leaf ⟨((5611, -848, 8240), (2320,
    9715,
    -580), (-7952, 2236, 5645)), 2, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0361 : BasePool := (.node gPool8p37_pool37_part_0359
    gPool8p37_pool37_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0362 : BasePool := (.node gPool8p37_pool37_part_0358
    gPool8p37_pool37_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0363 : BasePool := (.node gPool8p37_pool37_part_0355
    gPool8p37_pool37_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0364 : BasePool := (.leaf ⟨((2603, -9304, -2600), (3896,
    -1453, 9100), (-8840, -3380, 3245)), 2, 4, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0365 : BasePool := (.leaf ⟨((-3629, -9128, -1900), (7720,
    -4085, 4880), (-5228, 304, 8525)), 2, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0366 : BasePool := (.node gPool8p37_pool37_part_0364
    gPool8p37_pool37_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0367 : BasePool := (.leaf ⟨((3949, 8968, -2020), (5800,
    -725, 8120), (7132, -4376, -5485)), 2, 4, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0368 : BasePool := (.leaf ⟨((8435, -5380, -80), (-5372,
    -8429, 440), (-304, -328, -9995)), 2, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0369 : BasePool := (.node gPool8p37_pool37_part_0367
    gPool8p37_pool37_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0370 : BasePool := (.node gPool8p37_pool37_part_0366
    gPool8p37_pool37_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0371 : BasePool := (.leaf ⟨((827, -8236, 5620), (6236,
    -3973, -6740), (7780, 4060, 4805)), 2, 4,
    19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0372 : BasePool := (.leaf ⟨((-4757, -8624, 1760), (-176,
    -1907, -9820), (8800, -4700, 755)), 2, 4, 20,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0373 : BasePool := (.node gPool8p37_pool37_part_0371
    gPool8p37_pool37_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0374 : BasePool := (.leaf ⟨((-6349, 2432, -7340), (-4960,
    6005, 6280), (5932, 7624, -2605)), 2, 4,
    20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0375 : BasePool := (.leaf ⟨((-6643, 1724, -7280), (-4676,
    6643, 5840), (5840, 7280, -3605)), 2, 4, 21,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0376 : BasePool := (.node gPool8p37_pool37_part_0374
    gPool8p37_pool37_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0377 : BasePool := (.node gPool8p37_pool37_part_0373
    gPool8p37_pool37_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0378 : BasePool := (.node gPool8p37_pool37_part_0370
    gPool8p37_pool37_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0379 : BasePool := (.node gPool8p37_pool37_part_0363
    gPool8p37_pool37_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0380 : BasePool := (.node gPool8p37_pool37_part_0348
    gPool8p37_pool37_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0381 : BasePool := (.node gPool8p37_pool37_part_0317
    gPool8p37_pool37_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0382 : BasePool := (.leaf ⟨((1229, -9772, -1760), (6700,
    2125, -7120), (7328, -304, 6805)), 2, 4, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0383 : BasePool := (.leaf ⟨((-8635, 2780, -4220), (-3668,
    2299,
    9020), (3476, 9332, -965)), 2, 4, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0384 : BasePool := (.node gPool8p37_pool37_part_0382
    gPool8p37_pool37_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0385 : BasePool := (.leaf ⟨((6355, -7316, -2488), (4820,
    1235,
    8680), (-6040, -6712, 4309)), 2, 5, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0386 : BasePool := (.leaf ⟨((3605, -2320, 9040), (9040,
    3277, -2764),
    (-2320, 9164, 3277)), 2, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0387 : BasePool := (.node gPool8p37_pool37_part_0385
    gPool8p37_pool37_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0388 : BasePool := (.node gPool8p37_pool37_part_0384
    gPool8p37_pool37_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0389 : BasePool := (.leaf ⟨((-5755, -7300, 3700), (8180,
    -4987, 2884), (-260, 4684, 8837)), 2, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0390 : BasePool := (.leaf ⟨((-245, -824, 9968), (-7880,
    -6125,
    -700), (6160, -7868, -499)), 2, 5, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0391 : BasePool := (.node gPool8p37_pool37_part_0389
    gPool8p37_pool37_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0392 : BasePool := (.leaf ⟨((-685, 7052, -7064), (-8180,
    3661, 4448), (5720, 6080, 5515)), 2, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0393 : BasePool := (.leaf ⟨((-1675, -8512, 4984), (-5600,
    -3341,
    -7588), (8120, -4060, -4205)), 2, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0394 : BasePool := (.node gPool8p37_pool37_part_0392
    gPool8p37_pool37_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0395 : BasePool := (.node gPool8p37_pool37_part_0391
    gPool8p37_pool37_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0396 : BasePool := (.node gPool8p37_pool37_part_0388
    gPool8p37_pool37_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0397 : BasePool := (.leaf ⟨((1805, 9248,
    3364), (-9440, 661, 3248), (2780, -3760, 8845)), 2, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0398 : BasePool := (.leaf ⟨((2005, -5720, -7960),
    (200, 8147, -5804), (9800, 1004, 1747)), 2, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0399 : BasePool := (.node gPool8p37_pool37_part_0397
    gPool8p37_pool37_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0400 : BasePool := (.leaf ⟨((-5995, -7792,
    -1856), (6640, -6131, 4292), (-4480, 1340, 8845)), 2, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0401 : BasePool := (.leaf ⟨((-9275, 2716, 2588),
    (-2380, -9595, 1540), (2900, 812, 9541)), 2, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0402 : BasePool := (.node gPool8p37_pool37_part_0400
    gPool8p37_pool37_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0403 : BasePool := (.node gPool8p37_pool37_part_0399
    gPool8p37_pool37_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0404 : BasePool := (.leaf ⟨((5645,
    -8260, -80), (580, 493, -9976), (8240, 5624, 757)), 2, 5, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0405 : BasePool := (.leaf ⟨((-6005, 7624,
    2432), (6280, 2605, 7340), (4960, 5932, -6349)), 2, 5, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0406 : BasePool := (.node gPool8p37_pool37_part_0404
    gPool8p37_pool37_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0407 : BasePool := (.leaf ⟨((9395, -3424,
    -332), (2080, 4885, 8480), (-2740, -8032, 5299)), 2, 5, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0408 : BasePool := (.leaf ⟨((9325, -3608, 356),
    (-200, 469, 9992), (-3620, -9320, 365)), 2, 5, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0409 : BasePool := (.node gPool8p37_pool37_part_0407
    gPool8p37_pool37_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0410 : BasePool := (.node gPool8p37_pool37_part_0406
    gPool8p37_pool37_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0411 : BasePool := (.node gPool8p37_pool37_part_0403
    gPool8p37_pool37_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0412 : BasePool := (.node gPool8p37_pool37_part_0396
    gPool8p37_pool37_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0413 : BasePool := (.leaf ⟨((4085, 9128, 304), (7720,
    -3629,
    5228), (4880, -1900, -8525)), 2, 5, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0414 : BasePool := (.leaf ⟨((-5075, 4204, -7528), (-6380,
    4045, 6560), (5800, 8128, 629)), 2, 5, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0415 : BasePool := (.node gPool8p37_pool37_part_0413
    gPool8p37_pool37_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0416 : BasePool := (.leaf ⟨((-325, -2332, 9724), (7700,
    6149, 1732), (-6380, 7540, 1595)), 2, 5, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0417 : BasePool := (.leaf ⟨((1805, 9440, -2780), (640,
    -2933, -9544), (-9820, 1544, -1133)), 2, 5, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0418 : BasePool := (.node gPool8p37_pool37_part_0416
    gPool8p37_pool37_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0419 : BasePool := (.node gPool8p37_pool37_part_0415
    gPool8p37_pool37_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0420 : BasePool := (.leaf ⟨((-1925, 9244, 3308), (-8620,
    -3205, 3940), (4700, -2092, 8581)), 2, 6, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0421 : BasePool := (.leaf ⟨((-6035, -6248, 4964), (7480,
    -2261, 6248), (-2780, 7480, 6035)), 2, 6, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0422 : BasePool := (.node gPool8p37_pool37_part_0420
    gPool8p37_pool37_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0423 : BasePool := (.leaf ⟨((-4805, -8660, -1420), (8540,
    -4987, 1516), (-2020, -484, 9787)), 2, 6, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0424 : BasePool := (.leaf ⟨((9845, -1240, -1280), (280,
    8173, -5764), (1760, 5636, 8077)), 2, 6, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0425 : BasePool := (.node gPool8p37_pool37_part_0423
    gPool8p37_pool37_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0426 : BasePool := (.node gPool8p37_pool37_part_0422
    gPool8p37_pool37_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0427 : BasePool := (.node gPool8p37_pool37_part_0419
    gPool8p37_pool37_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0428 : BasePool := (.leaf ⟨((-2605, -9580, 1240), (-8660,
    1747, -4696), (4280, -2296, -8747)), 2,
    6, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0429 : BasePool := (.leaf ⟨((9845, -832, 1576), (-1760,
    -3149, 9332), (-280, -9460, -3245)), 2, 6, 10,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0430 : BasePool := (.node gPool8p37_pool37_part_0428
    gPool8p37_pool37_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0431 : BasePool := (.leaf ⟨((-7955, 3004, -5272), (5180,
    -1165, -8480), (-3160, -9472, -629)), 2, 6,
    17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0432 : BasePool := (.leaf ⟨((-4045, -8128, 4204), (-6560,
    -629, -7528), (6380, -5800, -5075)), 2, 6, 17,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0433 : BasePool := (.node gPool8p37_pool37_part_0431
    gPool8p37_pool37_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0434 : BasePool := (.node gPool8p37_pool37_part_0430
    gPool8p37_pool37_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0435 : BasePool := (.leaf ⟨((-7405, 4040, 5380), (-6520,
    -6283, -4256), (1660, -6656,
    7283)), 2, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0436 : BasePool := (.leaf ⟨((-5075, 7192, -4756), (-8600,
    -4619, 2192), (-620, 5200,
    8525)), 2, 6, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0437 : BasePool := (.node gPool8p37_pool37_part_0435
    gPool8p37_pool37_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0438 : BasePool := (.leaf ⟨((-7379, 6728, -620), (4280,
    5365, 7280), (5228, 5104,
    -6835)), 3, 1, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0439 : BasePool := (.leaf ⟨((9467, -1844, 2660), (3044,
    7867, -5380), (-1100, 5900, 8005)),
    3, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0440 : BasePool := (.node gPool8p37_pool37_part_0438
    gPool8p37_pool37_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0441 : BasePool := (.node gPool8p37_pool37_part_0437
    gPool8p37_pool37_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0442 : BasePool := (.node gPool8p37_pool37_part_0434
    gPool8p37_pool37_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0443 : BasePool := (.node gPool8p37_pool37_part_0427
    gPool8p37_pool37_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0444 : BasePool := (.node gPool8p37_pool37_part_0412
    gPool8p37_pool37_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0445 : BasePool := (.leaf ⟨((7301, -2132, 6500), (6500,
    5125, -5620), (-2132, 8324, 5125)), 3, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0446 : BasePool := (.leaf ⟨((2605, 2540, -9320), (-9428,
    2771,
    -1880), (2104, 9272, 3115)), 3, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0447 : BasePool := (.node gPool8p37_pool37_part_0445
    gPool8p37_pool37_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0448 : BasePool := (.leaf ⟨((-6931, 7192, -580), (-1240,
    -395,
    9920), (7108, 6944, 1165)), 3, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0449 : BasePool := (.leaf ⟨((-5051, 5732, 6460), (8620,
    2885, 4180),
    (532, 7676, -6395)), 3, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0450 : BasePool := (.node gPool8p37_pool37_part_0448
    gPool8p37_pool37_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0451 : BasePool := (.node gPool8p37_pool37_part_0447
    gPool8p37_pool37_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0452 : BasePool := (.leaf ⟨((-3725, -4000, 8380), (9248,
    -2411, 2960), (836, 8848, 4595)), 3, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0453 : BasePool := (.leaf ⟨((629, 9472, -3160), (-8480,
    -1165,
    -5180), (-5272, 3004, 7955)), 3, 1, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0454 : BasePool := (.node gPool8p37_pool37_part_0452
    gPool8p37_pool37_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0455 : BasePool := (.leaf ⟨((43, -1576, 9880), (4024,
    -9043,
    -1460), (9160, 3980, 595)), 3, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0456 : BasePool := (.leaf ⟨((8437, -784, 5320), (784,
    -9613,
    -2660),
    (5320, 2660, -8045)), 3, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0457 : BasePool := (.node gPool8p37_pool37_part_0455
    gPool8p37_pool37_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0458 : BasePool := (.node gPool8p37_pool37_part_0454
    gPool8p37_pool37_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0459 : BasePool := (.node gPool8p37_pool37_part_0451
    gPool8p37_pool37_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0460 : BasePool := (.leaf ⟨((5509, -6388, 5380),
    (8060, 5755, -1420), (-2188, 5116, 8315)), 3, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0461 : BasePool := (.leaf ⟨((-9043, 4276, 200), (76,
    -307, 10000), (4280, 9040, 245)), 3, 1, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0462 : BasePool := (.node gPool8p37_pool37_part_0460
    gPool8p37_pool37_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0463 : BasePool := (.leaf ⟨((-3115, -9320, 1880),
    (-8312, 1709, -5300), (4616, -3212, -8275)), 3, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0464 : BasePool := (.leaf ⟨((-3605, -9040, 2320),
    (-9328, 3571, -580), (-304, -2372, -9715)), 3, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0465 : BasePool := (.node gPool8p37_pool37_part_0463
    gPool8p37_pool37_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0466 : BasePool := (.node gPool8p37_pool37_part_0462
    gPool8p37_pool37_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0467 : BasePool := (.leaf ⟨((-4597,
    7504, 4760), (-1904, 4403, -8780), (-8680, -4940, -595)), 3, 1, 19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0468 : BasePool := (.leaf ⟨((-5435,
    3620, -7580), (-7052, 2939, 6460), (4564, 8852, 955)), 3, 1, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0469 : BasePool := (.node gPool8p37_pool37_part_0467
    gPool8p37_pool37_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0470 : BasePool := (.leaf ⟨((-3307,
    8224, 4640), (9376, 3443, 580), (-1120, 4540, -8845)), 3, 1, 22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0471 : BasePool := (.leaf ⟨((2675, -6500,
    -7120), (3172, 7571, -5720), (9104, -728, 4085)), 3, 1, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0472 : BasePool := (.node gPool8p37_pool37_part_0470
    gPool8p37_pool37_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0473 : BasePool := (.node gPool8p37_pool37_part_0469
    gPool8p37_pool37_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0474 : BasePool := (.node gPool8p37_pool37_part_0466
    gPool8p37_pool37_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0475 : BasePool := (.node gPool8p37_pool37_part_0459
    gPool8p37_pool37_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0476 : BasePool := (.leaf ⟨((2059, 9512, 2320), (-1240,
    2605, -9580), (-9712, 1684, 1715)), 3, 1, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0477 : BasePool := (.leaf ⟨((3571, -580, 9328), (2372,
    9715,
    -304), (-9040, 2320, 3605)), 3, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0478 : BasePool := (.node gPool8p37_pool37_part_0476
    gPool8p37_pool37_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0479 : BasePool := (.leaf ⟨((7795, -5020, 3760), (-6244,
    -5645, 5408), (-592, -6560, -7531)), 3, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0480 : BasePool := (.leaf ⟨((2827, -9160, -2864), (-9400,
    -3245, 1100), (-1936, 2380, -9523)), 3, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0481 : BasePool := (.node gPool8p37_pool37_part_0479
    gPool8p37_pool37_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0482 : BasePool := (.node gPool8p37_pool37_part_0478
    gPool8p37_pool37_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0483 : BasePool := (.leaf ⟨((-5165, 6380, -5720), (-8404,
    -5075, 1928), (-1672, 5800, 7979)), 3, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0484 : BasePool := (.leaf ⟨((-4781, 7880, 3892), (-392,
    4235, -9056), (-8780, -4480, -1715)), 3, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0485 : BasePool := (.node gPool8p37_pool37_part_0483
    gPool8p37_pool37_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0486 : BasePool := (.leaf ⟨((-3259, 8380, 4388), (8788,
    965,
    4684), (3500, 5380, -7675)), 3, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0487 : BasePool := (.leaf ⟨((883, 9920, -956), (4960,
    395,
    8680), (8644, -1240, -4883)), 3, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0488 : BasePool := (.node gPool8p37_pool37_part_0486
    gPool8p37_pool37_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0489 : BasePool := (.node gPool8p37_pool37_part_0485
    gPool8p37_pool37_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0490 : BasePool := (.node gPool8p37_pool37_part_0482
    gPool8p37_pool37_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0491 : BasePool := (.leaf ⟨((7435, -2320, 6280), (-4304,
    -8845, 1828), (5128, -4060, -7571)), 3, 2,
    12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0492 : BasePool := (.leaf ⟨((-5459, 1100, -8312), (3788,
    -8525, -3616), (-7480, -5120, 4235)), 3, 2, 12,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0493 : BasePool := (.node gPool8p37_pool37_part_0491
    gPool8p37_pool37_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0494 : BasePool := (.leaf ⟨((4805, 7780, -4060), (-8044,
    5755, 1508), (3508, 2540, 9019)), 3, 2, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0495 : BasePool := (.leaf ⟨((1925, -9380, 2900), (4076,
    -1925, -8932), (8932, 2900, 3451)), 3, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0496 : BasePool := (.node gPool8p37_pool37_part_0494
    gPool8p37_pool37_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0497 : BasePool := (.node gPool8p37_pool37_part_0493
    gPool8p37_pool37_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0498 : BasePool := (.leaf ⟨((2555, -8780, -4060), (-4676,
    2555, -8468), (8468, 4060, -3451)), 3, 2,
    24, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0499 : BasePool := (.leaf ⟨((9515, -3080, -280), (-1624,
    -4205, -8932), (2632, 8540, -4499)), 3, 2, 24,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0500 : BasePool := (.node gPool8p37_pool37_part_0498
    gPool8p37_pool37_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0501 : BasePool := (.leaf ⟨((1301, -9920, 32), (8768,
    1165,
    4676), (-4640, -580, 8845)), 3, 3, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0502 : BasePool := (.leaf ⟨((1477, 9860, -836), (-6380,
    1595, 7540), (7564, -580, 6523)), 3, 3, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0503 : BasePool := (.node gPool8p37_pool37_part_0501
    gPool8p37_pool37_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0504 : BasePool := (.node gPool8p37_pool37_part_0500
    gPool8p37_pool37_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0505 : BasePool := (.node gPool8p37_pool37_part_0497
    gPool8p37_pool37_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0506 : BasePool := (.node gPool8p37_pool37_part_0490
    gPool8p37_pool37_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0507 : BasePool := (.node gPool8p37_pool37_part_0475
    gPool8p37_pool37_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0508 : BasePool := (.node gPool8p37_pool37_part_0444
    gPool8p37_pool37_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0509 : BasePool := (.node gPool8p37_pool37_part_0381
    gPool8p37_pool37_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p37_pool37_part_0510 : BasePool := (.node gPool8p37_pool37_part_0254
    gPool8p37_pool37_part_0509)

/-- Generated certificate root. -/
noncomputable def pool37 : BasePool := gPool8p37_pool37_part_0510

theorem pool37_ok : poolValid 23 29 dirs23 dirs29 pool37 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
