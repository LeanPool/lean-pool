/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p90 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool90` for the quad geo pool8p90 case. -/
noncomputable abbrev gPool8p90_pool90Part0000 : BasePool := (.leaf ⟨((-6005, -200, -8000), (6280,
    -6317, -4556), (-4960, -7756, 3917)), 1, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0001 : BasePool := (.leaf ⟨((5683, 7444, -3520), (8044,
    -5933, 440), (-1760, -3080, -9355)), 2, 1, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0002 : BasePool := (.node gPool8p90_pool90Part0000
    gPool8p90_pool90Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0003 : BasePool := (.leaf ⟨((-7493, 1420, 6476),
    (4700, -5755, 6700), (4676, 8060, 3643)), 2, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0004 : BasePool := (.leaf ⟨((-6931, -5380, -4808),
    (-4292,
    -2285, 8744), (-5800, 8120, -725)), 2, 2, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0005 : BasePool := (.node gPool8p90_pool90Part0003
    gPool8p90_pool90Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0006 : BasePool := (.node gPool8p90_pool90Part0002
    gPool8p90_pool90Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0007 : BasePool := (.leaf ⟨((-3973, -8620,
    -3164), (580, 3205, -9460), (9164, -3940, -773)), 2, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0008 : BasePool := (.leaf ⟨((9395, 3380, 640),
    (2740, -6227, -7336), (-2080, 7064, -6773)), 2, 5, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0009 : BasePool := (.node gPool8p90_pool90Part0007
    gPool8p90_pool90Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0010 : BasePool := (.leaf ⟨((5555, 3920,
    -7340), (-4880, 8683, 944), (6740, 3056, 6733)), 2, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0011 : BasePool := (.leaf ⟨((-6955, 5720, 4360),
    (5320, 8173, -2236), (-4840, 764, -8723)), 2, 5, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0012 : BasePool := (.node gPool8p90_pool90Part0010
    gPool8p90_pool90Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0013 : BasePool := (.node gPool8p90_pool90Part0009
    gPool8p90_pool90Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0014 : BasePool := (.node gPool8p90_pool90Part0006
    gPool8p90_pool90Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0015 : BasePool := (.leaf ⟨((6955, -3752, -6136), (-4360,
    4589, -7748), (5720, 8060, 1555)), 2, 5, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0016 : BasePool := (.leaf ⟨((-5365, 7480, 3920), (3016,
    6035, -7388), (-7888, -2780, -5491)), 3, 3, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0017 : BasePool := (.node gPool8p90_pool90Part0015
    gPool8p90_pool90Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0018 : BasePool := (.leaf ⟨((8845, -1120, 4540), (-1856,
    8075, 5608), (-4292, -5800, 6931)), 3, 3, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0019 : BasePool := (.leaf ⟨((3277, -9040, 2764), (2320,
    3605, 9040), (-9164, -2320, 3277)), 3, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0020 : BasePool := (.node gPool8p90_pool90Part0018
    gPool8p90_pool90Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0021 : BasePool := (.node gPool8p90_pool90Part0017
    gPool8p90_pool90Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0022 : BasePool := (.leaf ⟨((6009, -7938, -990), (-1638,
    -9,
    -9870), (7830, 6090, -1305)), 0, 1, 9,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0023 : BasePool := (.leaf ⟨((371, 8228, -5680), (-7900,
    3725, 4880), (6128, 4304, 6635)), 1, 1, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0024 : BasePool := (.node gPool8p90_pool90Part0022
    gPool8p90_pool90Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0025 : BasePool := (.leaf ⟨((-5075, 8120, -2900), (8584,
    5075, -812), (812, -2900, -9541)), 3, 3, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0026 : BasePool := (.leaf ⟨((4435, -7220, -5320), (-7220,
    -6395, 2660), (-5320, 2660, -8045)), 2, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0027 : BasePool := (.node gPool8p90_pool90Part0025
    gPool8p90_pool90Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0028 : BasePool := (.node gPool8p90_pool90Part0024
    gPool8p90_pool90Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0029 : BasePool := (.node gPool8p90_pool90Part0021
    gPool8p90_pool90Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0030 : BasePool := (.node gPool8p90_pool90Part0014
    gPool8p90_pool90Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0031 : BasePool := (.leaf ⟨((8505, -4470, 2790), (5250,
    7641, -3762), (-450, 4662,
    8841)), 0, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0032 : BasePool := (.leaf ⟨((-8525, 1900, -4880), (5228,
    3629, -7720), (304, -9128, -4085)),
    1, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0033 : BasePool := (.node gPool8p90_pool90Part0031
    gPool8p90_pool90Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0034 : BasePool := (.leaf ⟨((-3475, 9380, 200), (-3676,
    -1165, -9232), (-8632, -3280,
    3851)), 1, 3, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0035 : BasePool := (.leaf ⟨((8627, 5036, -560), (-1364,
    3373, 9320), (4880, -7960, 3595)),
    2, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0036 : BasePool := (.node gPool8p90_pool90Part0034
    gPool8p90_pool90Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0037 : BasePool := (.node gPool8p90_pool90Part0033
    gPool8p90_pool90Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0038 : BasePool := (.leaf ⟨((8173, 5764, -280), (5636,
    -8077, -1760), (-1240, 1280,
    -9845)), 2, 1, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0039 : BasePool := (.leaf ⟨((-965, -5380, 8380), (-9748,
    -1211, -1900), (2036, -8348,
    -5125)), 3, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0040 : BasePool := (.node gPool8p90_pool90Part0038
    gPool8p90_pool90Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0041 : BasePool := (.leaf ⟨((-4805, 8540, 2020), (3788,
    -59,
    9260), (7916, 5212,
    -3205)), 3, 4, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0042 : BasePool := (.leaf ⟨((-3335, -7406, 5842), (6670,
    -6233, -4094), (6670, 2530,
    7015)), 1, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0043 : BasePool := (.node gPool8p90_pool90Part0041
    gPool8p90_pool90Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0044 : BasePool := (.node gPool8p90_pool90Part0040
    gPool8p90_pool90Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0045 : BasePool := (.node gPool8p90_pool90Part0037
    gPool8p90_pool90Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0046 : BasePool := (.leaf ⟨((3733, 6160, 6944), (6160,
    3955,
    -6820), (-6944, 6820, -2317)), 2, 2, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0047 : BasePool := (.leaf ⟨((9331, -2020, 2992), (-1508,
    -9715,
    -1856), (3280, 1280, -9365)), 3, 3, 20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0048 : BasePool := (.node gPool8p90_pool90Part0046
    gPool8p90_pool90Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0049 : BasePool := (.leaf ⟨((2605, 8620, 4360), (-4756,
    5075, -7192), (-8408, -200, 5419)), 1, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0050 : BasePool := (.leaf ⟨((2387, 5684, 7880), (9716,
    -1363,
    -1960), (-40, 8120, -5845)), 1, 4, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0051 : BasePool := (.node gPool8p90_pool90Part0049
    gPool8p90_pool90Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0052 : BasePool := (.node gPool8p90_pool90Part0048
    gPool8p90_pool90Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0053 : BasePool := (.leaf ⟨((-3853, 9220, -496),
    (5380, 1805, -8240), (-7504, -3440, -5653)), 3, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0054 : BasePool := (.leaf ⟨((1495, -9890, -230),
    (3266, 713, -9430), (9338, 1334, 3335)), 1, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0055 : BasePool := (.node gPool8p90_pool90Part0053
    gPool8p90_pool90Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0056 : BasePool := (.leaf ⟨((-8315, -3380, 4420),
    (-3380, -3245, -8840), (4420, -8840, 1555)), 1, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0057 : BasePool := (.leaf ⟨((7335, 1530, -6630),
    (5202, -7545, 4014), (-4386, -6390, -6327)), 0, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0058 : BasePool := (.node gPool8p90_pool90Part0056
    gPool8p90_pool90Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0059 : BasePool := (.node gPool8p90_pool90Part0055
    gPool8p90_pool90Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0060 : BasePool := (.node gPool8p90_pool90Part0052
    gPool8p90_pool90Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0061 : BasePool := (.node gPool8p90_pool90Part0045
    gPool8p90_pool90Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0062 : BasePool := (.node gPool8p90_pool90Part0030
    gPool8p90_pool90Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0063 : BasePool := (.leaf ⟨((9715, -2204, 928), (1180,
    7795,
    6160), (-2080, -5872, 7829)), 1, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0064 : BasePool := (.leaf ⟨((8275, 4684, 3112), (5620,
    -7085, -4280), (200, 5288, -8491)), 1, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0065 : BasePool := (.node gPool8p90_pool90Part0063
    gPool8p90_pool90Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0066 : BasePool := (.leaf ⟨((-9043, -4024, -1460), (1576,
    43, -9880), (3980, -9160, 595)), 2, 1, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0067 : BasePool := (.leaf ⟨((-2549, 5680, 7832), (4432,
    7885, -4276), (-8600, 2380, -4525)), 2, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0068 : BasePool := (.node gPool8p90_pool90Part0066
    gPool8p90_pool90Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0069 : BasePool := (.node gPool8p90_pool90Part0065
    gPool8p90_pool90Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0070 : BasePool := (.leaf ⟨((-2923, 9040, -3136), (8240,
    4045, 3980), (4864, -1420, -8627)), 3, 3, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0071 : BasePool := (.leaf ⟨((4973, -164, -8680), (6236,
    7027, 3440), (6040, -7120, 3595)), 3, 4, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0072 : BasePool := (.node gPool8p90_pool90Part0070
    gPool8p90_pool90Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0073 : BasePool := (.leaf ⟨((-595, 9160, 3980), (9880,
    -43,
    1576), (1460, 4024, -9043)), 3, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0074 : BasePool := (.leaf ⟨((8505, 5166, 1038), (2790,
    -6087, 7434), (4470, -6030, -6615)), 0, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0075 : BasePool := (.node gPool8p90_pool90Part0073
    gPool8p90_pool90Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0076 : BasePool := (.node gPool8p90_pool90Part0072
    gPool8p90_pool90Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0077 : BasePool := (.node gPool8p90_pool90Part0069
    gPool8p90_pool90Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0078 : BasePool := (.leaf ⟨((-5365, -2320, 8120), (944,
    9395, 3308), (-8392, 2540, -4819)),
    1, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0079 : BasePool := (.leaf ⟨((5125, -8348, 2036), (-1900,
    1211, 9748), (-8380, -5380, -965)), 2, 5,
    21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0080 : BasePool := (.node gPool8p90_pool90Part0078
    gPool8p90_pool90Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0081 : BasePool := (.leaf ⟨((827, -7780, -6236), (5620,
    -4805, 6740), (-8236, -4060, 3973)), 2,
    3, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0082 : BasePool := (.leaf ⟨((-4915, 4880, 7220), (1280,
    -7795, 6140), (8620, 3940, 3205)), 1, 0, 3,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0083 : BasePool := (.node gPool8p90_pool90Part0081
    gPool8p90_pool90Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0084 : BasePool := (.node gPool8p90_pool90Part0080
    gPool8p90_pool90Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0085 : BasePool := (.leaf ⟨((7641, 5790, 2862), (2010,
    -6345, 7470), (6138, -5130, -6009)),
    0, 3, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0086 : BasePool := (.leaf ⟨((-3445, -4360, -8320), (-568,
    -8749, 4820), (-9376, 2132, 2765)), 1,
    1, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0087 : BasePool := (.node gPool8p90_pool90Part0085
    gPool8p90_pool90Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0088 : BasePool := (.leaf ⟨((139, -1760, -9848), (9152,
    -3955, 836), (-4040, -9020, 1555)), 1,
    2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0089 : BasePool := (.leaf ⟨((-2797, 7160, 6404), (1960,
    6955, -6920), (-9404, -680, -3347)), 1, 2, 9,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0090 : BasePool := (.node gPool8p90_pool90Part0088
    gPool8p90_pool90Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0091 : BasePool := (.node gPool8p90_pool90Part0087
    gPool8p90_pool90Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0092 : BasePool := (.node gPool8p90_pool90Part0084
    gPool8p90_pool90Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0093 : BasePool := (.node gPool8p90_pool90Part0077
    gPool8p90_pool90Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0094 : BasePool := (.leaf ⟨((-8173, -5320, -2236),
    (-5720,
    6955, 4360),
    (-764, 4840, -8723)), 1, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0095 : BasePool := (.leaf ⟨((-8581, -3308, -3940), (4700,
    -1925, -8620),
    (2092, -9244, 3205)), 3, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0096 : BasePool := (.node gPool8p90_pool90Part0094
    gPool8p90_pool90Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0097 : BasePool := (.leaf ⟨((365, -7580, -6520), (-7396,
    -4595,
    4928), (-6728, 4640, -5771)), 3, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0098 : BasePool := (.leaf ⟨((4393, -6670, -6026), (5474,
    -3335,
    7682), (-7130, -6670, 2185)), 3, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0099 : BasePool := (.node gPool8p90_pool90Part0097
    gPool8p90_pool90Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0100 : BasePool := (.node gPool8p90_pool90Part0096
    gPool8p90_pool90Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0101 : BasePool := (.leaf ⟨((1595, -1060, -9820),
    (-5452, -8389, 20), (-8236, 5348, -1915)), 1, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0102 : BasePool := (.leaf ⟨((5893, -7300, -3476), (2540,
    5755, -7780), (7676, 3700, 5243)), 3, 2, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0103 : BasePool := (.node gPool8p90_pool90Part0101
    gPool8p90_pool90Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0104 : BasePool := (.leaf ⟨((9541, -2900, -812), (1412,
    1925, 9716), (-2660, -9380, 2245)), 1, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0105 : BasePool := (.leaf ⟨((-2059, -2320, 9512), (7888,
    5365,
    3016), (-5800, 8120, 725)), 1, 3, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0106 : BasePool := (.node gPool8p90_pool90Part0104
    gPool8p90_pool90Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0107 : BasePool := (.node gPool8p90_pool90Part0103
    gPool8p90_pool90Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0108 : BasePool := (.node gPool8p90_pool90Part0100
    gPool8p90_pool90Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0109 : BasePool := (.leaf ⟨((9495, 1026,
    -2982), (2790, -7143, 6426), (-1470, -6930, -7065)), 0, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0110 : BasePool := (.leaf ⟨((4887, -8730,
    -66), (-2034, -1065, -9738), (8490, 4770, -2295)), 0, 3, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0111 : BasePool := (.node gPool8p90_pool90Part0109
    gPool8p90_pool90Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0112 : BasePool := (.leaf ⟨((-7929,
    5922, 1470), (-378, 1929, -9810), (-6090, -7830, -1305)), 0, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0113 : BasePool := (.leaf ⟨((2827, -8264,
    -4880), (-7736, -4973, 3940), (-5680, 2660, -7795)), 1, 1, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0114 : BasePool := (.node gPool8p90_pool90Part0112
    gPool8p90_pool90Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0115 : BasePool := (.node gPool8p90_pool90Part0111
    gPool8p90_pool90Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0116 : BasePool := (.leaf ⟨((6643, 6724, 3280), (6724,
    -3443, -6560), (-3280, 6560, -6805)), 1, 1, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0117 : BasePool := (.leaf ⟨((7675, -6380, 700), (6404,
    7685,
    -172), (-428, 580, 9979)), 1, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0118 : BasePool := (.node gPool8p90_pool90Part0116
    gPool8p90_pool90Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0119 : BasePool := (.leaf ⟨((2411, -4000, -8848), (9248,
    3725, 836), (2960, -8380, 4595)), 1, 3, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0120 : BasePool := (.leaf ⟨((6587,
    -2980, -6916), (4940, 8645, 980), (5684, -4060, 7163)), 1, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0121 : BasePool := (.node gPool8p90_pool90Part0119
    gPool8p90_pool90Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0122 : BasePool := (.node gPool8p90_pool90Part0118
    gPool8p90_pool90Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0123 : BasePool := (.node gPool8p90_pool90Part0115
    gPool8p90_pool90Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0124 : BasePool := (.node gPool8p90_pool90Part0108
    gPool8p90_pool90Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0125 : BasePool := (.node gPool8p90_pool90Part0093
    gPool8p90_pool90Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0126 : BasePool := (.node gPool8p90_pool90Part0062
    gPool8p90_pool90Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0127 : BasePool := (.leaf ⟨((9211, 1252, 3700), (-1100,
    9925, -620), (-3748, 164,
    9275)), 1, 4, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0128 : BasePool := (.leaf ⟨((9227, 2864, 2600), (-3664,
    8627, 3500), (-1240, -4180, 9005)),
    1, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0129 : BasePool := (.node gPool8p90_pool90Part0127
    gPool8p90_pool90Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0130 : BasePool := (.leaf ⟨((2059, -9512, 2320), (-9640,
    -1555, 2180), (-1712, -2684,
    -9485)), 1, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0131 : BasePool := (.leaf ⟨((7531, 592, -6560), (3760,
    7795,
    5020), (5408, -6244, 5645)),
    1, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0132 : BasePool := (.node gPool8p90_pool90Part0130
    gPool8p90_pool90Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0133 : BasePool := (.node gPool8p90_pool90Part0129
    gPool8p90_pool90Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0134 : BasePool := (.leaf ⟨((7301, 2132, 6500), (-6500,
    5125, 5620), (-2132,
    -8324, 5125)), 1, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0135 : BasePool := (.leaf ⟨((-2555, 2020, 9460), (9580,
    -827, 2764), (1340, 9764,
    -1723)), 1, 5, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0136 : BasePool := (.node gPool8p90_pool90Part0134
    gPool8p90_pool90Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0137 : BasePool := (.leaf ⟨((7085, -3016, -6388), (4280,
    -5365, 7280), (-5620,
    -7888, -2509)), 1, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0138 : BasePool := (.leaf ⟨((8525, 2192, -4756), (5200,
    -4619, 7192), (-620, -8600,
    -5075)), 1, 6, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0139 : BasePool := (.node gPool8p90_pool90Part0137
    gPool8p90_pool90Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0140 : BasePool := (.node gPool8p90_pool90Part0136
    gPool8p90_pool90Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0141 : BasePool := (.node gPool8p90_pool90Part0133
    gPool8p90_pool90Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0142 : BasePool := (.leaf ⟨((-9275, -3644, 892), (-620,
    3835,
    9220), (-3700, 8492, -3781)), 1, 6, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0143 : BasePool := (.leaf ⟨((5509, 5380, -6388), (-2188,
    8315,
    5116), (8060, -1420, 5755)), 2, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0144 : BasePool := (.node gPool8p90_pool90Part0142
    gPool8p90_pool90Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0145 : BasePool := (.leaf ⟨((-8749, 4820, 568), (2132,
    2765,
    9376), (4360, 8320, -3445)), 2, 2, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0146 : BasePool := (.leaf ⟨((9925, -620, 1100), (-164,
    -9275, -3748),
    (1252, 3700, -9211)), 2, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0147 : BasePool := (.node gPool8p90_pool90Part0145
    gPool8p90_pool90Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0148 : BasePool := (.node gPool8p90_pool90Part0144
    gPool8p90_pool90Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0149 : BasePool := (.leaf ⟨((4915, -428, -8704), (-8620,
    1229, -4928), (1280, 9920, 235)), 2, 5, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0150 : BasePool := (.leaf ⟨((-2285, 9724, -568), (-4420,
    -1555,
    -8840), (-8680, -1768, 4651)), 2, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0151 : BasePool := (.node gPool8p90_pool90Part0149
    gPool8p90_pool90Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0152 : BasePool := (.leaf ⟨((5515, 928, -8296), (-8320,
    1421, -5372), (680, 9860, 1555)), 2, 5, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0153 : BasePool := (.leaf ⟨((6805, 1312, -7216), (6560,
    -5491,
    5188), (-3280, -8260, -4595)), 2, 6, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0154 : BasePool := (.node gPool8p90_pool90Part0152
    gPool8p90_pool90Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0155 : BasePool := (.node gPool8p90_pool90Part0151
    gPool8p90_pool90Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0156 : BasePool := (.node gPool8p90_pool90Part0148
    gPool8p90_pool90Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0157 : BasePool := (.node gPool8p90_pool90Part0141
    gPool8p90_pool90Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0158 : BasePool := (.leaf ⟨((-2555,
    6860, 6820), (7292, -3269, 6020), (6356, 6508, -4165)), 3, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0159 : BasePool := (.leaf ⟨((-499, 6160,
    7868), (9968, -245, 824), (700, 7880, -6125)), 3, 2, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0160 : BasePool := (.node gPool8p90_pool90Part0158
    gPool8p90_pool90Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0161 : BasePool := (.leaf ⟨((-5771, 4640,
    -6728), (4928, -4595, -7396), (-6520, -7580, 365)), 3, 2, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0162 : BasePool := (.leaf ⟨((7301, -4940,
    -4732), (4732, 8645, -1724), (4940, -980, 8645)), 3, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0163 : BasePool := (.node gPool8p90_pool90Part0161
    gPool8p90_pool90Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0164 : BasePool := (.node gPool8p90_pool90Part0160
    gPool8p90_pool90Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0165 : BasePool := (.leaf ⟨((9019, -4060, -1508), (3508,
    4805, 8044), (-2540, -7780, 5755)), 3, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0166 : BasePool := (.leaf ⟨((-3973, 8620, 3164), (-580,
    3205, -9460), (-9164, -3940, -773)), 3, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0167 : BasePool := (.node gPool8p90_pool90Part0165
    gPool8p90_pool90Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0168 : BasePool := (.leaf ⟨((8627, -4880, 1364), (-560,
    -3595, -9320), (5036, 7960, -3373)), 3, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0169 : BasePool := (.leaf ⟨((9997, -400, 4), (400, 9995,
    -200), (4, 200, 10003)), 3, 3, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0170 : BasePool := (.node gPool8p90_pool90Part0168
    gPool8p90_pool90Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0171 : BasePool := (.node gPool8p90_pool90Part0167
    gPool8p90_pool90Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0172 : BasePool := (.node gPool8p90_pool90Part0164
    gPool8p90_pool90Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0173 : BasePool := (.leaf ⟨((8491, 200, -5288), (3112,
    -8275, 4684), (-4280, -5620, -7085)), 3, 3, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0174 : BasePool := (.leaf ⟨((-8749, -4820, -568), (-2132,
    2765, 9376), (-4360, 8320, -3445)), 3, 3, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0175 : BasePool := (.node gPool8p90_pool90Part0173
    gPool8p90_pool90Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0176 : BasePool := (.leaf ⟨((-9019, -2540, -3508),
    (-1508,
    -5755, 8044), (-4060, 7780, 4805)), 3, 3, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0177 : BasePool := (.leaf ⟨((-6413, 4220, -6416), (7300,
    755, -6800), (-2384, -9040, -3563)), 3, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0178 : BasePool := (.node gPool8p90_pool90Part0176
    gPool8p90_pool90Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0179 : BasePool := (.node gPool8p90_pool90Part0175
    gPool8p90_pool90Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0180 : BasePool := (.leaf ⟨((-7493, 2540, 6124), (1180,
    9605, -2540), (-6524, -1180, -7493)), 3, 3,
    19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0181 : BasePool := (.leaf ⟨((-197, 7340, 6796), (6940,
    -4795, 5380), (7204, 4820, -4997)), 3, 3, 22,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0182 : BasePool := (.node gPool8p90_pool90Part0180
    gPool8p90_pool90Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0183 : BasePool := (.leaf ⟨((4613, -5684, -6820), (-1316,
    7163, -6860), (8780, 4060, 2555)), 3, 4, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0184 : BasePool := (.leaf ⟨((-9659, -2188, 1420), (1660,
    -955, 9820), (-2012, 9716, 1285)), 3, 4, 7,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0185 : BasePool := (.node gPool8p90_pool90Part0183
    gPool8p90_pool90Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0186 : BasePool := (.node gPool8p90_pool90Part0182
    gPool8p90_pool90Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0187 : BasePool := (.node gPool8p90_pool90Part0179
    gPool8p90_pool90Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0188 : BasePool := (.node gPool8p90_pool90Part0172
    gPool8p90_pool90Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0189 : BasePool := (.node gPool8p90_pool90Part0157
    gPool8p90_pool90Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0190 : BasePool := (.leaf ⟨((5051, 532, -8620), (-6460,
    -6395,
    -4180), (-5732, 7676, -2885)), 3, 4, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0191 : BasePool := (.leaf ⟨((-3563, 2384, 9040), (6416,
    -6413,
    4220), (6800, 7300, 755)), 3, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0192 : BasePool := (.node gPool8p90_pool90Part0190
    gPool8p90_pool90Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0193 : BasePool := (.leaf ⟨((2675, -6500, -7120), (-9628,
    -1421, -2320), (496, 7472, -6635)), 3, 4, 22, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0194 : BasePool := (.leaf ⟨((-9485, 3164, 352), (-2980,
    -8435,
    -4480), (-1120, -4352, 8939)), 3, 5, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0195 : BasePool := (.node gPool8p90_pool90Part0193
    gPool8p90_pool90Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0196 : BasePool := (.node gPool8p90_pool90Part0192
    gPool8p90_pool90Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0197 : BasePool := (.leaf ⟨((-6805, 7120, 1760),
    (-7120, -5837, -3916), (-1760, -3916, 9037)), 3, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0198 : BasePool := (.leaf ⟨((5435, -6356, 5492),
    (3620, 7675, 5300), (-7580, -892, 6469)), 3, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0199 : BasePool := (.node gPool8p90_pool90Part0197
    gPool8p90_pool90Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0200 : BasePool := (.leaf ⟨((-5125, -2132,
    8324), (6500, -7301, 2132), (5620, 6500, 5125)), 3, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0201 : BasePool := (.leaf ⟨((-5125, -284, 8588),
    (-5620, 7675, -3100), (-6500, -6412, -4091)), 3, 5, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0202 : BasePool := (.node gPool8p90_pool90Part0200
    gPool8p90_pool90Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0203 : BasePool := (.node gPool8p90_pool90Part0199
    gPool8p90_pool90Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0204 : BasePool := (.node gPool8p90_pool90Part0196
    gPool8p90_pool90Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0205 : BasePool := (.leaf ⟨((-4525, 4276, 7832), (-2380,
    7885, -5680), (-8600, -4432, -2549)), 3, 6, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0206 : BasePool := (.leaf ⟨((-3725, 9104, 1828), (-4880,
    -3595, 7960), (7900, 2072, 5779)), 3, 6, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0207 : BasePool := (.node gPool8p90_pool90Part0205
    gPool8p90_pool90Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0208 : BasePool := (.leaf ⟨((9715, 2204, 928), (-1180,
    7795,
    -6160), (-2080, 5872, 7829)), 3, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0209 : BasePool := (.leaf ⟨((-8851, -4040, 2332), (-3832,
    3445, -8576), (2660, -8480, -4595)), 4, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0210 : BasePool := (.node gPool8p90_pool90Part0208
    gPool8p90_pool90Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0211 : BasePool := (.node gPool8p90_pool90Part0207
    gPool8p90_pool90Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0212 : BasePool := (.leaf ⟨((7405, 4220, 5240), (4,
    -7795,
    6272), (6728, -4640, -5771)), 4, 2, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0213 : BasePool := (.leaf ⟨((8813, 1060, -4616), (-4700,
    755, -8800), (-584, 9920, 1163)), 4, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0214 : BasePool := (.node gPool8p90_pool90Part0212
    gPool8p90_pool90Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0215 : BasePool := (.leaf ⟨((-4997, 7220, 4796), (-7580,
    -955, -6460), (-4204, -6860, 5947)), 4, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0216 : BasePool := (.leaf ⟨((10003, 200, -4), (200,
    -9995,
    400), (4, -400, -9997)), 4, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0217 : BasePool := (.node gPool8p90_pool90Part0215
    gPool8p90_pool90Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0218 : BasePool := (.node gPool8p90_pool90Part0214
    gPool8p90_pool90Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0219 : BasePool := (.node gPool8p90_pool90Part0211
    gPool8p90_pool90Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0220 : BasePool := (.node gPool8p90_pool90Part0204
    gPool8p90_pool90Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0221 : BasePool := (.leaf ⟨((-7379, -3028, -6040),
    (-6700,
    2125, 7120), (-872, 9296,
    -3595)), 4, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0222 : BasePool := (.leaf ⟨((-9965, -580, 680), (-892,
    6931,
    -7160), (-56, -7192, -6955)),
    4, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0223 : BasePool := (.node gPool8p90_pool90Part0221
    gPool8p90_pool90Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0224 : BasePool := (.leaf ⟨((-9541, -1412, -2660),
    (-2900,
    1925, 9380), (-812, 9716,
    -2245)), 4, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0225 : BasePool := (.leaf ⟨((9605, -2540, 1180), (2108,
    3781, -9020), (1844, 8908, 4165)),
    4, 4, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0226 : BasePool := (.node gPool8p90_pool90Part0224
    gPool8p90_pool90Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0227 : BasePool := (.node gPool8p90_pool90Part0223
    gPool8p90_pool90Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0228 : BasePool := (.leaf ⟨((8821, 872, 4640), (680,
    -9965,
    580), (4672, -196,
    -8845)), 4, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0229 : BasePool := (.leaf ⟨((-5771, -1672, 8000), (8120,
    -2285, 5380), (928, 9596, 2675)),
    4, 4, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0230 : BasePool := (.node gPool8p90_pool90Part0228
    gPool8p90_pool90Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0231 : BasePool := (.leaf ⟨((-5845, 5128, -6296), (4840,
    8429, 2372), (6520, -1660,
    -7405)), 4, 5, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0232 : BasePool := (.leaf ⟨((-6805, 304, -7328), (-7120,
    2125, 6700), (1760, 9772,
    -1229)), 4, 5, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0233 : BasePool := (.node gPool8p90_pool90Part0231
    gPool8p90_pool90Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0234 : BasePool := (.node gPool8p90_pool90Part0230
    gPool8p90_pool90Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0235 : BasePool := (.node gPool8p90_pool90Part0227
    gPool8p90_pool90Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0236 : BasePool := (.leaf ⟨((3245, -8756, 3592), (8180,
    685,
    -5720), (4760, 4792, 7381)), 4, 5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0237 : BasePool := (.leaf ⟨((-3445, 9160, 2080), (-4360,
    403, -8996),
    (-8320, -4004, 3853)), 4, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0238 : BasePool := (.node gPool8p90_pool90Part0236
    gPool8p90_pool90Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0239 : BasePool := (.leaf ⟨((5965, -7732, -2176), (7220,
    6349,
    -2768), (3520, 80, 9365)), 4, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0240 : BasePool := (.leaf ⟨((4165, -8932, 1724), (8780,
    3451, -3332),
    (2380, 2900, 9275)), 4, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0241 : BasePool := (.node gPool8p90_pool90Part0239
    gPool8p90_pool90Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0242 : BasePool := (.node gPool8p90_pool90Part0238
    gPool8p90_pool90Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0243 : BasePool := (.leaf ⟨((8645, 4060, 2980), (-980,
    7163,
    -6916), (-4940, 5684, 6587)), 4, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0244 : BasePool := (.leaf ⟨((5075, 7192, -4756), (5800,
    -6931,
    -4292), (-6380, -580, -7685)), 3, 6, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0245 : BasePool := (.node gPool8p90_pool90Part0243
    gPool8p90_pool90Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0246 : BasePool := (.leaf ⟨((-5845, 7480, 3160), (-8120,
    -5365, -2320), (-40, -3920, 9205)), 4, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0247 : BasePool := (.leaf ⟨((6009, 7938, 990), (1638, -9,
    -9870), (-7830, 6090, -1305)), 0, 4, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0248 : BasePool := (.node gPool8p90_pool90Part0246
    gPool8p90_pool90Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0249 : BasePool := (.node gPool8p90_pool90Part0245
    gPool8p90_pool90Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0250 : BasePool := (.node gPool8p90_pool90Part0242
    gPool8p90_pool90Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0251 : BasePool := (.node gPool8p90_pool90Part0235
    gPool8p90_pool90Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0252 : BasePool := (.node gPool8p90_pool90Part0220
    gPool8p90_pool90Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0253 : BasePool := (.node gPool8p90_pool90Part0189
    gPool8p90_pool90Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0254 : BasePool := (.node gPool8p90_pool90Part0126
    gPool8p90_pool90Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0255 : BasePool := (.leaf ⟨((7575, -6534, 162), (4050,
    4887,
    7734), (-5130, -5790, 6345)), 0, 6, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0256 : BasePool := (.leaf ⟨((4281, 8730, -2358), (-2610,
    -1305, -9570), (-8658, 4710, 1719)), 0, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0257 : BasePool := (.node gPool8p90_pool90Part0255
    gPool8p90_pool90Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0258 : BasePool := (.leaf ⟨((-7911, 4698, -3930), (-1998,
    4089, 8910), (5790, 7830, -2295)), 0, 4, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0259 : BasePool := (.leaf ⟨((-6035, -2780, 7480), (4964,
    6035, 6248), (-6248, 7480, -2261)), 1, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0260 : BasePool := (.node gPool8p90_pool90Part0258
    gPool8p90_pool90Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0261 : BasePool := (.node gPool8p90_pool90Part0257
    gPool8p90_pool90Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0262 : BasePool := (.leaf ⟨((-3725, 4000, 8380), (-9248,
    -2411, -2960), (836, -8848, 4595)), 1, 4,
    22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0263 : BasePool := (.leaf ⟨((5555, -1708, 8144), (-6740,
    4819, 5608), (-4880, -8600, 1525)), 1, 6, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0264 : BasePool := (.node gPool8p90_pool90Part0262
    gPool8p90_pool90Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0265 : BasePool := (.leaf ⟨((-6955, 5720, -4360), (5320,
    8173, 2236), (4840, -764, -8723)), 1, 6,
    15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0266 : BasePool := (.leaf ⟨((-6005, -4640, -6520),
    (-2048,
    -6989, 6860), (-7736, 5452, 3245)), 2, 1, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0267 : BasePool := (.node gPool8p90_pool90Part0265
    gPool8p90_pool90Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0268 : BasePool := (.node gPool8p90_pool90Part0264
    gPool8p90_pool90Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0269 : BasePool := (.node gPool8p90_pool90Part0261
    gPool8p90_pool90Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0270 : BasePool := (.leaf ⟨((-9715, -2320, 580), (2384,
    -9205, 3112), (-188, 3160,
    9491)), 2, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0271 : BasePool := (.leaf ⟨((-7829, 1120, 6128), (3872,
    -6835, 6196), (4880, 7220, 4915)),
    2, 2, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0272 : BasePool := (.node gPool8p90_pool90Part0270
    gPool8p90_pool90Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0273 : BasePool := (.leaf ⟨((2605, -4280, 8660), (9544,
    -245, -2992), (1492, 9040, 4019)),
    2, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0274 : BasePool := (.leaf ⟨((5075, 6380, 5800), (-8404,
    5165, 1672), (-1928, -5720, 7979)), 2, 3,
    16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0275 : BasePool := (.node gPool8p90_pool90Part0273
    gPool8p90_pool90Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0276 : BasePool := (.node gPool8p90_pool90Part0272
    gPool8p90_pool90Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0277 : BasePool := (.leaf ⟨((9611, 1760, 2152), (-2048,
    -755, 9764), (1880, -9820,
    -365)), 2, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0278 : BasePool := (.leaf ⟨((-5365, -8120, -2320),
    (-8392,
    4819, 2540), (-944, 3308,
    -9395)), 3, 1, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0279 : BasePool := (.node gPool8p90_pool90Part0277
    gPool8p90_pool90Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0280 : BasePool := (.leaf ⟨((-1459, -7412, 6560), (-9460,
    2995, 1280), (-2912,
    -6016, -7445)), 3, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0281 : BasePool := (.leaf ⟨((5971, 4940, 6328), (7028,
    595,
    -7096), (-3880, 8680,
    -3115)), 3, 2, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0282 : BasePool := (.node gPool8p90_pool90Part0280
    gPool8p90_pool90Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0283 : BasePool := (.node gPool8p90_pool90Part0279
    gPool8p90_pool90Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0284 : BasePool := (.node gPool8p90_pool90Part0276
    gPool8p90_pool90Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0285 : BasePool := (.node gPool8p90_pool90Part0269
    gPool8p90_pool90Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0286 : BasePool := (.leaf ⟨((2125, -7120, 6700), (304,
    -6805, -7328), (9772, 1760, -1229)), 3, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0287 : BasePool := (.leaf ⟨((4019, -3440, 8492), (7792,
    -3595, -5144), (4820, 8680, 1235)), 3, 2, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0288 : BasePool := (.node gPool8p90_pool90Part0286
    gPool8p90_pool90Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0289 : BasePool := (.leaf ⟨((2419, 9008, -3620),
    (-560, -3595, -9320), (-9692, 2456, -365)), 3, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0290 : BasePool := (.leaf ⟨((4147, -6496, -6380),
    (-1504, -7403, 6560), (-8980, -1760, -4045)), 3, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0291 : BasePool := (.node gPool8p90_pool90Part0289
    gPool8p90_pool90Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0292 : BasePool := (.node gPool8p90_pool90Part0288
    gPool8p90_pool90Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0293 : BasePool := (.leaf ⟨((5845,
    -6472, -4904), (-3160, -7379, 5972), (-7480, -1940, -6355)), 3, 6, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0294 : BasePool := (.leaf ⟨((-3115,
    3880, 8680), (-8584, -5075, -812), (4088, -7700, 4909)), 4, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0295 : BasePool := (.node gPool8p90_pool90Part0293
    gPool8p90_pool90Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0296 : BasePool := (.leaf ⟨((-6085,
    -6020, -5180), (7924, -4165, -4468), (532, -6820, 7301)), 4, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0297 : BasePool := (.leaf ⟨((-8845, 4060,
    2320), (1828, 7571, -6280), (-4304, -5128, -7435)), 4, 4, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0298 : BasePool := (.node gPool8p90_pool90Part0296
    gPool8p90_pool90Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0299 : BasePool := (.node gPool8p90_pool90Part0295
    gPool8p90_pool90Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0300 : BasePool := (.node gPool8p90_pool90Part0292
    gPool8p90_pool90Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0301 : BasePool := (.leaf ⟨((-9205, 40, -3920), (-3752,
    -2989, 8780), (-1136, 9548, 2765)), 4, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0302 : BasePool := (.leaf ⟨((-6131, -7792, 1340), (6640,
    -5995, -4480), (4292, -1856, 8845)), 4, 4, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0303 : BasePool := (.node gPool8p90_pool90Part0301
    gPool8p90_pool90Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0304 : BasePool := (.leaf ⟨((-5995, -8000, 400), (-4480,
    3763, 8116), (-6640, 4684, -5837)), 4, 6, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0305 : BasePool := (.leaf ⟨((9005, -3500, -2600), (4180,
    8627, 2864), (1240, -3664, 9227)), 4, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0306 : BasePool := (.node gPool8p90_pool90Part0304
    gPool8p90_pool90Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0307 : BasePool := (.node gPool8p90_pool90Part0303
    gPool8p90_pool90Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0308 : BasePool := (.leaf ⟨((365, 1880, -9820), (-2152,
    9611, 1760), (9764, 2048, 755)), 1, 4, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0309 : BasePool := (.leaf ⟨((6635, 4880, 5680), (-7088,
    6541, 2660), (-2416, -5788, 7795)), 2, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0310 : BasePool := (.node gPool8p90_pool90Part0308
    gPool8p90_pool90Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0311 : BasePool := (.leaf ⟨((-2939, -8852, 3620), (-6460,
    -955, -7580), (7052, -4564, -5435)), 2, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0312 : BasePool := (.leaf ⟨((9275, 620, 3700), (-3644,
    3835,
    8492), (-892, -9220, 3781)), 2, 3, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0313 : BasePool := (.node gPool8p90_pool90Part0311
    gPool8p90_pool90Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0314 : BasePool := (.node gPool8p90_pool90Part0310
    gPool8p90_pool90Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0315 : BasePool := (.node gPool8p90_pool90Part0307
    gPool8p90_pool90Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0316 : BasePool := (.node gPool8p90_pool90Part0300
    gPool8p90_pool90Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0317 : BasePool := (.node gPool8p90_pool90Part0285
    gPool8p90_pool90Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0318 : BasePool := (.leaf ⟨((6395, 7676, 532), (-4180,
    2885,
    8620), (6460,
    -5732, 5051)), 2, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0319 : BasePool := (.leaf ⟨((-6413, -7300, -2384),
    (-4220,
    755, 9040), (-6416, 6800,
    -3563)), 3, 2, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0320 : BasePool := (.node gPool8p90_pool90Part0318
    gPool8p90_pool90Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0321 : BasePool := (.leaf ⟨((3733, -6160, 6944), (-6160,
    3955, 6820), (-6944,
    -6820, -2317)), 4, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0322 : BasePool := (.leaf ⟨((-4717, -7160, -5156), (4040,
    3445, -8480), (7844,
    -6080, 1267)), 4, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0323 : BasePool := (.node gPool8p90_pool90Part0321
    gPool8p90_pool90Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0324 : BasePool := (.node gPool8p90_pool90Part0320
    gPool8p90_pool90Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0325 : BasePool := (.leaf ⟨((6955, -5320, -4840), (6920,
    3115,
    6520), (-1960, -7880, 5845)), 4, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0326 : BasePool := (.leaf ⟨((5051, -532, 8620), (6460,
    -6395,
    -4180), (5732, 7676, -2885)), 2, 1, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0327 : BasePool := (.node gPool8p90_pool90Part0325
    gPool8p90_pool90Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0328 : BasePool := (.leaf ⟨((-5675, 5992, -5656), (1400,
    7469, 6508), (8120, 2900, -5075)), 2, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0329 : BasePool := (.leaf ⟨((6955, -1960, -6920), (1352,
    9811,
    -1420), (7064, 52, 7085)), 3, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0330 : BasePool := (.node gPool8p90_pool90Part0328
    gPool8p90_pool90Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0331 : BasePool := (.node gPool8p90_pool90Part0327
    gPool8p90_pool90Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0332 : BasePool := (.node gPool8p90_pool90Part0324
    gPool8p90_pool90Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0333 : BasePool := (.leaf ⟨((-9877, 1120, 1136),
    (1120, -205, 9940), (1136, 9940, 77)), 3, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0334 : BasePool := (.leaf ⟨((2005, -7720, -6040), (9800,
    1453, 1396), (-200, -6196, 7853)), 4, 6, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0335 : BasePool := (.node gPool8p90_pool90Part0333
    gPool8p90_pool90Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0336 : BasePool := (.leaf ⟨((9355, 440, -3520), (3080,
    -5933, 7444), (-1760, -8044, -5683)), 4, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0337 : BasePool := (.leaf ⟨((-8005, 5380, 2660), (-4420,
    -2285, -8680), (-4060, -8120, 4205)), 3, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0338 : BasePool := (.node gPool8p90_pool90Part0336
    gPool8p90_pool90Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0339 : BasePool := (.node gPool8p90_pool90Part0335
    gPool8p90_pool90Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0340 : BasePool := (.leaf ⟨((595, -1460,
    9880), (-3980, 9043, 1576), (-9160, -4024, -43)), 1, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0341 : BasePool := (.leaf ⟨((2675, 6500, 7120),
    (9628, -1421, -2320), (-496, 7472, -6635)), 2, 1, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0342 : BasePool := (.node gPool8p90_pool90Part0340
    gPool8p90_pool90Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0343 : BasePool := (.leaf ⟨((1165, -6944,
    -7108), (9920, 395, 1240), (-580, -7192, 6931)), 2, 6, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0344 : BasePool := (.leaf ⟨((-5299, -332, 8480),
    (2740, 9395, 2080), (-8032, 3424, -4885)), 3, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0345 : BasePool := (.node gPool8p90_pool90Part0343
    gPool8p90_pool90Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0346 : BasePool := (.node gPool8p90_pool90Part0342
    gPool8p90_pool90Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0347 : BasePool := (.node gPool8p90_pool90Part0339
    gPool8p90_pool90Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0348 : BasePool := (.node gPool8p90_pool90Part0332
    gPool8p90_pool90Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0349 : BasePool := (.leaf ⟨((-8749, -4820, 568), (-2132,
    2765, -9376), (4360, -8320, -3445)), 4, 2, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0350 : BasePool := (.leaf ⟨((-3323, -9380, -1036),
    (-3500,
    2245, -9100), (8764, -2660, -4027)), 2, 3, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0351 : BasePool := (.node gPool8p90_pool90Part0349
    gPool8p90_pool90Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0352 : BasePool := (.leaf ⟨((-9595, 2828, 196), (-2660,
    -9221, 2828), (980, 2660, 9595)), 2, 6, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0353 : BasePool := (.leaf ⟨((3835, 5876, 7132), (-9220,
    1915, 3380), (620, -7868, 6149)), 3, 6, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0354 : BasePool := (.node gPool8p90_pool90Part0352
    gPool8p90_pool90Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0355 : BasePool := (.node gPool8p90_pool90Part0351
    gPool8p90_pool90Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0356 : BasePool := (.leaf ⟨((-3307, -4640, 8224), (1120,
    -8845, -4540), (9376, -580, 3443)), 4, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0357 : BasePool := (.leaf ⟨((-2005, -9800, 200), (200,
    -245,
    -10000), (9800, -2000, 245)), 3, 0, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0358 : BasePool := (.node gPool8p90_pool90Part0356
    gPool8p90_pool90Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0359 : BasePool := (.leaf ⟨((-955, -7220, -6860), (-620,
    -6835, 7280), (-9940, 1120, 205)), 4, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0360 : BasePool := (.leaf ⟨((-2583, -3510, -9006),
    (-7506,
    -5145, 4158), (-6090, 7830, -1305)), 0, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0361 : BasePool := (.node gPool8p90_pool90Part0359
    gPool8p90_pool90Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0362 : BasePool := (.node gPool8p90_pool90Part0358
    gPool8p90_pool90Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0363 : BasePool := (.node gPool8p90_pool90Part0355
    gPool8p90_pool90Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0364 : BasePool := (.leaf ⟨((-2871, 4470, 8478), (9570,
    855,
    2790), (522, 8910, -4521)), 0, 3, 19,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0365 : BasePool := (.leaf ⟨((-729, 9978, -90), (9678,
    729,
    2430), (2430, 90, -9705)), 0, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0366 : BasePool := (.node gPool8p90_pool90Part0364
    gPool8p90_pool90Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0367 : BasePool := (.leaf ⟨((1805, 5312, -8284), (640,
    8341,
    5488), (9820, -1520, 1165)), 1, 5, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0368 : BasePool := (.leaf ⟨((6005, -4960, 6280), (2432,
    -6349, -7340), (7624, 5932, -2605)), 2, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0369 : BasePool := (.node gPool8p90_pool90Part0367
    gPool8p90_pool90Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0370 : BasePool := (.node gPool8p90_pool90Part0366
    gPool8p90_pool90Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0371 : BasePool := (.leaf ⟨((1915, -3380, -9220), (-7868,
    -6149, 620), (-5876, 7132, -3835)), 2, 1, 13,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0372 : BasePool := (.leaf ⟨((-365, -1880, -9820), (-9976,
    725, 232), (668, 9800, -1901)), 2, 2, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0373 : BasePool := (.node gPool8p90_pool90Part0371
    gPool8p90_pool90Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0374 : BasePool := (.leaf ⟨((3149, -9460, 832), (9332,
    3245,
    1576), (-1760, 280, 9845)), 2, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0375 : BasePool := (.leaf ⟨((9205, -3752, 1136), (40,
    2989,
    9548), (-3920, -8780, 2765)), 2, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0376 : BasePool := (.node gPool8p90_pool90Part0374
    gPool8p90_pool90Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0377 : BasePool := (.node gPool8p90_pool90Part0373
    gPool8p90_pool90Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0378 : BasePool := (.node gPool8p90_pool90Part0370
    gPool8p90_pool90Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0379 : BasePool := (.node gPool8p90_pool90Part0363
    gPool8p90_pool90Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0380 : BasePool := (.node gPool8p90_pool90Part0348
    gPool8p90_pool90Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0381 : BasePool := (.node gPool8p90_pool90Part0317
    gPool8p90_pool90Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0382 : BasePool := (.leaf ⟨((-8747, -4696, 1240), (2296,
    -1747, 9580),
    (-4280, 8660, 2605)), 3, 1, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0383 : BasePool := (.leaf ⟨((-5243, 7676, 3700), (3476,
    5893, -7300),
    (-7780, -2540, -5755)), 3, 1, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0384 : BasePool := (.node gPool8p90_pool90Part0382
    gPool8p90_pool90Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0385 : BasePool := (.leaf ⟨((-7685, 6380, 580), (-6404,
    -7675,
    -428), (172, -700, 9979)), 3, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0386 : BasePool := (.leaf ⟨((9605, -1940, -2020), (-2020,
    -9797, -196),
    (-1940, 596, -9797)), 3, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0387 : BasePool := (.node gPool8p90_pool90Part0385
    gPool8p90_pool90Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0388 : BasePool := (.node gPool8p90_pool90Part0384
    gPool8p90_pool90Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0389 : BasePool := (.leaf ⟨((-3323, -8260, -4564), (-140,
    -4795, 8780), (-9436, 2980, 1477)), 4, 2, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0390 : BasePool := (.leaf ⟨((-2933, 8120, -5056), (3080,
    -4205,
    -8540), (-9056, -4060, -1267)), 4, 3, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0391 : BasePool := (.node gPool8p90_pool90Part0389
    gPool8p90_pool90Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0392 : BasePool := (.leaf ⟨((-7301, 6380, 2468), (6268,
    7685, -1324), (-2740, 580, -9605)), 4, 3, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0393 : BasePool := (.leaf ⟨((9205, -3880, 560), (1624,
    5075,
    8468), (-3568, -7700, 5299)), 4, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0394 : BasePool := (.node gPool8p90_pool90Part0392
    gPool8p90_pool90Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0395 : BasePool := (.node gPool8p90_pool90Part0391
    gPool8p90_pool90Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0396 : BasePool := (.node gPool8p90_pool90Part0388
    gPool8p90_pool90Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0397 : BasePool := (.leaf ⟨((-8435, 3164,
    4352), (2980, 9485, -1120), (-4480, 352, -8939)), 4, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0398 : BasePool := (.leaf ⟨((6355, -2488, 7316),
    (-6040, 4309, 6712), (-4820, -8680, 1235)), 4, 5, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0399 : BasePool := (.node gPool8p90_pool90Part0397
    gPool8p90_pool90Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0400 : BasePool := (.leaf ⟨((7795, 2204,
    -5872), (-1180, 9715, 2080), (6160, -928, 7829)), 4, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0401 : BasePool := (.leaf ⟨((-3245, 5452, -7736),
    (6860, 6989, 2048), (6520, -4640, -6005)), 1, 6, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0402 : BasePool := (.node gPool8p90_pool90Part0400
    gPool8p90_pool90Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0403 : BasePool := (.node gPool8p90_pool90Part0399
    gPool8p90_pool90Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0404 : BasePool := (.leaf ⟨((5515, -928,
    8296), (8320, 1421, -5372), (-680, 9860, 1555)), 3, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0405 : BasePool := (.leaf ⟨((-245, 6640, 7480),
    (-10000, -13, -316), (-200, -7484, 6637)), 1, 6, 19, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0406 : BasePool := (.node gPool8p90_pool90Part0404
    gPool8p90_pool90Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0407 : BasePool := (.leaf ⟨((7675, 6380, -700),
    (-6404, 7685, -172), (428, 580, 9979)), 4, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0408 : BasePool := (.leaf ⟨((2995, 4820, 8240), (-8404,
    -2765, 4672), (4528, -8320, 3221)), 4, 3, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0409 : BasePool := (.node gPool8p90_pool90Part0407
    gPool8p90_pool90Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0410 : BasePool := (.node gPool8p90_pool90Part0406
    gPool8p90_pool90Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0411 : BasePool := (.node gPool8p90_pool90Part0403
    gPool8p90_pool90Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0412 : BasePool := (.node gPool8p90_pool90Part0396
    gPool8p90_pool90Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0413 : BasePool := (.leaf ⟨((3475, -4700, -8120), (5788,
    -5741, 5800), (-7384, -6712, 725)), 1, 1, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0414 : BasePool := (.leaf ⟨((-9325, -3100, -1880), (2012,
    -109, -9800), (3016, -9512, 725)), 2, 1, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0415 : BasePool := (.node gPool8p90_pool90Part0413
    gPool8p90_pool90Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0416 : BasePool := (.leaf ⟨((6779, 2180, -7028), (6028,
    3835, 7004), (4220, -8980, 1285)), 2, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0417 : BasePool := (.leaf ⟨((-499, -6160, -7868), (-9968,
    -245, 824), (-700, 7880, -6125)), 2, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0418 : BasePool := (.node gPool8p90_pool90Part0416
    gPool8p90_pool90Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0419 : BasePool := (.node gPool8p90_pool90Part0415
    gPool8p90_pool90Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0420 : BasePool := (.leaf ⟨((5165, -8404, 1672), (6380,
    5075, 5800), (-5720, -1928, 7979)), 2, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0421 : BasePool := (.leaf ⟨((-9325, -1880, -3100),
    (-3016,
    -725, 9512), (-2012, 9800, 109)), 3, 2, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0422 : BasePool := (.node gPool8p90_pool90Part0420
    gPool8p90_pool90Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0423 : BasePool := (.leaf ⟨((3731, 8680, -3292), (-8792,
    2165, -4256), (-2980, 4480, 8435)), 3, 2, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0424 : BasePool := (.leaf ⟨((4525, -5452, -7064), (3700,
    -6061, 7048), (-8120, -5800, -725)), 3, 6, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0425 : BasePool := (.node gPool8p90_pool90Part0423
    gPool8p90_pool90Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0426 : BasePool := (.node gPool8p90_pool90Part0422
    gPool8p90_pool90Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0427 : BasePool := (.node gPool8p90_pool90Part0419
    gPool8p90_pool90Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0428 : BasePool := (.leaf ⟨((595, 2312, -9716), (4760,
    8491,
    2312), (8780, -4760,
    -595)), 3, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0429 : BasePool := (.leaf ⟨((5069, 3700, 7792), (-8308,
    4525, 3256), (-2320, -8120,
    5365)), 4, 2, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0430 : BasePool := (.node gPool8p90_pool90Part0428
    gPool8p90_pool90Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0431 : BasePool := (.leaf ⟨((-3115, 1624, -9368), (-7880,
    5075, 3500), (5320, 8468,
    -301)), 4, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0432 : BasePool := (.leaf ⟨((2555, 9580, -1340), (-2020,
    -827, -9764), (-9460, 2764, 1723)),
    4, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0433 : BasePool := (.node gPool8p90_pool90Part0431
    gPool8p90_pool90Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0434 : BasePool := (.node gPool8p90_pool90Part0430
    gPool8p90_pool90Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0435 : BasePool := (.leaf ⟨((-59, -9260, -3788), (-5212,
    -3205, 7916), (-8540,
    2020, -4805)), 1, 3, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0436 : BasePool := (.leaf ⟨((-755, -5104, 8572), (-1520,
    8555, 4960), (-9860, -928,
    -1421)), 3, 6, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0437 : BasePool := (.node gPool8p90_pool90Part0435
    gPool8p90_pool90Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0438 : BasePool := (.leaf ⟨((-2605, 8980, 3560), (620,
    3835,
    -9220), (-9640,
    -2180, -1555)), 3, 0, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0439 : BasePool := (.leaf ⟨((5947, -6460, -4796), (6860,
    955, 7220), (-4204, -7580,
    4997)), 3, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0440 : BasePool := (.node gPool8p90_pool90Part0438
    gPool8p90_pool90Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0441 : BasePool := (.node gPool8p90_pool90Part0437
    gPool8p90_pool90Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0442 : BasePool := (.node gPool8p90_pool90Part0434
    gPool8p90_pool90Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0443 : BasePool := (.node gPool8p90_pool90Part0427
    gPool8p90_pool90Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0444 : BasePool := (.node gPool8p90_pool90Part0412
    gPool8p90_pool90Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0445 : BasePool := (.leaf ⟨((-2583, 9006, 3510),
    (6090, -1305, 7830), (7506, 4158, -5145)), 0, 1, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0446 : BasePool := (.leaf ⟨((4281, -8730, 2358), (2610,
    -1305, -9570), (8658, 4710, 1719)), 0, 2, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0447 : BasePool := (.node gPool8p90_pool90Part0445
    gPool8p90_pool90Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0448 : BasePool := (.leaf ⟨((1723, -9836, -620), (-836,
    -773, 9940), (-9820, -1660, -955)), 1, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0449 : BasePool := (.leaf ⟨((8275, -1676, 5368), (5620,
    2125,
    -8000), (200, 9632, 2699)), 1, 6, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0450 : BasePool := (.node gPool8p90_pool90Part0448
    gPool8p90_pool90Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0451 : BasePool := (.node gPool8p90_pool90Part0447
    gPool8p90_pool90Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0452 : BasePool := (.leaf ⟨((6707, -4960, 5524),
    (6560, 7445, -1280), (-3476, 4480, 8243)), 2, 3, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0453 : BasePool := (.leaf ⟨((955, 7220, -6860), (-8324,
    -3205, -4532), (-5468, 6140, 5701)), 3, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0454 : BasePool := (.node gPool8p90_pool90Part0452
    gPool8p90_pool90Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0455 : BasePool := (.leaf ⟨((3445, 8480, -4040),
    (-8576, 4595, 2332), (3832, 2660, 8851)), 3, 2, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0456 : BasePool := (.leaf ⟨((-5485, 7780, 3080), (-5284,
    -365, -8488), (-6488, -6280, 4309)), 3, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0457 : BasePool := (.node gPool8p90_pool90Part0455
    gPool8p90_pool90Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0458 : BasePool := (.node gPool8p90_pool90Part0454
    gPool8p90_pool90Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0459 : BasePool := (.node gPool8p90_pool90Part0451
    gPool8p90_pool90Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0460 : BasePool := (.leaf ⟨((205,
    -9856, 1708), (-1120, 1675, 9800), (-9940, -392, -1069)), 3, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0461 : BasePool := (.leaf ⟨((5645, -80,
    -8260), (8240, 757, 5624), (580, -9976, 493)), 3, 6, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0462 : BasePool := (.node gPool8p90_pool90Part0460
    gPool8p90_pool90Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0463 : BasePool := (.leaf ⟨((-7531, 3760,
    -5408), (-592, 7795, 6244), (6560, 5020, -5645)), 4, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0464 : BasePool := (.leaf ⟨((-1555, -9848, -836),
    (-4040, -139, 9152), (-9020, 1760, -3955)), 4, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0465 : BasePool := (.node gPool8p90_pool90Part0463
    gPool8p90_pool90Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0466 : BasePool := (.node gPool8p90_pool90Part0462
    gPool8p90_pool90Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0467 : BasePool := (.leaf ⟨((235,
    -7168, -6976), (1280, -6899, 7132), (-9920, -1060, 755)), 4, 6, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0468 : BasePool := (.leaf ⟨((-3629, 7160,
    -5972), (-9272, -3445, 1504), (-980, 6080, 7885)), 3, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0469 : BasePool := (.node gPool8p90_pool90Part0467
    gPool8p90_pool90Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0470 : BasePool := (.leaf ⟨((-6149, 7540,
    2332), (-1732, 1595, -9724), (-7700, -6380, 325)), 1, 3, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0471 : BasePool := (.leaf ⟨((755, 1520, -9860),
    (-6800, -7157, -1624), (-7300, 6824, 493)), 2, 6, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0472 : BasePool := (.node gPool8p90_pool90Part0470
    gPool8p90_pool90Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0473 : BasePool := (.node gPool8p90_pool90Part0469
    gPool8p90_pool90Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0474 : BasePool := (.node gPool8p90_pool90Part0466
    gPool8p90_pool90Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0475 : BasePool := (.node gPool8p90_pool90Part0459
    gPool8p90_pool90Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0476 : BasePool := (.leaf ⟨((4235, -4480, -7880), (-5120,
    5995, -6160), (7480, 6640, 245)), 2, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0477 : BasePool := (.leaf ⟨((-9225, -3258, -2094),
    (-3870,
    7545, 5310), (-150, 5706, -8217)), 0, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0478 : BasePool := (.node gPool8p90_pool90Part0476
    gPool8p90_pool90Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0479 : BasePool := (.leaf ⟨((-6873, -2610, -6786),
    (-6714,
    -1305, 7302), (-2790, 9570, -855)), 0, 3, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0480 : BasePool := (.leaf ⟨((-903, -1530, 9846), (-9954,
    585, -822), (-450, -9870, -1575)), 0, 2, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0481 : BasePool := (.node gPool8p90_pool90Part0479
    gPool8p90_pool90Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0482 : BasePool := (.node gPool8p90_pool90Part0478
    gPool8p90_pool90Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0483 : BasePool := (.leaf ⟨((-9659, 2188, 1420), (-1660,
    -955, -9820), (-2012, -9716, 1285)), 1, 1,
    24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0484 : BasePool := (.leaf ⟨((-1043, -7880, 6076), (-9800,
    -245, -2000), (1724, -6160, -7693)), 1, 2, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0485 : BasePool := (.node gPool8p90_pool90Part0483
    gPool8p90_pool90Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0486 : BasePool := (.leaf ⟨((-3115, -5320, 7880), (1064,
    8045, 5852), (-9448, 2660, -1939)), 1, 2,
    24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0487 : BasePool := (.leaf ⟨((-6413, -4220, -6416),
    (-7300,
    755, 6800), (-2384, 9040, -3563)), 1, 3, 2,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0488 : BasePool := (.node gPool8p90_pool90Part0486
    gPool8p90_pool90Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0489 : BasePool := (.node gPool8p90_pool90Part0485
    gPool8p90_pool90Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0490 : BasePool := (.node gPool8p90_pool90Part0482
    gPool8p90_pool90Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0491 : BasePool := (.leaf ⟨((-8749, 4820, -568), (2132,
    2765, -9376), (-4360, -8320,
    -3445)), 1, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0492 : BasePool := (.leaf ⟨((7315, 6820, 280), (-4004,
    3955,
    8272), (5528, -6160, 5621)),
    1, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0493 : BasePool := (.node gPool8p90_pool90Part0491
    gPool8p90_pool90Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0494 : BasePool := (.leaf ⟨((9997, 400, 4), (-400, 9995,
    200), (4, -200, 10003)), 1, 3,
    16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0495 : BasePool := (.leaf ⟨((8339, 5348, 1400), (4060,
    -4205, -8120), (-3752, 7336, -5675)), 1, 4, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0496 : BasePool := (.node gPool8p90_pool90Part0494
    gPool8p90_pool90Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0497 : BasePool := (.node gPool8p90_pool90Part0493
    gPool8p90_pool90Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0498 : BasePool := (.leaf ⟨((8437, 784, 5320), (-784,
    -9613,
    2660), (5320, -2660, -8045)), 1,
    4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0499 : BasePool := (.leaf ⟨((1285, 9820, 1420), (4652,
    -1861, 8660), (8764, -452, -4805)), 1, 4, 23,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0500 : BasePool := (.node gPool8p90_pool90Part0498
    gPool8p90_pool90Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0501 : BasePool := (.leaf ⟨((-5125, 284, 8588), (5620,
    7675,
    3100), (-6500, 6412, -4091)), 1, 6, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0502 : BasePool := (.leaf ⟨((2675, 9104, -3172), (7120,
    -4085, -5720), (-6500, -728, -7571)), 1, 6, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0503 : BasePool := (.node gPool8p90_pool90Part0501
    gPool8p90_pool90Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0504 : BasePool := (.node gPool8p90_pool90Part0500
    gPool8p90_pool90Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0505 : BasePool := (.node gPool8p90_pool90Part0497
    gPool8p90_pool90Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0506 : BasePool := (.node gPool8p90_pool90Part0490
    gPool8p90_pool90Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0507 : BasePool := (.node gPool8p90_pool90Part0475
    gPool8p90_pool90Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0508 : BasePool := (.node gPool8p90_pool90Part0444
    gPool8p90_pool90Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0509 : BasePool := (.node gPool8p90_pool90Part0381
    gPool8p90_pool90Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p90_pool90Part0510 : BasePool := (.node gPool8p90_pool90Part0254
    gPool8p90_pool90Part0509)

/-- Generated certificate root. -/
noncomputable def pool90 : BasePool := gPool8p90_pool90Part0510

theorem pool90_ok : poolValid 23 29 dirs23 dirs29 pool90 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
