/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p67 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool67` for the quad geo pool8p67 case. -/
noncomputable abbrev gPool8p67_pool67_part_0000 : BasePool := (.leaf ⟨((8747, -2296, 4280), (4696,
    1747, -8660), (1240, 9580, 2605)), 1, 4, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0001 : BasePool := (.leaf ⟨((-2989, 3752, 8780), (-40,
    -9205,
    3920), (9548, 1136, 2765)), 1, 4, 24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0002 : BasePool := (.node gPool8p67_pool67_part_0000
    gPool8p67_pool67_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0003 : BasePool := (.leaf ⟨((2005, -9464, -2552), (5720,
    3245,
    -7540), (7960, 52, 6061)), 1, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0004 : BasePool := (.leaf ⟨((-9325, -3016, 2012), (-1880,
    -725, -9800),
    (3100, -9512, 109)), 1, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0005 : BasePool := (.node gPool8p67_pool67_part_0003
    gPool8p67_pool67_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0006 : BasePool := (.node gPool8p67_pool67_part_0002
    gPool8p67_pool67_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0007 : BasePool := (.leaf ⟨((-325, -9988, -484), (7700,
    59,
    -6388), (6380, -580, 7685)), 1, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0008 : BasePool := (.leaf ⟨((-4205, -5348, 7336), (-4060,
    8339, 3752),
    (-8120, -1400, -5675)), 1, 5, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0009 : BasePool := (.node gPool8p67_pool67_part_0007
    gPool8p67_pool67_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0010 : BasePool := (.leaf ⟨((-4165, -5596, 7172), (-8180,
    5755,
    -260), (-3980, -5972, -6971)), 1, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0011 : BasePool := (.leaf ⟨((-7435, 4304, -5128), (-2320,
    -8845,
    -4060), (-6280, -1828, 7571)), 1, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0012 : BasePool := (.node gPool8p67_pool67_part_0010
    gPool8p67_pool67_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0013 : BasePool := (.node gPool8p67_pool67_part_0009
    gPool8p67_pool67_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0014 : BasePool := (.node gPool8p67_pool67_part_0006
    gPool8p67_pool67_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0015 : BasePool := (.leaf ⟨((8725, 2608,
    4144), (400, -8819, 4708), (4880, -3940, -7795)), 1, 5, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0016 : BasePool := (.leaf ⟨((1805, -640, -9820),
    (-9440, -2933, -1544), (-2780, 9544, -1133)), 1, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0017 : BasePool := (.node gPool8p67_pool67_part_0015
    gPool8p67_pool67_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0018 : BasePool := (.leaf ⟨((8525, -1408,
    -5044), (4000, -4469, 8008), (-3380, -8840, -3245)), 1, 5, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0019 : BasePool := (.leaf ⟨((-8525, -2624,
    -4532), (5120, -5995, -6160), (-1100, -7568, 6451)), 1, 5, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0020 : BasePool := (.node gPool8p67_pool67_part_0018
    gPool8p67_pool67_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0021 : BasePool := (.node gPool8p67_pool67_part_0017
    gPool8p67_pool67_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0022 : BasePool := (.leaf ⟨((-7405, 2372, 6296), (-1660,
    8429, -5128), (-6520, -4840, -5845)), 1, 5, 24, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0023 : BasePool := (.leaf ⟨((1805, -9820, -640), (-2780,
    -1133, 9544), (-9440, -1544, -2933)), 1, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0024 : BasePool := (.node gPool8p67_pool67_part_0022
    gPool8p67_pool67_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0025 : BasePool := (.leaf ⟨((8525, -5044, -1408), (-3380,
    -3245, -8840), (4000, 8008, -4469)), 1, 6, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0026 : BasePool := (.leaf ⟨((8725, 4144, 2608), (4880,
    -7795, -3940), (400, 4708, -8819)), 1, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0027 : BasePool := (.node gPool8p67_pool67_part_0025
    gPool8p67_pool67_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0028 : BasePool := (.node gPool8p67_pool67_part_0024
    gPool8p67_pool67_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0029 : BasePool := (.node gPool8p67_pool67_part_0021
    gPool8p67_pool67_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0030 : BasePool := (.node gPool8p67_pool67_part_0014
    gPool8p67_pool67_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0031 : BasePool := (.leaf ⟨((5995, 400, -8000), (6160,
    6157,
    4924), (5120, -7876,
    3443)), 1, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0032 : BasePool := (.leaf ⟨((-9325, 2012, -3016), (3100,
    109, -9512), (-1880, -9800,
    -725)), 1, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0033 : BasePool := (.node gPool8p67_pool67_part_0031
    gPool8p67_pool67_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0034 : BasePool := (.leaf ⟨((9965, 872, -196), (-680,
    8821,
    4672), (580, -4640,
    8845)), 1, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0035 : BasePool := (.leaf ⟨((2005, -2552, -9464), (7960,
    6061, 52), (5720, -7540, 3245)),
    1, 6, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0036 : BasePool := (.node gPool8p67_pool67_part_0034
    gPool8p67_pool67_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0037 : BasePool := (.node gPool8p67_pool67_part_0033
    gPool8p67_pool67_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0038 : BasePool := (.leaf ⟨((-7795, -1180, -6160), (5020,
    4717, -7256), (3760,
    -8744, -3083)), 1, 6, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0039 : BasePool := (.leaf ⟨((9275, 2900, 2380), (-2588,
    9541, -1540), (-2716, 812,
    9595)), 2, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0040 : BasePool := (.node gPool8p67_pool67_part_0038
    gPool8p67_pool67_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0041 : BasePool := (.leaf ⟨((8939, 4352, 1120), (-4480,
    8435, 2980), (352, -3164,
    9485)), 2, 1, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0042 : BasePool := (.leaf ⟨((-6773, -7064, -2080),
    (-7336,
    6227, 2740), (-640, 3380,
    -9395)), 2, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0043 : BasePool := (.node gPool8p67_pool67_part_0041
    gPool8p67_pool67_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0044 : BasePool := (.node gPool8p67_pool67_part_0040
    gPool8p67_pool67_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0045 : BasePool := (.node gPool8p67_pool67_part_0037
    gPool8p67_pool67_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0046 : BasePool := (.leaf ⟨((-9797, -596, 1940), (-196,
    9797,
    2020), (-2020, 1940, -9605)), 2, 1, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0047 : BasePool := (.leaf ⟨((8389, -5348, -1060), (-20,
    1915, -9820),
    (5452, 8236, 1595)), 2, 1, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0048 : BasePool := (.node gPool8p67_pool67_part_0046
    gPool8p67_pool67_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0049 : BasePool := (.leaf ⟨((-4421, 8572, 2660), (-6700,
    -5125, 5380),
    (5972, 596, 8005)), 2, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0050 : BasePool := (.leaf ⟨((-7867, 1844, -5900), (3044,
    9467, -1100), (5380,
    -2660, -8005)), 2, 1, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0051 : BasePool := (.node gPool8p67_pool67_part_0049
    gPool8p67_pool67_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0052 : BasePool := (.node gPool8p67_pool67_part_0048
    gPool8p67_pool67_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0053 : BasePool := (.leaf ⟨((-8635, -580, 5020), (-1708,
    -9019,
    -3980), (4756, -4292, 7685)), 2, 1, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0054 : BasePool := (.leaf ⟨((3091, -9512, 260), (-1400,
    -725, -9880),
    (9412, 3016, -1555)), 2, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0055 : BasePool := (.node gPool8p67_pool67_part_0053
    gPool8p67_pool67_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0056 : BasePool := (.leaf ⟨((-59, 9988, -580), (7700,
    -325,
    -6380),
    (-6388, -484, -7685)), 2, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0057 : BasePool := (.leaf ⟨((-6133, 5456, -5720), (-5456,
    2317, 8060),
    (5720, 8060, 1555)), 2, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0058 : BasePool := (.node gPool8p67_pool67_part_0056
    gPool8p67_pool67_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0059 : BasePool := (.node gPool8p67_pool67_part_0055
    gPool8p67_pool67_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0060 : BasePool := (.node gPool8p67_pool67_part_0052
    gPool8p67_pool67_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0061 : BasePool := (.node gPool8p67_pool67_part_0045
    gPool8p67_pool67_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0062 : BasePool := (.node gPool8p67_pool67_part_0030
    gPool8p67_pool67_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0063 : BasePool := (.leaf ⟨((4147,
    -9104, 140), (-5104, -2197, 8320), (-7540, -3520, -5555)), 2, 1, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0064 : BasePool := (.leaf ⟨((8261,
    4220, 3748), (-5452, 7685, 3364), (-1460, -4820, 8645)), 2, 2, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0065 : BasePool := (.node gPool8p67_pool67_part_0063
    gPool8p67_pool67_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0066 : BasePool := (.leaf ⟨((7531,
    -6560, -592), (5408, 5645, 6244), (-3760, -5020, 7795)), 2, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0067 : BasePool := (.leaf ⟨((6227, -2740,
    7336), (-3380, -9395, -640), (7064, -2080, -6773)), 2, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0068 : BasePool := (.node gPool8p67_pool67_part_0066
    gPool8p67_pool67_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0069 : BasePool := (.node gPool8p67_pool67_part_0065
    gPool8p67_pool67_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0070 : BasePool := (.leaf ⟨((-3083, 6160, 7256), (-3760,
    -7795, 5020), (8744, -1180, 4717)), 2, 2, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0071 : BasePool := (.leaf ⟨((-7675, -5620, 3100), (-284,
    5125, 8588), (-6412, 6500, -4091)), 2, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0072 : BasePool := (.node gPool8p67_pool67_part_0070
    gPool8p67_pool67_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0073 : BasePool := (.leaf ⟨((-5933, -3500, 7256), (20,
    9005,
    4360), (-8056, 2600, -5333)), 2, 2, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0074 : BasePool := (.leaf ⟨((7163, 6860, -1316), (-4060,
    2555, -8780), (-5684, 6820, 4613)), 2, 2, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0075 : BasePool := (.node gPool8p67_pool67_part_0073
    gPool8p67_pool67_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0076 : BasePool := (.node gPool8p67_pool67_part_0072
    gPool8p67_pool67_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0077 : BasePool := (.node gPool8p67_pool67_part_0069
    gPool8p67_pool67_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0078 : BasePool := (.leaf ⟨((571, -6740, -7372), (9628,
    -1595, 2204), (-2660, -7220, 6395)), 2, 2,
    20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0079 : BasePool := (.leaf ⟨((-8435, 4480, -2980), (-4256,
    -2165, 8792), (3292, 8680, 3731)), 2, 2, 24,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0080 : BasePool := (.node gPool8p67_pool67_part_0078
    gPool8p67_pool67_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0081 : BasePool := (.leaf ⟨((-8173, -1240, -5636), (280,
    -9845, 1760), (-5764, 1280, 8077)), 2, 3,
    3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0082 : BasePool := (.leaf ⟨((1747, -9800, 1004), (7960,
    2005, 5720), (-5804, -200, 8147)), 2, 3, 5,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0083 : BasePool := (.node gPool8p67_pool67_part_0081
    gPool8p67_pool67_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0084 : BasePool := (.node gPool8p67_pool67_part_0080
    gPool8p67_pool67_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0085 : BasePool := (.leaf ⟨((3661, -2900, -8848), (7252,
    -5075, 4664), (-5840, -8120, 245)),
    2, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0086 : BasePool := (.leaf ⟨((-7469, -1400, -6508),
    (-5992,
    5675, 5656), (2900, 8120, -5075)), 2, 3,
    12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0087 : BasePool := (.node gPool8p67_pool67_part_0085
    gPool8p67_pool67_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0088 : BasePool := (.leaf ⟨((1669, -9860, 308), (-8492,
    -1595, -5044), (5020, 580, -8635)), 2, 3,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0089 : BasePool := (.leaf ⟨((2923, -8240, -4864), (-9040,
    -4045, 1420), (-3136, 3980, -8627)), 2, 3, 17,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0090 : BasePool := (.node gPool8p67_pool67_part_0088
    gPool8p67_pool67_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0091 : BasePool := (.node gPool8p67_pool67_part_0087
    gPool8p67_pool67_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0092 : BasePool := (.node gPool8p67_pool67_part_0084
    gPool8p67_pool67_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0093 : BasePool := (.node gPool8p67_pool67_part_0077
    gPool8p67_pool67_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0094 : BasePool := (.leaf ⟨((-9355, 3080, -1760), (3256,
    5485, -7708),
    (-1408, -7780, -6131)), 2, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0095 : BasePool := (.leaf ⟨((4757, -8800, -176), (-1760,
    -755, -9820),
    (8624, 4700, -1907)), 2, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0096 : BasePool := (.node gPool8p67_pool67_part_0094
    gPool8p67_pool67_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0097 : BasePool := (.leaf ⟨((955, -620, -9940), (1156,
    9925,
    -508),
    (9892, -1100, 1019)), 2, 3, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0098 : BasePool := (.leaf ⟨((-4019, 7792, 4820), (3440,
    -3595, 8680), (8492,
    5144, -1235)), 2, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0099 : BasePool := (.node gPool8p67_pool67_part_0097
    gPool8p67_pool67_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0100 : BasePool := (.node gPool8p67_pool67_part_0096
    gPool8p67_pool67_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0101 : BasePool := (.leaf ⟨((5075, 2900, -8120), (6508,
    -7469,
    1400), (-5656, -5992, -5675)), 2, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0102 : BasePool := (.leaf ⟨((6149, -7132, -3380), (620,
    -3835,
    9220), (-7868, -5876, -1915)), 2, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0103 : BasePool := (.node gPool8p67_pool67_part_0101
    gPool8p67_pool67_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0104 : BasePool := (.leaf ⟨((-3541, 5288, 7720), (6520,
    7315, -2020), (-6712, 4316, -6035)), 2, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0105 : BasePool := (.leaf ⟨((-8149, -4168, -4040),
    (-5800,
    6125, 5380), (232, 6724, -7405)), 2, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0106 : BasePool := (.node gPool8p67_pool67_part_0104
    gPool8p67_pool67_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0107 : BasePool := (.node gPool8p67_pool67_part_0103
    gPool8p67_pool67_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0108 : BasePool := (.node gPool8p67_pool67_part_0100
    gPool8p67_pool67_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0109 : BasePool := (.leaf ⟨((403, -4004,
    -9160), (-8996, 3853, -2080), (4360, 8320, -3445)), 2, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0110 : BasePool := (.leaf ⟨((3451, -8468,
    -4060), (8260, 4795, -2980), (4468, -2324, 8645)), 2, 4, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0111 : BasePool := (.node gPool8p67_pool67_part_0109
    gPool8p67_pool67_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0112 : BasePool := (.leaf ⟨((-5491,
    7388, -3920), (2780, 6035, 7480), (7888, 3016, -5365)), 2, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0113 : BasePool := (.leaf ⟨((9467, 3044,
    -1100), (1844, -7867, -5900), (-2660, 5380, -8005)), 2, 4, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0114 : BasePool := (.node gPool8p67_pool67_part_0112
    gPool8p67_pool67_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0115 : BasePool := (.node gPool8p67_pool67_part_0111
    gPool8p67_pool67_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0116 : BasePool := (.leaf ⟨((-4165, 9020, 1180), (-8908,
    -3781, -2540), (-1844, -2108, 9605)), 2, 4, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0117 : BasePool := (.leaf ⟨((-2773, 7064, 6520), (-6136,
    3923, -6860), (-7400, -5900, 3245)), 2, 4, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0118 : BasePool := (.node gPool8p67_pool67_part_0116
    gPool8p67_pool67_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0119 : BasePool := (.leaf ⟨((8555, -5104, 928), (1520,
    755,
    -9860), (4960, 8572, 1421)), 2, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0120 : BasePool := (.leaf ⟨((-8845, 1856, -4292), (-4480,
    -5995, 6640), (-1340, 7792, 6131)), 2, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0121 : BasePool := (.node gPool8p67_pool67_part_0119
    gPool8p67_pool67_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0122 : BasePool := (.node gPool8p67_pool67_part_0118
    gPool8p67_pool67_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0123 : BasePool := (.node gPool8p67_pool67_part_0115
    gPool8p67_pool67_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0124 : BasePool := (.node gPool8p67_pool67_part_0108
    gPool8p67_pool67_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0125 : BasePool := (.node gPool8p67_pool67_part_0093
    gPool8p67_pool67_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0126 : BasePool := (.node gPool8p67_pool67_part_0062
    gPool8p67_pool67_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0127 : BasePool := (.leaf ⟨((-9605, -1844, 2108), (1180,
    4165, 9020), (-2540,
    8908, -3781)), 2, 5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0128 : BasePool := (.leaf ⟨((9995, -304, 328), (-80,
    -8435,
    -5380), (440, 5372,
    -8429)), 2, 5, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0129 : BasePool := (.node gPool8p67_pool67_part_0127
    gPool8p67_pool67_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0130 : BasePool := (.leaf ⟨((-3205, 7172, 6196), (9460,
    2821, 1628), (-580, 6380,
    -7685)), 2, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0131 : BasePool := (.leaf ⟨((7315, 2296, 6428), (280,
    -9515,
    3080), (6820, -2072,
    -7021)), 2, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0132 : BasePool := (.node gPool8p67_pool67_part_0130
    gPool8p67_pool67_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0133 : BasePool := (.node gPool8p67_pool67_part_0129
    gPool8p67_pool67_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0134 : BasePool := (.leaf ⟨((8525, 4448, 2764), (4000,
    -8939, 2048),
    (3380, -640, -9395)), 2, 5, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0135 : BasePool := (.leaf ⟨((-7315, 5288, -4316), (6520,
    3541, -6712),
    (-2020, -7720, -6035)), 2, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0136 : BasePool := (.node gPool8p67_pool67_part_0134
    gPool8p67_pool67_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0137 : BasePool := (.leaf ⟨((7795, 3760, -5020), (-6160,
    3083,
    -7256), (-1180, 8744, 4717)), 2, 5, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0138 : BasePool := (.leaf ⟨((3595, -9296, 872), (-7120,
    -2125,
    6700), (-6040, -3028, -7379)), 2, 5, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0139 : BasePool := (.node gPool8p67_pool67_part_0137
    gPool8p67_pool67_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0140 : BasePool := (.node gPool8p67_pool67_part_0136
    gPool8p67_pool67_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0141 : BasePool := (.node gPool8p67_pool67_part_0133
    gPool8p67_pool67_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0142 : BasePool := (.leaf ⟨((9715, -2384,
    188), (-2320, -9205, 3160), (-580, -3112, -9491)), 2, 5, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0143 : BasePool := (.leaf ⟨((3445, -1856,
    -9208), (2080, 9715, -1180), (9160, -1508, 3731)), 2, 5, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0144 : BasePool := (.node gPool8p67_pool67_part_0142
    gPool8p67_pool67_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0145 : BasePool := (.leaf ⟨((-4045,
    -1168, 9076), (-8240, -3851, -4168), (3980, -9160, 595)), 2, 5, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0146 : BasePool := (.leaf ⟨((-7955,
    3160, 5180), (4360, 8917, 1256), (-4220, 3256, -8467)), 2, 5, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0147 : BasePool := (.node gPool8p67_pool67_part_0145
    gPool8p67_pool67_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0148 : BasePool := (.node gPool8p67_pool67_part_0144
    gPool8p67_pool67_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0149 : BasePool := (.leaf ⟨((8845, 1120, -4540), (-4640,
    3307, -8224), (580, 9376, 3443)), 2, 5, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0150 : BasePool := (.leaf ⟨((-725, 7048, 7064), (5800,
    6061,
    -5452), (-8120, 3700, -4525)), 2, 5, 24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0151 : BasePool := (.node gPool8p67_pool67_part_0149
    gPool8p67_pool67_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0152 : BasePool := (.leaf ⟨((4205, -8680, -2660), (-8120,
    -4907, 3176), (-4060, 824, -9107)), 2, 6, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0153 : BasePool := (.leaf ⟨((8275, -3212, 4616), (5300,
    1709, -8312), (1880, 9320, 3115)), 2, 6, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0154 : BasePool := (.node gPool8p67_pool67_part_0152
    gPool8p67_pool67_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0155 : BasePool := (.node gPool8p67_pool67_part_0151
    gPool8p67_pool67_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0156 : BasePool := (.node gPool8p67_pool67_part_0148
    gPool8p67_pool67_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0157 : BasePool := (.node gPool8p67_pool67_part_0141
    gPool8p67_pool67_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0158 : BasePool := (.leaf ⟨((8045, 2660, 5320), (2660,
    -9613, 784), (5320, 784,
    -8437)), 2, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0159 : BasePool := (.leaf ⟨((-2995, 9260, 2320), (6700,
    307,
    7424), (6800, 3776, -6293)),
    2, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0160 : BasePool := (.node gPool8p67_pool67_part_0158
    gPool8p67_pool67_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0161 : BasePool := (.leaf ⟨((4795, -8780, 140), (2980,
    1477,
    -9436), (8260, 4564, 3323)), 2,
    6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0162 : BasePool := (.leaf ⟨((5845, -7784, 2312), (-7880,
    -6125, -700), (1960, -1412, -9709)), 2, 6,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0163 : BasePool := (.node gPool8p67_pool67_part_0161
    gPool8p67_pool67_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0164 : BasePool := (.node gPool8p67_pool67_part_0160
    gPool8p67_pool67_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0165 : BasePool := (.leaf ⟨((3605, -9040, 2320), (2320,
    3277, 9164), (-9040, -2764,
    3277)), 2, 6, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0166 : BasePool := (.leaf ⟨((-3445, 8576, 3832), (-8480,
    -4595, 2660), (4040, -2332,
    8851)), 2, 6, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0167 : BasePool := (.node gPool8p67_pool67_part_0165
    gPool8p67_pool67_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0168 : BasePool := (.leaf ⟨((-7685, 172, 6404), (580,
    9979,
    428), (-6380, 700,
    -7675)), 2, 6, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0169 : BasePool := (.leaf ⟨((6355, -1940, -7480), (-6380,
    4147, -6496), (4360, 8896,
    1397)), 2, 6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0170 : BasePool := (.node gPool8p67_pool67_part_0168
    gPool8p67_pool67_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0171 : BasePool := (.node gPool8p67_pool67_part_0167
    gPool8p67_pool67_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0172 : BasePool := (.node gPool8p67_pool67_part_0164
    gPool8p67_pool67_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0173 : BasePool := (.leaf ⟨((-8645, 3748, -3364), (-1460,
    -8261,
    -5452), (-4820, -4220, 7685)), 2, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0174 : BasePool := (.leaf ⟨((-4795, 8396, 2572), (5380,
    5125,
    -6700), (-6940, -1828, -6971)), 2, 6, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0175 : BasePool := (.node gPool8p67_pool67_part_0173
    gPool8p67_pool67_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0176 : BasePool := (.leaf ⟨((-2605, 8408, 4756), (-4360,
    -5419, 7192), (8620, -200, 5075)), 2, 6, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0177 : BasePool := (.leaf ⟨((9355, 3256, -1408), (-3080,
    5485,
    -7780), (-1760, 7708, 6131)), 2, 6, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0178 : BasePool := (.node gPool8p67_pool67_part_0176
    gPool8p67_pool67_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0179 : BasePool := (.node gPool8p67_pool67_part_0175
    gPool8p67_pool67_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0180 : BasePool := (.leaf ⟨((-5933, 7256, -3500),
    (-8056, -5333, 2600), (20, 4360, 9005)), 3, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0181 : BasePool := (.leaf ⟨((6131, 1408, -7780), (-1760,
    -9355, -3080), (-7708, 3256, -5485)), 3, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0182 : BasePool := (.node gPool8p67_pool67_part_0180
    gPool8p67_pool67_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0183 : BasePool := (.leaf ⟨((7163, -1316, 6860),
    (-5684, 4613, 6820), (-4060, -8780, 2555)), 3, 1, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0184 : BasePool := (.leaf ⟨((-7675, 3100, -5620),
    (-6412, -4091, 6500), (-284, 8588, 5125)), 3, 1, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0185 : BasePool := (.node gPool8p67_pool67_part_0183
    gPool8p67_pool67_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0186 : BasePool := (.node gPool8p67_pool67_part_0182
    gPool8p67_pool67_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0187 : BasePool := (.node gPool8p67_pool67_part_0179
    gPool8p67_pool67_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0188 : BasePool := (.node gPool8p67_pool67_part_0172
    gPool8p67_pool67_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0189 : BasePool := (.node gPool8p67_pool67_part_0157
    gPool8p67_pool67_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0190 : BasePool := (.leaf ⟨((-3083, 7256, 6160), (8744,
    4717, -1180), (-3760, 5020, -7795)), 3, 1, 12,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0191 : BasePool := (.leaf ⟨((-7483, 6556, -1060), (-1844,
    -517, 9820), (6380, 7540, 1595)), 3, 1, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0192 : BasePool := (.node gPool8p67_pool67_part_0190
    gPool8p67_pool67_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0193 : BasePool := (.leaf ⟨((8261, 3748, 4220), (-1460,
    8645, -4820), (-5452, 3364, 7685)), 3, 1, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0194 : BasePool := (.leaf ⟨((-3835, 9220, 620), (5876,
    1915,
    7868), (7132, 3380, -6149)), 3, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0195 : BasePool := (.node gPool8p67_pool67_part_0193
    gPool8p67_pool67_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0196 : BasePool := (.node gPool8p67_pool67_part_0192
    gPool8p67_pool67_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0197 : BasePool := (.leaf ⟨((-8635, 5020, -580), (-4756,
    -7685, 4292), (1708, 3980, 9019)), 3, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0198 : BasePool := (.leaf ⟨((773, 9460, 3164), (-3940,
    3205,
    -8620), (-9164, -580, 3973)), 3, 2, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0199 : BasePool := (.node gPool8p67_pool67_part_0197
    gPool8p67_pool67_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0200 : BasePool := (.leaf ⟨((-4421, 2660, 8572), (-5972,
    -8005, -596), (6700, -5380, 5125)), 3, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0201 : BasePool := (.leaf ⟨((8341, 1520, -5312), (5488,
    -1165, 8284), (640, -9820, -1805)), 3, 2, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0202 : BasePool := (.node gPool8p67_pool67_part_0200
    gPool8p67_pool67_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0203 : BasePool := (.node gPool8p67_pool67_part_0199
    gPool8p67_pool67_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0204 : BasePool := (.node gPool8p67_pool67_part_0196
    gPool8p67_pool67_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0205 : BasePool := (.leaf ⟨((8939, 1120, 4352), (-352,
    -9485, 3164), (4480, -2980, -8435)),
    3, 2, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0206 : BasePool := (.leaf ⟨((-6773, -2080, -7064), (640,
    9395, -3380), (7336, -2740, -6227)), 3, 2,
    24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0207 : BasePool := (.node gPool8p67_pool67_part_0205
    gPool8p67_pool67_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0208 : BasePool := (.leaf ⟨((-4165, 1180, 9020), (-1844,
    9605, -2108), (-8908, -2540, -3781)),
    3, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0209 : BasePool := (.leaf ⟨((5755, -7780, -2540), (8044,
    4805, 3508), (-1508, -4060, 9019)), 3, 3,
    1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0210 : BasePool := (.node gPool8p67_pool67_part_0208
    gPool8p67_pool67_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0211 : BasePool := (.node gPool8p67_pool67_part_0207
    gPool8p67_pool67_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0212 : BasePool := (.leaf ⟨((-2773, 6520, 7064), (-7400,
    3245, -5900), (-6136, -6860,
    3923)), 3, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0213 : BasePool := (.leaf ⟨((9467, -1100, 3044), (-2660,
    -8005, 5380), (1844, -5900,
    -7867)), 3, 3, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0214 : BasePool := (.node gPool8p67_pool67_part_0212
    gPool8p67_pool67_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0215 : BasePool := (.leaf ⟨((6989, 400, 7148), (-3248,
    -8725, 3664), (6380, -4880,
    -5965)), 3, 3, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0216 : BasePool := (.leaf ⟨((3451, -4060, -8468), (-4468,
    -8645, 2324), (-8260, 2980,
    -4795)), 3, 3, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0217 : BasePool := (.node gPool8p67_pool67_part_0215
    gPool8p67_pool67_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0218 : BasePool := (.node gPool8p67_pool67_part_0214
    gPool8p67_pool67_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0219 : BasePool := (.node gPool8p67_pool67_part_0211
    gPool8p67_pool67_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0220 : BasePool := (.node gPool8p67_pool67_part_0204
    gPool8p67_pool67_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0221 : BasePool := (.leaf ⟨((1669, -5020, -8492), (-308,
    -8635, 5044), (-9860, -580, -1595)), 3, 3, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0222 : BasePool := (.leaf ⟨((-3541, 7720, 5288), (-6712,
    -6035, 4316), (6520, -2020, 7315)), 3, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0223 : BasePool := (.node gPool8p67_pool67_part_0221
    gPool8p67_pool67_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0224 : BasePool := (.leaf ⟨((-4019, 4820, 7792),
    (8492, -1235, 5144), (3440, 8680, -3595)), 3, 3, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0225 : BasePool := (.leaf ⟨((6149, -3380, -7132),
    (-7868, -1915, -5876), (620, 9220, -3835)), 3, 3, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0226 : BasePool := (.node gPool8p67_pool67_part_0224
    gPool8p67_pool67_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0227 : BasePool := (.node gPool8p67_pool67_part_0223
    gPool8p67_pool67_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0228 : BasePool := (.leaf ⟨((-5933,
    440, 8044), (-3080, -9355, -1760), (7444, -3520, 5683)), 3, 3, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0229 : BasePool := (.leaf ⟨((-8309,
    -4288, -3560), (-1760, -4045, 8980), (-5288, 8084, 2605)), 3, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0230 : BasePool := (.node gPool8p67_pool67_part_0228
    gPool8p67_pool67_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0231 : BasePool := (.leaf ⟨((-9355, -1760, 3080), (1408,
    6131, 7780), (-3256, 7708, -5485)), 3, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0232 : BasePool := (.leaf ⟨((4757, -176, -8800), (-8624,
    1907, -4700), (1760, 9820, 755)), 3, 4, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0233 : BasePool := (.node gPool8p67_pool67_part_0231
    gPool8p67_pool67_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0234 : BasePool := (.node gPool8p67_pool67_part_0230
    gPool8p67_pool67_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0235 : BasePool := (.node gPool8p67_pool67_part_0227
    gPool8p67_pool67_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0236 : BasePool := (.leaf ⟨((1669, 308, -9860), (-5020,
    8635, -580), (8492, 5044, 1595)), 3, 4, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0237 : BasePool := (.leaf ⟨((6637, 7484, -200), (-316,
    13,
    -10000), (-7480, 6640, 245)), 3, 4, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0238 : BasePool := (.node gPool8p67_pool67_part_0236
    gPool8p67_pool67_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0239 : BasePool := (.leaf ⟨((-9019, 3892, -1900), (580,
    5435, 8380), (4292, 7444, -5125)), 3, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0240 : BasePool := (.leaf ⟨((955, -9940, -620), (-9892,
    -1019, 1100), (-1156, 508, -9925)), 3, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0241 : BasePool := (.node gPool8p67_pool67_part_0239
    gPool8p67_pool67_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0242 : BasePool := (.node gPool8p67_pool67_part_0238
    gPool8p67_pool67_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0243 : BasePool := (.leaf ⟨((-7469, -6508, -1400),
    (-2900,
    5075, -8120), (5992, -5656, -5675)), 3,
    4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0244 : BasePool := (.leaf ⟨((3661, -8848, -2900), (5840,
    -245, 8120), (-7252, -4664, 5075)), 3, 4, 16,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0245 : BasePool := (.node gPool8p67_pool67_part_0243
    gPool8p67_pool67_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0246 : BasePool := (.leaf ⟨((-7181, 2108, 6640), (-6460,
    1555, -7480), (-2608, -9656, 245)), 3, 4,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0247 : BasePool := (.leaf ⟨((3571, -9328, 580), (-9040,
    -3605, -2320), (2372, 304, -9715)), 3, 4, 21,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0248 : BasePool := (.node gPool8p67_pool67_part_0246
    gPool8p67_pool67_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0249 : BasePool := (.node gPool8p67_pool67_part_0245
    gPool8p67_pool67_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0250 : BasePool := (.node gPool8p67_pool67_part_0242
    gPool8p67_pool67_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0251 : BasePool := (.node gPool8p67_pool67_part_0235
    gPool8p67_pool67_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0252 : BasePool := (.node gPool8p67_pool67_part_0220
    gPool8p67_pool67_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0253 : BasePool := (.node gPool8p67_pool67_part_0189
    gPool8p67_pool67_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0254 : BasePool := (.node gPool8p67_pool67_part_0126
    gPool8p67_pool67_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0255 : BasePool := (.leaf ⟨((-8173, -5636, -1240),
    (5764, -8077, -1280), (-280, -1760, 9845)), 3, 4, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0256 : BasePool := (.leaf ⟨((6061, -7048, 3700),
    (5800, 725, -8120), (5452, 7064, 4525)), 3, 4, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0257 : BasePool := (.node gPool8p67_pool67_part_0255
    gPool8p67_pool67_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0258 : BasePool := (.leaf ⟨((-6955, 6712, -2584),
    (-4840, -1709, 8588), (5320, 7220, 4435)), 3, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0259 : BasePool := (.leaf ⟨((5075, -7016, 5012), (8120,
    5845, -40), (-2900, 4088, 8659)), 3, 5, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0260 : BasePool := (.node gPool8p67_pool67_part_0258
    gPool8p67_pool67_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0261 : BasePool := (.node gPool8p67_pool67_part_0257
    gPool8p67_pool67_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0262 : BasePool := (.leaf ⟨((9005, -3500, 2600),
    (4180, 8627, -2864), (-1240, 3664, 9227)), 3, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0263 : BasePool := (.leaf ⟨((-4795, 2572, 8396), (-6940,
    -6971, -1828), (5380, -6700, 5125)), 3, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0264 : BasePool := (.node gPool8p67_pool67_part_0262
    gPool8p67_pool67_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0265 : BasePool := (.leaf ⟨((-5075, 7724, 3832),
    (6380, 6355, -4360), (-5800, 232, -8149)), 3, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0266 : BasePool := (.leaf ⟨((8275, 1676, 5368), (-5620,
    2125, 8000), (200, -9632, 2699)), 3, 5, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0267 : BasePool := (.node gPool8p67_pool67_part_0265
    gPool8p67_pool67_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0268 : BasePool := (.node gPool8p67_pool67_part_0264
    gPool8p67_pool67_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0269 : BasePool := (.node gPool8p67_pool67_part_0261
    gPool8p67_pool67_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0270 : BasePool := (.leaf ⟨((5845, 2312,
    -7784), (1960, -9709, -1412), (-7880, -700, -6125)), 3, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0271 : BasePool := (.leaf ⟨((-2995, 2320,
    9260), (6800, -6293, 3776), (6700, 7424, 307)), 3, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0272 : BasePool := (.node gPool8p67_pool67_part_0270
    gPool8p67_pool67_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0273 : BasePool := (.leaf ⟨((-5075, 2552,
    8236), (-200, -9589, 2848), (8620, 1280, 4915)), 3, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0274 : BasePool := (.leaf ⟨((7795, -5020, 3760),
    (-1180, 4717, 8744), (-6160, -7256, 3083)), 3, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0275 : BasePool := (.node gPool8p67_pool67_part_0273
    gPool8p67_pool67_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0276 : BasePool := (.node gPool8p67_pool67_part_0272
    gPool8p67_pool67_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0277 : BasePool := (.leaf ⟨((9715, 188,
    -2384), (-580, -9491, -3112), (-2320, 3160, -9205)), 3, 6, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0278 : BasePool := (.leaf ⟨((8845, -4540,
    1120), (580, 3443, 9376), (-4640, -8224, 3307)), 3, 6, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0279 : BasePool := (.node gPool8p67_pool67_part_0277
    gPool8p67_pool67_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0280 : BasePool := (.leaf ⟨((3445, -9208,
    -1856), (9160, 3731, -1508), (2080, -1180, 9715)), 3, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0281 : BasePool := (.leaf ⟨((-4045, 9076, -1168),
    (3980, 595, -9160), (-8240, -4168, -3851)), 3, 6, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0282 : BasePool := (.node gPool8p67_pool67_part_0280
    gPool8p67_pool67_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0283 : BasePool := (.node gPool8p67_pool67_part_0279
    gPool8p67_pool67_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0284 : BasePool := (.node gPool8p67_pool67_part_0276
    gPool8p67_pool67_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0285 : BasePool := (.node gPool8p67_pool67_part_0269
    gPool8p67_pool67_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0286 : BasePool := (.leaf ⟨((7315, 6428, 2296), (6820,
    -7021, -2072), (280, 3080, -9515)), 3, 6, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0287 : BasePool := (.leaf ⟨((-8555, -4336, 2848), (-2320,
    -1715, -9580), (4640, -8852, 461)), 3, 6, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0288 : BasePool := (.node gPool8p67_pool67_part_0286
    gPool8p67_pool67_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0289 : BasePool := (.leaf ⟨((8315, -4364, 3452), (2780,
    8635, 4220), (-4820, -2548, 8389)), 3, 6, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0290 : BasePool := (.leaf ⟨((-365, 6728, 7396), (6520,
    5771,
    -4928), (-7580, 4640, -4595)), 3, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0291 : BasePool := (.node gPool8p67_pool67_part_0289
    gPool8p67_pool67_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0292 : BasePool := (.node gPool8p67_pool67_part_0288
    gPool8p67_pool67_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0293 : BasePool := (.leaf ⟨((9995, 328, -304), (440,
    -8429,
    5372), (-80, -5380, -8435)), 3, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0294 : BasePool := (.leaf ⟨((9355, -3256, 1408), (3080,
    5485, -7780), (1760, 7708, 6131)), 3, 6, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0295 : BasePool := (.node gPool8p67_pool67_part_0293
    gPool8p67_pool67_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0296 : BasePool := (.leaf ⟨((-8845, -4292, 1856), (1340,
    -6131, -7792), (4480, -6640, 5995)), 3, 6, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0297 : BasePool := (.leaf ⟨((-4045, 9040, 1420), (-6128,
    -3829, 6920), (6796, 1928, 7085)), 4, 1, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0298 : BasePool := (.node gPool8p67_pool67_part_0296
    gPool8p67_pool67_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0299 : BasePool := (.node gPool8p67_pool67_part_0295
    gPool8p67_pool67_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0300 : BasePool := (.node gPool8p67_pool67_part_0292
    gPool8p67_pool67_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0301 : BasePool := (.leaf ⟨((-5491, 1312, 8260), (6560,
    6805, 3280), (-5188, 7216, -4595)),
    4, 1, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0302 : BasePool := (.leaf ⟨((2509, -7888, -5620), (-7280,
    -5365, 4280), (-6388, 3016, -7085)), 4,
    1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0303 : BasePool := (.node gPool8p67_pool67_part_0301
    gPool8p67_pool67_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0304 : BasePool := (.leaf ⟨((-3541, 6712, 6520), (-7720,
    -6035, 2020), (5288, -4316, 7315)),
    4, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0305 : BasePool := (.leaf ⟨((-5125, 6700, 5380), (-8572,
    -4421, -2660), (596, -5972, 8005)), 4, 1,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0306 : BasePool := (.node gPool8p67_pool67_part_0304
    gPool8p67_pool67_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0307 : BasePool := (.node gPool8p67_pool67_part_0303
    gPool8p67_pool67_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0308 : BasePool := (.leaf ⟨((-1595, 6740, 7220), (9628,
    -571, 2660), (2204, 7372,
    -6395)), 4, 1, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0309 : BasePool := (.leaf ⟨((-2765, 8780, 3920), (9548,
    2989, 40), (-1136, 3752, -9205)),
    4, 1, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0310 : BasePool := (.node gPool8p67_pool67_part_0308
    gPool8p67_pool67_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0311 : BasePool := (.leaf ⟨((-109, 7588, 6520), (9820,
    -1165, 1520), (1912, 6416, -7435)),
    4, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0312 : BasePool := (.leaf ⟨((9365, 3520, -80), (-2048,
    5261,
    -8260), (-2864, 7748, 5645)), 4, 1,
    20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0313 : BasePool := (.node gPool8p67_pool67_part_0311
    gPool8p67_pool67_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0314 : BasePool := (.node gPool8p67_pool67_part_0310
    gPool8p67_pool67_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0315 : BasePool := (.node gPool8p67_pool67_part_0307
    gPool8p67_pool67_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0316 : BasePool := (.node gPool8p67_pool67_part_0300
    gPool8p67_pool67_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0317 : BasePool := (.node gPool8p67_pool67_part_0285
    gPool8p67_pool67_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0318 : BasePool := (.leaf ⟨((8525, 5200, -620), (-2192,
    4619,
    8600), (4756, -7192, 5075)), 4, 1, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0319 : BasePool := (.leaf ⟨((3277, -2764, -9040), (9164,
    3277, 2320),
    (2320, -9040, 3605)), 4, 1, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0320 : BasePool := (.node gPool8p67_pool67_part_0318
    gPool8p67_pool67_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0321 : BasePool := (.leaf ⟨((-7379, 6728, 620), (4280,
    5365,
    -7280),
    (-5228, -5104, -6835)), 4, 1, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0322 : BasePool := (.leaf ⟨((-6931, 580, 7192), (7108,
    -1165, 6944), (1240,
    9920, 395)), 4, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0323 : BasePool := (.node gPool8p67_pool67_part_0321
    gPool8p67_pool67_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0324 : BasePool := (.node gPool8p67_pool67_part_0320
    gPool8p67_pool67_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0325 : BasePool := (.leaf ⟨((-2765, 3920, 8780), (-1136,
    -9205, 3752),
    (9548, 40, 2989)), 4, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0326 : BasePool := (.leaf ⟨((3277, -9040, -2764), (2320,
    3605, -9040), (9164,
    2320, 3277)), 4, 2, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0327 : BasePool := (.node gPool8p67_pool67_part_0325
    gPool8p67_pool67_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0328 : BasePool := (.leaf ⟨((-3541, 6520, 6712), (5288,
    7315, -4316), (-7720,
    2020, -6035)), 4, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0329 : BasePool := (.leaf ⟨((2509, -5620, -7888), (-6388,
    -7085, 3016), (-7280,
    4280, -5365)), 4, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0330 : BasePool := (.node gPool8p67_pool67_part_0328
    gPool8p67_pool67_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0331 : BasePool := (.node gPool8p67_pool67_part_0327
    gPool8p67_pool67_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0332 : BasePool := (.node gPool8p67_pool67_part_0324
    gPool8p67_pool67_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0333 : BasePool := (.leaf ⟨((8525, -4880, 1900), (-5104,
    -8555, 928), (1172, -1760, -9779)), 4, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0334 : BasePool := (.leaf ⟨((-4411, 8980, 52), (7748,
    3835,
    -5036), (-4540, -2180, -8645)), 4, 2, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0335 : BasePool := (.node gPool8p67_pool67_part_0333
    gPool8p67_pool67_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0336 : BasePool := (.leaf ⟨((-8203, -2960, -4904), (3280,
    4595, -8260), (4696, -8380, -2797)), 4, 2, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0337 : BasePool := (.leaf ⟨((8315, 4420, -3380), (-5356,
    8005, -2708), (1508, 4060, 9019)), 4, 2, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0338 : BasePool := (.node gPool8p67_pool67_part_0336
    gPool8p67_pool67_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0339 : BasePool := (.node gPool8p67_pool67_part_0335
    gPool8p67_pool67_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0340 : BasePool := (.leaf ⟨((-7379, -6520,
    1772), (-472, 3115, 9496), (-6740, 6920, -2605)), 4, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0341 : BasePool := (.leaf ⟨((-965, -8380, -5380),
    (2036, 5125, -8348), (9748, -1900, 1211)), 4, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0342 : BasePool := (.node gPool8p67_pool67_part_0340
    gPool8p67_pool67_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0343 : BasePool := (.leaf ⟨((781, 9380, 3392),
    (-9892, 1165, -944), (-1280, -3280, 9365)), 4, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0344 : BasePool := (.leaf ⟨((9677, -620, 2464), (2540,
    2605, -9320), (-64, 9640, 2677)), 4, 3, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0345 : BasePool := (.node gPool8p67_pool67_part_0343
    gPool8p67_pool67_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0346 : BasePool := (.node gPool8p67_pool67_part_0342
    gPool8p67_pool67_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0347 : BasePool := (.node gPool8p67_pool67_part_0339
    gPool8p67_pool67_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0348 : BasePool := (.node gPool8p67_pool67_part_0332
    gPool8p67_pool67_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0349 : BasePool := (.leaf ⟨((-3269, 6020, 7292), (-6508,
    4165, -6356), (-6860, -6820, 2555)), 4, 3, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0350 : BasePool := (.leaf ⟨((-883, 4960, 8644), (-9920,
    395,
    -1240), (-956, -8680, 4883)), 4, 3, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0351 : BasePool := (.node gPool8p67_pool67_part_0349
    gPool8p67_pool67_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0352 : BasePool := (.leaf ⟨((6061, -3700, -7048), (5452,
    -4525, 7064), (-5800, -8120, -725)), 4, 3, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0353 : BasePool := (.leaf ⟨((-7181, -6640, 2108), (-2608,
    -245, -9656), (6460, -7480, -1555)), 4, 3, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0354 : BasePool := (.node gPool8p67_pool67_part_0352
    gPool8p67_pool67_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0355 : BasePool := (.node gPool8p67_pool67_part_0351
    gPool8p67_pool67_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0356 : BasePool := (.leaf ⟨((3571, -580, -9328), (2372,
    9715, 304), (9040, -2320, 3605)), 4, 3, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0357 : BasePool := (.leaf ⟨((-883, 8644, 4960), (956,
    -4883,
    8680), (9920, 1240, -395)), 4, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0358 : BasePool := (.node gPool8p67_pool67_part_0356
    gPool8p67_pool67_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0359 : BasePool := (.leaf ⟨((6061, -7048, -3700), (5800,
    725, 8120), (-5452, -7064, 4525)), 4, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0360 : BasePool := (.leaf ⟨((3571, -9328, -580), (-9040,
    -3605, 2320), (-2372, -304, -9715)), 4, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0361 : BasePool := (.node gPool8p67_pool67_part_0359
    gPool8p67_pool67_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0362 : BasePool := (.node gPool8p67_pool67_part_0358
    gPool8p67_pool67_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0363 : BasePool := (.node gPool8p67_pool67_part_0355
    gPool8p67_pool67_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0364 : BasePool := (.leaf ⟨((-8275, -200, 5620), (-3112,
    8491, -4280), (-4684, -5288, -7085)), 4,
    4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0365 : BasePool := (.leaf ⟨((-7181, 2108, -6640), (-6460,
    1555, 7480), (2608, 9656, 245)), 4, 4, 7,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0366 : BasePool := (.node gPool8p67_pool67_part_0364
    gPool8p67_pool67_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0367 : BasePool := (.leaf ⟨((-4805, 8540, -2020), (3788,
    -59, -9260), (-7916, -5212, -3205)), 4, 4,
    8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0368 : BasePool := (.leaf ⟨((9677, 2464, -620), (64,
    -2677,
    -9640), (-2540, 9320, -2605)), 4, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0369 : BasePool := (.node gPool8p67_pool67_part_0367
    gPool8p67_pool67_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0370 : BasePool := (.node gPool8p67_pool67_part_0366
    gPool8p67_pool67_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0371 : BasePool := (.leaf ⟨((-965, -5380, -8380), (-9748,
    -1211, 1900), (-2036, 8348, -5125)), 4,
    4, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0372 : BasePool := (.leaf ⟨((-5075, 2900, 8120), (-7252,
    3661, -5840), (-4664, -8848, 245)), 4, 4,
    20, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0373 : BasePool := (.node gPool8p67_pool67_part_0371
    gPool8p67_pool67_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0374 : BasePool := (.leaf ⟨((8005, 2708, -5356), (-4060,
    9019, -1508), (4420, 3380, 8315)), 4,
    5, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0375 : BasePool := (.leaf ⟨((-5075, -7252, 4664), (2900,
    3661, 8848), (-8120, 5840, 245)), 4, 5, 5,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0376 : BasePool := (.node gPool8p67_pool67_part_0374
    gPool8p67_pool67_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0377 : BasePool := (.node gPool8p67_pool67_part_0373
    gPool8p67_pool67_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0378 : BasePool := (.node gPool8p67_pool67_part_0370
    gPool8p67_pool67_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0379 : BasePool := (.node gPool8p67_pool67_part_0363
    gPool8p67_pool67_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0380 : BasePool := (.node gPool8p67_pool67_part_0348
    gPool8p67_pool67_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0381 : BasePool := (.node gPool8p67_pool67_part_0317
    gPool8p67_pool67_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0382 : BasePool := (.leaf ⟨((8315, -1508, 5356), (-3380,
    -9019, 2708), (4420, -4060, -8005)), 4, 5, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0383 : BasePool := (.leaf ⟨((-8845, -4640, 580), (-1120,
    3307,
    9376), (-4540, 8224, -3443)), 4, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0384 : BasePool := (.node gPool8p67_pool67_part_0382
    gPool8p67_pool67_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0385 : BasePool := (.leaf ⟨((-6805, -1760, 7120), (1760,
    9037, 3916), (-7120, 3916, -5837)), 4, 5, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0386 : BasePool := (.leaf ⟨((-7685, -172, 6404), (-580,
    9979,
    -428), (-6380, -700, -7675)), 4, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0387 : BasePool := (.node gPool8p67_pool67_part_0385
    gPool8p67_pool67_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0388 : BasePool := (.node gPool8p67_pool67_part_0384
    gPool8p67_pool67_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0389 : BasePool := (.leaf ⟨((9715, 1856, 1508),
    (-1280, 9365, -3280), (-2020, 2992, 9331)), 4, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0390 : BasePool := (.leaf ⟨((8525, 3952, 3436), (-5200,
    5611, 6448), (620, -7280, 6835)), 4, 5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0391 : BasePool := (.node gPool8p67_pool67_part_0389
    gPool8p67_pool67_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0392 : BasePool := (.leaf ⟨((7435, 6416, -1912), (-1520,
    -1165, -9820), (-6520, 7588, 109)), 4, 5, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0393 : BasePool := (.leaf ⟨((-1555, 6460, 7480), (9860,
    493,
    1624), (680, 7624, -6443)), 4, 5, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0394 : BasePool := (.node gPool8p67_pool67_part_0392
    gPool8p67_pool67_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0395 : BasePool := (.node gPool8p67_pool67_part_0391
    gPool8p67_pool67_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0396 : BasePool := (.node gPool8p67_pool67_part_0388
    gPool8p67_pool67_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0397 : BasePool := (.leaf ⟨((-6805, -4640,
    5680), (-4640, -3277, -8236), (5680, -8236, 77)), 4, 5, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0398 : BasePool := (.leaf ⟨((6125, -7868, -824),
    (-700, 499, -9968), (7880, 6160, -245)), 4, 5, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0399 : BasePool := (.node gPool8p67_pool67_part_0397
    gPool8p67_pool67_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0400 : BasePool := (.leaf ⟨((5755, 1508, -8044),
    (2540, 9019, 3508), (7780, -4060, 4805)), 4, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0401 : BasePool := (.leaf ⟨((6835, -6448, -3436), (7280,
    5611, 3952), (-620, -5200, 8525)), 4, 6, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0402 : BasePool := (.node gPool8p67_pool67_part_0400
    gPool8p67_pool67_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0403 : BasePool := (.node gPool8p67_pool67_part_0399
    gPool8p67_pool67_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0404 : BasePool := (.leaf ⟨((-1555, 7480, 6460),
    (680, -6443, 7624), (9860, 1624, 493)), 4, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0405 : BasePool := (.leaf ⟨((-4085, 9104, 728), (-7120,
    -2675, -6500), (-5720, -3172, 7571)), 4, 6, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0406 : BasePool := (.node gPool8p67_pool67_part_0404
    gPool8p67_pool67_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0407 : BasePool := (.leaf ⟨((-6805, 5680, -4640),
    (5680, 77, -8236), (-4640, -8236, -3277)), 4, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0408 : BasePool := (.leaf ⟨((7435, -1912, 6416), (-6520,
    109, 7588), (-1520, -9820, -1165)), 4, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0409 : BasePool := (.node gPool8p67_pool67_part_0407
    gPool8p67_pool67_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0410 : BasePool := (.node gPool8p67_pool67_part_0406
    gPool8p67_pool67_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0411 : BasePool := (.node gPool8p67_pool67_part_0403
    gPool8p67_pool67_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0412 : BasePool := (.node gPool8p67_pool67_part_0396
    gPool8p67_pool67_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0413 : BasePool := (.leaf ⟨((9715, 1508, 1856), (2020,
    -9331, -2992), (1280, 3280, -9365)), 4, 6, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0414 : BasePool := (.leaf ⟨((-7685, 6404, -172), (-6380,
    -7675, -700), (-580, -428, 9979)), 4, 6, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0415 : BasePool := (.node gPool8p67_pool67_part_0413
    gPool8p67_pool67_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0416 : BasePool := (.leaf ⟨((8005, -5356, 2708), (4420,
    8315, 3380), (-4060, -1508, 9019)), 4, 6, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0417 : BasePool := (.leaf ⟨((3795, 4140, -8280), (4140,
    -8763, -2484), (-8280, -2484, -5037)), 0, 5, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0418 : BasePool := (.node gPool8p67_pool67_part_0416
    gPool8p67_pool67_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0419 : BasePool := (.node gPool8p67_pool67_part_0415
    gPool8p67_pool67_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0420 : BasePool := (.leaf ⟨((-9715, -580, 2320), (-2204,
    -1595, -9628), (928, -9860, 1421)), 2, 3, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0421 : BasePool := (.leaf ⟨((5075, -8120, 2900), (1624,
    4205, 8932), (-8468, -4060, 3451)), 3, 2, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0422 : BasePool := (.node gPool8p67_pool67_part_0420
    gPool8p67_pool67_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0423 : BasePool := (.leaf ⟨((-8555, 4640, 2320), (-4640,
    -4843, -7424), (-2320, -7424, 6293)), 3, 5, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0424 : BasePool := (.leaf ⟨((-4595, 2660, 8480), (8260,
    -2245, 5180), (3280, 9380, -1165)), 4, 0, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0425 : BasePool := (.node gPool8p67_pool67_part_0423
    gPool8p67_pool67_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0426 : BasePool := (.node gPool8p67_pool67_part_0422
    gPool8p67_pool67_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0427 : BasePool := (.node gPool8p67_pool67_part_0419
    gPool8p67_pool67_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0428 : BasePool := (.leaf ⟨((6955, 6920, -1960), (5320,
    -3115, 7880), (4840, -6520, -5845)),
    4, 0, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0429 : BasePool := (.leaf ⟨((9395, 3380, 640), (20,
    -1915,
    9820), (3440, -9220, -1805)), 2, 0, 5,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0430 : BasePool := (.node gPool8p67_pool67_part_0428
    gPool8p67_pool67_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0431 : BasePool := (.leaf ⟨((-5075, 5800, 6380), (-7880,
    -6125, -700), (3500, -5380, 7675)), 2, 0,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0432 : BasePool := (.leaf ⟨((-5075, 6380, 5800), (-3500,
    -7675, 5380), (7880, 700, 6125)), 3, 0, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0433 : BasePool := (.node gPool8p67_pool67_part_0431
    gPool8p67_pool67_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0434 : BasePool := (.node gPool8p67_pool67_part_0430
    gPool8p67_pool67_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0435 : BasePool := (.leaf ⟨((7675, 3620, 5300), (3100,
    -9325, 1880), (5620, 200, -8275)), 4,
    0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0436 : BasePool := (.leaf ⟨((-6873, -6714, -2790), (2610,
    1305, -9570), (6786, -7302, 855)), 0, 1, 12,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0437 : BasePool := (.node gPool8p67_pool67_part_0435
    gPool8p67_pool67_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0438 : BasePool := (.leaf ⟨((3321, -4122, -8490), (1422,
    -8679, 4770), (-9330, -2790, -2295)), 0, 1,
    19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0439 : BasePool := (.leaf ⟨((-8247, -3510, 4446), (4446,
    855, 8922), (-3510, 9330, 855)), 0, 3, 3,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0440 : BasePool := (.node gPool8p67_pool67_part_0438
    gPool8p67_pool67_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0441 : BasePool := (.node gPool8p67_pool67_part_0437
    gPool8p67_pool67_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0442 : BasePool := (.node gPool8p67_pool67_part_0434
    gPool8p67_pool67_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0443 : BasePool := (.node gPool8p67_pool67_part_0427
    gPool8p67_pool67_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0444 : BasePool := (.node gPool8p67_pool67_part_0412
    gPool8p67_pool67_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0445 : BasePool := (.leaf ⟨((-9801, 18, -2010), (-1782,
    4551, 8730),
    (930, 8910, -4455)), 0, 4, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0446 : BasePool := (.leaf ⟨((-7545, -3870, -5310),
    (-6390,
    2439, 7302),
    (-1530, 8898, -4311)), 0, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0447 : BasePool := (.node gPool8p67_pool67_part_0445
    gPool8p67_pool67_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0448 : BasePool := (.leaf ⟨((1593, 6174, -7710), (-9450,
    3225, 630),
    (2874, 7182, 6345)), 0, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0449 : BasePool := (.leaf ⟨((-7335, 6570, -1770), (6786,
    6873, -2610), (-498,
    -3114, -9495)), 0, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0450 : BasePool := (.node gPool8p67_pool67_part_0448
    gPool8p67_pool67_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0451 : BasePool := (.node gPool8p67_pool67_part_0447
    gPool8p67_pool67_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0452 : BasePool := (.leaf ⟨((-8793, -1674, -4470),
    (-4050,
    7575,
    5130), (2526, 6318, -7335)), 0, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0453 : BasePool := (.leaf ⟨((9495, 2010, -2430), (2094,
    -9783, 90),
    (-2358, -594, -9705)), 0, 1, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0454 : BasePool := (.node gPool8p67_pool67_part_0452
    gPool8p67_pool67_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0455 : BasePool := (.leaf ⟨((-6345, 6090, 4770), (-1554,
    -7047,
    6930), (7578, 3654, 5415)), 0, 1, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0456 : BasePool := (.leaf ⟨((1929, 4122, -8910), (-8478,
    -3879, -3630),
    (-4950, 8250, 2745)), 0, 1, 20, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0457 : BasePool := (.node gPool8p67_pool67_part_0455
    gPool8p67_pool67_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0458 : BasePool := (.node gPool8p67_pool67_part_0454
    gPool8p67_pool67_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0459 : BasePool := (.node gPool8p67_pool67_part_0451
    gPool8p67_pool67_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0460 : BasePool := (.leaf ⟨((-3255, 7830, 5310),
    (9198, 1305, 3714), (2214, 6090, -7623)), 0, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0461 : BasePool := (.leaf ⟨((9975, -630, 450), (-738,
    -9495, 3066), (234, -3090, -9513)), 0, 2, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0462 : BasePool := (.node gPool8p67_pool67_part_0460
    gPool8p67_pool67_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0463 : BasePool := (.leaf ⟨((567, -6930, -7194),
    (-9306, -2985, 2142), (-3630, 6570, -6615)), 0, 2, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0464 : BasePool := (.leaf ⟨((-5337, 6570, 5334),
    (-8334, -2985, -4662), (-1470, -6930, 7065)), 0, 2, 23, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0465 : BasePool := (.node gPool8p67_pool67_part_0463
    gPool8p67_pool67_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0466 : BasePool := (.node gPool8p67_pool67_part_0462
    gPool8p67_pool67_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0467 : BasePool := (.leaf ⟨((-9495,
    -2010, -2430), (-2850, 2169, 9342), (-1350, 9558, -2631)), 0, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0468 : BasePool := (.leaf ⟨((-9495, 630,
    3090), (3150, 2361, 9198), (-150, 9702, -2439)), 0, 5, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0469 : BasePool := (.node gPool8p67_pool67_part_0467
    gPool8p67_pool67_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0470 : BasePool := (.leaf ⟨((-9495,
    -2430, -2010), (1350, 2631, -9558), (2850, -9342, -2169)), 0, 6, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0471 : BasePool := (.leaf ⟨((-7785,
    3762, 5034), (-5130, 825, -8550), (-3630, -9234, 1287)), 0, 6, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0472 : BasePool := (.node gPool8p67_pool67_part_0470
    gPool8p67_pool67_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0473 : BasePool := (.node gPool8p67_pool67_part_0469
    gPool8p67_pool67_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0474 : BasePool := (.node gPool8p67_pool67_part_0466
    gPool8p67_pool67_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0475 : BasePool := (.node gPool8p67_pool67_part_0459
    gPool8p67_pool67_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0476 : BasePool := (.leaf ⟨((-9107, -3176, 2660), (-824,
    -4907, -8680), (4060, -8120, 4205)), 2, 1,
    4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0477 : BasePool := (.leaf ⟨((-7987, -3616, -4820),
    (-6016,
    5237, 6040), (340, 7720, -6355)), 2, 1, 17,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0478 : BasePool := (.node gPool8p67_pool67_part_0476
    gPool8p67_pool67_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0479 : BasePool := (.leaf ⟨((5203, -6860, 5096), (6860,
    -205, -7280), (5096, 7280, 4597)), 2, 3, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0480 : BasePool := (.leaf ⟨((1165, -8480, 5180), (5536,
    4885, 6752), (-8252, 2080, 5261)), 2, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0481 : BasePool := (.node gPool8p67_pool67_part_0479
    gPool8p67_pool67_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0482 : BasePool := (.node gPool8p67_pool67_part_0478
    gPool8p67_pool67_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0483 : BasePool := (.leaf ⟨((5075, -3880, -7700), (-8584,
    -3115, -4088), (-812, 8680, -4909)), 2,
    3, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0484 : BasePool := (.leaf ⟨((-5621, 280, -8272), (-5528,
    7315, 4004), (6160, 6820, -3955)), 2, 3, 7,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0485 : BasePool := (.node gPool8p67_pool67_part_0483
    gPool8p67_pool67_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0486 : BasePool := (.leaf ⟨((4403, 8780, -1904), (-4940,
    595, -8680), (-7504, 4760, 4597)), 2, 3,
    13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0487 : BasePool := (.leaf ⟨((6931, 892, 7160), (580,
    -9965,
    680), (7192, -56, -6955)), 2, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0488 : BasePool := (.node gPool8p67_pool67_part_0486
    gPool8p67_pool67_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0489 : BasePool := (.node gPool8p67_pool67_part_0485
    gPool8p67_pool67_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0490 : BasePool := (.node gPool8p67_pool67_part_0482
    gPool8p67_pool67_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0491 : BasePool := (.leaf ⟨((5771, -928, -8120), (-8000,
    -2675, -5380), (-1672, 9596,
    -2285)), 2, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0492 : BasePool := (.leaf ⟨((8845, -2960, 3620), (-3248,
    -9461, 200), (3364, -1352,
    -9325)), 2, 4, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0493 : BasePool := (.node gPool8p67_pool67_part_0491
    gPool8p67_pool67_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0494 : BasePool := (.leaf ⟨((3835, -2180, -8980), (6028,
    -6779, 4220), (-7004,
    -7028, -1285)), 2, 4, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0495 : BasePool := (.leaf ⟨((-9275, -1724, 3332), (-2380,
    -4165, -8780), (2900,
    -8932, 3451)), 2, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0496 : BasePool := (.node gPool8p67_pool67_part_0494
    gPool8p67_pool67_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0497 : BasePool := (.node gPool8p67_pool67_part_0493
    gPool8p67_pool67_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0498 : BasePool := (.leaf ⟨((8275, -4376, -3532), (-1880,
    -8075,
    5600), (-5300, -3968, -7501)), 2, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0499 : BasePool := (.leaf ⟨((-1595, -8492, -5044),
    (-9860,
    1669,
    308), (580, 5020, -8635)), 2, 6, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0500 : BasePool := (.node gPool8p67_pool67_part_0498
    gPool8p67_pool67_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0501 : BasePool := (.leaf ⟨((-3115, 9272, 2104), (1880,
    2771,
    -9428), (-9320, -2540, -2605)), 2, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0502 : BasePool := (.leaf ⟨((-7987, -4820, -3616), (-340,
    6355,
    -7720), (6016, -6040, -5237)), 3, 2, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0503 : BasePool := (.node gPool8p67_pool67_part_0501
    gPool8p67_pool67_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0504 : BasePool := (.node gPool8p67_pool67_part_0500
    gPool8p67_pool67_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0505 : BasePool := (.node gPool8p67_pool67_part_0497
    gPool8p67_pool67_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0506 : BasePool := (.node gPool8p67_pool67_part_0490
    gPool8p67_pool67_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0507 : BasePool := (.node gPool8p67_pool67_part_0475
    gPool8p67_pool67_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0508 : BasePool := (.node gPool8p67_pool67_part_0444
    gPool8p67_pool67_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0509 : BasePool := (.node gPool8p67_pool67_part_0381
    gPool8p67_pool67_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p67_pool67_part_0510 : BasePool := (.node gPool8p67_pool67_part_0254
    gPool8p67_pool67_part_0509)

/-- Generated certificate root. -/
noncomputable def pool67 : BasePool := gPool8p67_pool67_part_0510

theorem pool67_ok : poolValid 23 29 dirs23 dirs29 pool67 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
