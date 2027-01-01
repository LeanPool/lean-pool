/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p94 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool94` for the quad geo pool8p94 case. -/
noncomputable abbrev gPool8p94_pool94_part_0000 : BasePool := (.leaf ⟨((1675, -1120, 9800), (3136,
    9485, 548), (-9352, 2980, 1939)), 4, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0001 : BasePool := (.leaf ⟨((1595, 9628, -2204), (-7540,
    2629,
    6028), (6380, 700, 7675)), 4, 6, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0002 : BasePool := (.node gPool8p94_pool94_part_0000
    gPool8p94_pool94_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0003 : BasePool := (.leaf ⟨((-8435, 4352, 3164), (-4480,
    -8939,
    352), (2980, -1120, 9485)), 4, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0004 : BasePool := (.leaf ⟨((-5751, -6282, -5250), (7182,
    -6951, 450),
    (-3930, -3510, 8505)), 0, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0005 : BasePool := (.node gPool8p94_pool94_part_0003
    gPool8p94_pool94_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0006 : BasePool := (.node gPool8p94_pool94_part_0002
    gPool8p94_pool94_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0007 : BasePool := (.leaf ⟨((-2765, -8780, 3920), (-3764,
    -2765, -8848), (8848, -3920, -2539)), 2, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0008 : BasePool := (.leaf ⟨((8635, 3476, -3668), (-4220,
    965,
    -9020), (-2780, 9332, 2299)), 3, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0009 : BasePool := (.node gPool8p94_pool94_part_0007
    gPool8p94_pool94_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0010 : BasePool := (.leaf ⟨((-4025, -8050, -4370),
    (-2254,
    5497, -8050), (8878, -2254, -4025)), 3, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0011 : BasePool := (.leaf ⟨((-6061, -52, 7960), (-7540,
    3245,
    -5720), (-2552, -9464, -2005)), 2, 4, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0012 : BasePool := (.node gPool8p94_pool94_part_0010
    gPool8p94_pool94_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0013 : BasePool := (.node gPool8p94_pool94_part_0009
    gPool8p94_pool94_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0014 : BasePool := (.node gPool8p94_pool94_part_0006
    gPool8p94_pool94_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0015 : BasePool := (.leaf ⟨((-4411, 7948,
    -4180), (4700, -1925, -8620), (-7652, -5764, -2885)), 3, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0016 : BasePool := (.leaf ⟨((-7379, -620,
    6728), (5228, -6835, 5104), (4280, 7280, 5365)), 2, 2, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0017 : BasePool := (.node gPool8p94_pool94_part_0015
    gPool8p94_pool94_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0018 : BasePool := (.leaf ⟨((4887, 7734,
    4050), (-5790, 6345, -5130), (-6534, 162, 7575)), 0, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0019 : BasePool := (.leaf ⟨((307, -3776, -9260),
    (-7424, -6293, 2320), (-6700, 6800, -2995)), 1, 4, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0020 : BasePool := (.node gPool8p94_pool94_part_0018
    gPool8p94_pool94_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0021 : BasePool := (.node gPool8p94_pool94_part_0017
    gPool8p94_pool94_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0022 : BasePool := (.leaf ⟨((-4045,
    -4204, -8128), (-6380, -5075, 5800), (-6560, 7528, -629)), 1, 6, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0023 : BasePool := (.leaf ⟨((4525,
    8308, 3256), (-3700, 5069, -7792), (-8120, 2320, 5365)), 1, 6, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0024 : BasePool := (.node gPool8p94_pool94_part_0022
    gPool8p94_pool94_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0025 : BasePool := (.leaf ⟨((6835,
    6196, 3872), (-7220, 4915, 4880), (1120, -6128, 7829)), 2, 6, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0026 : BasePool := (.leaf ⟨((6635, -4880,
    -5680), (7088, 6541, 2660), (2416, -5788, 7795)), 3, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0027 : BasePool := (.node gPool8p94_pool94_part_0025
    gPool8p94_pool94_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0028 : BasePool := (.node gPool8p94_pool94_part_0024
    gPool8p94_pool94_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0029 : BasePool := (.node gPool8p94_pool94_part_0021
    gPool8p94_pool94_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0030 : BasePool := (.node gPool8p94_pool94_part_0014
    gPool8p94_pool94_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0031 : BasePool := (.leaf ⟨((6035, -4316, -6712), (-2020,
    7315, -6520), (7720, 5288, 3541)), 3, 6, 20,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0032 : BasePool := (.leaf ⟨((-3595, -4880, -7960), (-560,
    8627, -5036), (9320, -1364, -3373)), 3, 6, 21,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0033 : BasePool := (.node gPool8p94_pool94_part_0031
    gPool8p94_pool94_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0034 : BasePool := (.leaf ⟨((-2765, -9376, -2132), (8320,
    -3445, 4360), (-4820, -568, 8749)), 3, 6,
    24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0035 : BasePool := (.leaf ⟨((-7669, 5992, 2320), (6040,
    7955, -580), (-2192, 956, -9715)), 4, 4, 1,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0036 : BasePool := (.node gPool8p94_pool94_part_0034
    gPool8p94_pool94_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0037 : BasePool := (.node gPool8p94_pool94_part_0033
    gPool8p94_pool94_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0038 : BasePool := (.leaf ⟨((4805, 4060, 7780), (3508,
    -9019, 2540), (8044, 1508, -5755)), 4,
    4, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0039 : BasePool := (.leaf ⟨((9605, -1180, 2540), (1844,
    -4165, -8908), (2108, 9020, -3781)), 1, 2, 15,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0040 : BasePool := (.node gPool8p94_pool94_part_0038
    gPool8p94_pool94_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0041 : BasePool := (.leaf ⟨((245, 7880, 6160), (-9800,
    -1043, 1724), (2000, -6076, 7693)), 2, 6, 13,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0042 : BasePool := (.leaf ⟨((7675, -3100, 5620), (-2068,
    7099, 6740), (-6076, -6332, 4805)), 3, 4, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0043 : BasePool := (.node gPool8p94_pool94_part_0041
    gPool8p94_pool94_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0044 : BasePool := (.node gPool8p94_pool94_part_0040
    gPool8p94_pool94_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0045 : BasePool := (.node gPool8p94_pool94_part_0037
    gPool8p94_pool94_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0046 : BasePool := (.leaf ⟨((725, 9512, -3016), (5800,
    2059,
    7888), (8120, -2320,
    -5365)), 1, 6, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0047 : BasePool := (.leaf ⟨((2745, 2442, -9306), (3630,
    -9225, -1350), (-8910, -3006,
    -3417)), 0, 6, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0048 : BasePool := (.node gPool8p94_pool94_part_0046
    gPool8p94_pool94_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0049 : BasePool := (.leaf ⟨((-1397, -7480, -6496), (4360,
    -6355, 6380), (-8896,
    -1940, 4147)), 4, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0050 : BasePool := (.leaf ⟨((-7493, 2540, -6124), (1180,
    9605, 2540), (6524, 1180,
    -7493)), 4, 2, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0051 : BasePool := (.node gPool8p94_pool94_part_0049
    gPool8p94_pool94_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0052 : BasePool := (.node gPool8p94_pool94_part_0048
    gPool8p94_pool94_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0053 : BasePool := (.leaf ⟨((-1555, -9020, -4040), (836,
    3955, -9152),
    (9848, -1760, 139)), 4, 2, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0054 : BasePool := (.leaf ⟨((1421, 9860, 928), (-8572,
    755,
    5104), (4960,
    -1520, 8555)), 2, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0055 : BasePool := (.node gPool8p94_pool94_part_0053
    gPool8p94_pool94_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0056 : BasePool := (.leaf ⟨((955, -7220, 6860), (8324,
    -3205, -4532), (5468,
    6140, 5701)), 2, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0057 : BasePool := (.leaf ⟨((5125, 5620, 6500), (8324,
    -5125, -2132), (2132, 6500,
    -7301)), 2, 3, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0058 : BasePool := (.node gPool8p94_pool94_part_0056
    gPool8p94_pool94_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0059 : BasePool := (.node gPool8p94_pool94_part_0055
    gPool8p94_pool94_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0060 : BasePool := (.node gPool8p94_pool94_part_0052
    gPool8p94_pool94_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0061 : BasePool := (.node gPool8p94_pool94_part_0045
    gPool8p94_pool94_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0062 : BasePool := (.node gPool8p94_pool94_part_0030
    gPool8p94_pool94_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0063 : BasePool := (.leaf ⟨((9461, 1352, -2960),
    (200, -9325, -3620), (-3248, 3364, -8845)), 2, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0064 : BasePool := (.leaf ⟨((661, -9248, -3760), (-9440,
    -1805, 2780), (-3248, 3364, -8845)), 2, 4, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0065 : BasePool := (.node gPool8p94_pool94_part_0063
    gPool8p94_pool94_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0066 : BasePool := (.leaf ⟨((-5075, -8600, 620),
    (-2552, 811, -9640), (8236, -5048, -2605)), 2, 4, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0067 : BasePool := (.leaf ⟨((9205, 3160, -2320), (3112,
    -9491, -580), (-2384, -188, -9715)), 2, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0068 : BasePool := (.node gPool8p94_pool94_part_0066
    gPool8p94_pool94_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0069 : BasePool := (.node gPool8p94_pool94_part_0065
    gPool8p94_pool94_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0070 : BasePool := (.leaf ⟨((-4843, 7424,
    -4640), (8576, 2957, -4220), (-1760, -6020, -7795)), 2, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0071 : BasePool := (.leaf ⟨((-1285, -1420,
    9820), (2012, 9659, 1660), (-9716, 2188, -955)), 2, 4, 19, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0072 : BasePool := (.node gPool8p94_pool94_part_0070
    gPool8p94_pool94_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0073 : BasePool := (.leaf ⟨((-9485,
    -1712, 2684), (-2320, -2059, -9512), (2180, -9640, 1555)), 2, 5, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0074 : BasePool := (.leaf ⟨((5965, 7888,
    -1516), (-4880, 2059, -8488), (-6380, 5800, 5075)), 2, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0075 : BasePool := (.node gPool8p94_pool94_part_0073
    gPool8p94_pool94_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0076 : BasePool := (.node gPool8p94_pool94_part_0072
    gPool8p94_pool94_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0077 : BasePool := (.node gPool8p94_pool94_part_0069
    gPool8p94_pool94_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0078 : BasePool := (.leaf ⟨((-4595, 8848, 836), (-2960,
    -2411, 9248), (8380, 4000, 3725)), 2, 6, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0079 : BasePool := (.leaf ⟨((2125, 304, -9772), (7120,
    6805,
    1760), (6700, -7328, 1229)), 2, 6, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0080 : BasePool := (.node gPool8p94_pool94_part_0078
    gPool8p94_pool94_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0081 : BasePool := (.leaf ⟨((-6635, 496, 7472), (7120,
    -2675, 6500), (2320, 9628, 1421)), 2, 6, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0082 : BasePool := (.leaf ⟨((-5075,
    8600, -620), (2552, 811, -9640), (-8236, -5048, -2605)), 3, 1, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0083 : BasePool := (.node gPool8p94_pool94_part_0081
    gPool8p94_pool94_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0084 : BasePool := (.node gPool8p94_pool94_part_0080
    gPool8p94_pool94_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0085 : BasePool := (.leaf ⟨((-3259, 8788, 3500), (8380,
    965,
    5380), (4388, 4684, -7675)), 3, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0086 : BasePool := (.leaf ⟨((-6989,
    -5452, -4640), (-6860, 3245, 6520), (-2048, 7736, -6005)), 3, 1, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0087 : BasePool := (.node gPool8p94_pool94_part_0085
    gPool8p94_pool94_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0088 : BasePool := (.leaf ⟨((3853, 9104, 1540), (6896,
    -3947, 6080), (6140, -1280, -7795)), 3, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0089 : BasePool := (.leaf ⟨((-4619, 8600, -2192), (-7192,
    -5075, -4756), (-5200, -620, 8525)), 3, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0090 : BasePool := (.node gPool8p94_pool94_part_0088
    gPool8p94_pool94_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0091 : BasePool := (.node gPool8p94_pool94_part_0087
    gPool8p94_pool94_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0092 : BasePool := (.node gPool8p94_pool94_part_0084
    gPool8p94_pool94_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0093 : BasePool := (.node gPool8p94_pool94_part_0077
    gPool8p94_pool94_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0094 : BasePool := (.leaf ⟨((4085, 8848, 2264), (4880,
    -4211, 7652), (7720, -2020, -6035)),
    3, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0095 : BasePool := (.leaf ⟨((3245, 2380, -9160), (1100,
    9523, 2864), (9400, -1936, 2827)), 3, 5,
    21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0096 : BasePool := (.node gPool8p94_pool94_part_0094
    gPool8p94_pool94_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0097 : BasePool := (.leaf ⟨((9205, 3752, -1136), (-40,
    2989,
    9548), (3920, -8780, 2765)), 3, 6,
    10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0098 : BasePool := (.leaf ⟨((725, 5800, -8120), (6712,
    5741,
    4700), (7384, -5788, -3475)), 4, 1, 1,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0099 : BasePool := (.node gPool8p94_pool94_part_0097
    gPool8p94_pool94_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0100 : BasePool := (.node gPool8p94_pool94_part_0096
    gPool8p94_pool94_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0101 : BasePool := (.leaf ⟨((-6101, 7832, -1240), (7480,
    5165, -4180), (-2632, -3476,
    -9005)), 4, 1, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0102 : BasePool := (.leaf ⟨((1267, 9056, -4060), (-5056,
    -2933, -8120), (-8540, 3080,
    4205)), 4, 1, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0103 : BasePool := (.node gPool8p94_pool94_part_0101
    gPool8p94_pool94_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0104 : BasePool := (.leaf ⟨((-755, 9860, 1520), (8572,
    1421,
    -4960), (-5104, 928,
    -8555)), 4, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0105 : BasePool := (.leaf ⟨((8437, -784, -5320), (784,
    -9613, 2660), (-5320, -2660,
    -8045)), 4, 1, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0106 : BasePool := (.node gPool8p94_pool94_part_0104
    gPool8p94_pool94_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0107 : BasePool := (.node gPool8p94_pool94_part_0103
    gPool8p94_pool94_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0108 : BasePool := (.node gPool8p94_pool94_part_0100
    gPool8p94_pool94_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0109 : BasePool := (.leaf ⟨((-9275, -2380, 2900), (-1724,
    -4165,
    -8932), (3332, -8780, 3451)), 4, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0110 : BasePool := (.leaf ⟨((9605, 1180, -2540), (-1844,
    -4165,
    -8908), (-2108, 9020, -3781)), 4, 3, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0111 : BasePool := (.node gPool8p94_pool94_part_0109
    gPool8p94_pool94_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0112 : BasePool := (.leaf ⟨((5845, 7880, -1960), (-7784,
    6125, 1412), (2312, 700, 9709)), 4, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0113 : BasePool := (.leaf ⟨((403, -4360, 8996), (9160,
    -3445,
    -2080), (4004, 8320, 3853)), 4, 3, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0114 : BasePool := (.node gPool8p94_pool94_part_0112
    gPool8p94_pool94_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0115 : BasePool := (.node gPool8p94_pool94_part_0111
    gPool8p94_pool94_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0116 : BasePool := (.leaf ⟨((3445, -9160, -2080),
    (-9208, -3731, 1180), (-1856, 1508, -9715)), 4, 4, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0117 : BasePool := (.leaf ⟨((7571, 3172, -5720),
    (-6500, 2675, -7120), (-728, 9104, 4085)), 4, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0118 : BasePool := (.node gPool8p94_pool94_part_0116
    gPool8p94_pool94_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0119 : BasePool := (.leaf ⟨((-2261, 6248,
    -7480), (-7480, -6035, -2780), (-6248, 4964, 6035)), 4, 4, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0120 : BasePool := (.leaf ⟨((1915, 7868,
    5876), (3380, -6149, 7132), (9220, 620, -3835)), 4, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0121 : BasePool := (.node gPool8p94_pool94_part_0119
    gPool8p94_pool94_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0122 : BasePool := (.node gPool8p94_pool94_part_0118
    gPool8p94_pool94_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0123 : BasePool := (.node gPool8p94_pool94_part_0115
    gPool8p94_pool94_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0124 : BasePool := (.node gPool8p94_pool94_part_0108
    gPool8p94_pool94_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0125 : BasePool := (.node gPool8p94_pool94_part_0093
    gPool8p94_pool94_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0126 : BasePool := (.node gPool8p94_pool94_part_0062
    gPool8p94_pool94_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0127 : BasePool := (.leaf ⟨((1595, -9860, 580), (-6380,
    -1477, -7564), (7540, 836, -6523)),
    4, 6, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0128 : BasePool := (.leaf ⟨((1555, 6460, -7480), (-2108,
    -7181, -6640), (-9656, 2608, 245)), 2, 4,
    1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0129 : BasePool := (.node gPool8p94_pool94_part_0127
    gPool8p94_pool94_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0130 : BasePool := (.leaf ⟨((725, -5800, -8120), (7048,
    6061, -3700), (7064, -5452, 4525)), 2, 4,
    18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0131 : BasePool := (.leaf ⟨((3347, 9404, -680), (6404,
    -2797, -7160), (-6920, 1960, -6955)), 2, 4, 21,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0132 : BasePool := (.node gPool8p94_pool94_part_0130
    gPool8p94_pool94_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0133 : BasePool := (.node gPool8p94_pool94_part_0129
    gPool8p94_pool94_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0134 : BasePool := (.leaf ⟨((2797, 4904, 8260), (4696,
    -8203, 3280), (8380, 2960, -4595)),
    3, 4, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0135 : BasePool := (.leaf ⟨((-5573, -4420, -7036),
    (-1100,
    -8005, 5900), (-8236, 4060, 3973)), 4,
    3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0136 : BasePool := (.node gPool8p94_pool94_part_0134
    gPool8p94_pool94_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0137 : BasePool := (.leaf ⟨((3445, 8480, 4040), (-8576,
    4595, -2332), (-3832, -2660, 8851)),
    4, 3, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0138 : BasePool := (.leaf ⟨((2885, 9580, -20), (-8516,
    2555,
    -4588), (-4388, 1340, 8891)), 4, 2,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0139 : BasePool := (.node gPool8p94_pool94_part_0137
    gPool8p94_pool94_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0140 : BasePool := (.node gPool8p94_pool94_part_0136
    gPool8p94_pool94_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0141 : BasePool := (.node gPool8p94_pool94_part_0133
    gPool8p94_pool94_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0142 : BasePool := (.leaf ⟨((-3225, -7938, -5166), (630,
    -5625, 8250), (-9450,
    2334, 2313)), 0, 6, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0143 : BasePool := (.leaf ⟨((-5299, 332, -8480), (-2740,
    9395, 2080), (8032, 3424,
    -4885)), 2, 4, 13, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0144 : BasePool := (.node gPool8p94_pool94_part_0142
    gPool8p94_pool94_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0145 : BasePool := (.leaf ⟨((-7181, 608, 6940), (4960,
    7445,
    4480), (-4892, 6656,
    -5645)), 3, 4, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0146 : BasePool := (.leaf ⟨((-6955, -7160, 680), (1960,
    -2797, -9404), (6920, -6404,
    3347)), 3, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0147 : BasePool := (.node gPool8p94_pool94_part_0145
    gPool8p94_pool94_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0148 : BasePool := (.node gPool8p94_pool94_part_0144
    gPool8p94_pool94_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0149 : BasePool := (.leaf ⟨((-8525, 3788, 3616), (1100,
    -5459, 8312),
    (5120, 7480, 4235)), 3, 6, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0150 : BasePool := (.leaf ⟨((2125, -7120, -6700), (304,
    -6805, 7328), (-9772,
    -1760, -1229)), 4, 3, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0151 : BasePool := (.node gPool8p94_pool94_part_0149
    gPool8p94_pool94_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0152 : BasePool := (.leaf ⟨((2387, -7880, -5684), (40,
    -5845, 8120),
    (-9716, -1960, -1363)), 4, 2, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0153 : BasePool := (.leaf ⟨((6835, 5452, -4864), (-7220,
    6061, -3352),
    (1120, 5800, 8075)), 2, 5, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0154 : BasePool := (.node gPool8p94_pool94_part_0152
    gPool8p94_pool94_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0155 : BasePool := (.node gPool8p94_pool94_part_0151
    gPool8p94_pool94_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0156 : BasePool := (.node gPool8p94_pool94_part_0148
    gPool8p94_pool94_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0157 : BasePool := (.node gPool8p94_pool94_part_0141
    gPool8p94_pool94_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0158 : BasePool := (.leaf ⟨((8075, 4376,
    -3968), (-1880, 8275, 5300), (5600, -3532, 7501)), 2, 6, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0159 : BasePool := (.leaf ⟨((1267, 7844,
    -6080), (-5156, -4717, -7160), (-8480, 4040, 3445)), 3, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0160 : BasePool := (.node gPool8p94_pool94_part_0158
    gPool8p94_pool94_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0161 : BasePool := (.leaf ⟨((-685,
    -332, -9976), (1420, -9901, 232), (-9880, -1400, 725)), 3, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0162 : BasePool := (.leaf ⟨((-1595, -1732,
    9724), (7540, 6149, 2332), (-6380, 7700, 325)), 3, 5, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0163 : BasePool := (.node gPool8p94_pool94_part_0161
    gPool8p94_pool94_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0164 : BasePool := (.node gPool8p94_pool94_part_0160
    gPool8p94_pool94_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0165 : BasePool := (.leaf ⟨((6835,
    -6196, -3872), (7220, 4915, 4880), (-1120, -6128, 7829)), 3, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0166 : BasePool := (.leaf ⟨((-3445, 8320,
    4360), (-9376, -2765, -2132), (-568, -4820, 8749)), 4, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0167 : BasePool := (.node gPool8p94_pool94_part_0165
    gPool8p94_pool94_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0168 : BasePool := (.leaf ⟨((5555,
    -140, 8320), (-1268, -9901, 680), (8224, -1432, -5515)), 4, 4, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0169 : BasePool := (.leaf ⟨((2821, -1628,
    -9460), (-6380, -7685, -580), (-7172, 6196, -3205)), 2, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0170 : BasePool := (.node gPool8p94_pool94_part_0168
    gPool8p94_pool94_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0171 : BasePool := (.node gPool8p94_pool94_part_0167
    gPool8p94_pool94_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0172 : BasePool := (.node gPool8p94_pool94_part_0164
    gPool8p94_pool94_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0173 : BasePool := (.leaf ⟨((-4525, -8716, 1912), (2380,
    -3245, -9160), (8600, -3688, 3541)), 2, 5, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0174 : BasePool := (.leaf ⟨((5261, -2048, -8260), (3520,
    9365, -80), (7748, -2864, 5645)), 3, 4, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0175 : BasePool := (.node gPool8p94_pool94_part_0173
    gPool8p94_pool94_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0176 : BasePool := (.leaf ⟨((6157, 7424, -2660), (2176,
    -4843, -8480), (-7580, 4640, -4595)), 3, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0177 : BasePool := (.leaf ⟨((-9715, 1180, -2080), (-2204,
    -7795, 5872), (-928, 6160, 7829)), 3, 3, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0178 : BasePool := (.node gPool8p94_pool94_part_0176
    gPool8p94_pool94_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0179 : BasePool := (.node gPool8p94_pool94_part_0175
    gPool8p94_pool94_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0180 : BasePool := (.leaf ⟨((6917, 6460, 3244), (-7220,
    6395, 2660), (-356, -4180, 9083)), 4, 3,
    14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0181 : BasePool := (.leaf ⟨((5909, -6080, 5312), (-5312,
    -7885, -3116), (6080, -980, -7885)), 3, 2, 13,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0182 : BasePool := (.node gPool8p94_pool94_part_0180
    gPool8p94_pool94_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0183 : BasePool := (.leaf ⟨((5995, -4480, 6640), (1856,
    8845, 4292), (-7792, -1340, 6131)), 3, 3, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0184 : BasePool := (.leaf ⟨((-4499, 8540, 2632), (8932,
    4205, 1624), (280, 3080, -9515)), 3, 3, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0185 : BasePool := (.node gPool8p94_pool94_part_0183
    gPool8p94_pool94_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0186 : BasePool := (.node gPool8p94_pool94_part_0182
    gPool8p94_pool94_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0187 : BasePool := (.node gPool8p94_pool94_part_0179
    gPool8p94_pool94_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0188 : BasePool := (.node gPool8p94_pool94_part_0172
    gPool8p94_pool94_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0189 : BasePool := (.node gPool8p94_pool94_part_0157
    gPool8p94_pool94_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0190 : BasePool := (.leaf ⟨((7699, 6140, 1768), (6268,
    -7795, -224), (1240,
    1280, -9845)), 3, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0191 : BasePool := (.leaf ⟨((1067, 9400, -3256), (-280,
    -3245, -9460), (-9944,
    1100, -83)), 3, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0192 : BasePool := (.node gPool8p94_pool94_part_0190
    gPool8p94_pool94_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0193 : BasePool := (.leaf ⟨((-2285, -9724, 568), (4420,
    -1555, -8840), (8680,
    -1768, 4651)), 3, 5, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0194 : BasePool := (.leaf ⟨((8075, -4376, 3968), (1880,
    8275, 5300), (-5600, -3532,
    7501)), 3, 6, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0195 : BasePool := (.node gPool8p94_pool94_part_0193
    gPool8p94_pool94_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0196 : BasePool := (.node gPool8p94_pool94_part_0192
    gPool8p94_pool94_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0197 : BasePool := (.leaf ⟨((5485, -3256, 7708), (-3080,
    -9355, -1760),
    (7780, -1408, -6131)), 3, 6, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0198 : BasePool := (.leaf ⟨((-2803, -3620, 8896), (4060,
    -8845, -2320),
    (8704, 2960, 3947)), 4, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0199 : BasePool := (.node gPool8p94_pool94_part_0197
    gPool8p94_pool94_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0200 : BasePool := (.leaf ⟨((-725, 8744, 4808), (-8120,
    2285, -5380),
    (-5800, -4292, 6931)), 4, 6, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0201 : BasePool := (.leaf ⟨((-6853, 7004, 2020), (1004,
    3653, -9260),
    (-7220, -6140, -3205)), 2, 4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0202 : BasePool := (.node gPool8p94_pool94_part_0200
    gPool8p94_pool94_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0203 : BasePool := (.node gPool8p94_pool94_part_0199
    gPool8p94_pool94_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0204 : BasePool := (.node gPool8p94_pool94_part_0196
    gPool8p94_pool94_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0205 : BasePool := (.leaf ⟨((5555, -140, 8320),
    (7540, -4147, -5104), (3520, 9104, -2197)), 4, 6, 16, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0206 : BasePool := (.leaf ⟨((-6345, 5130, 5790), (162,
    7575, -6534), (-7734, -4050, -4887)), 0, 2, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0207 : BasePool := (.node gPool8p94_pool94_part_0205
    gPool8p94_pool94_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0208 : BasePool := (.leaf ⟨((-59, -8540, -5212),
    (3788, 4805, -7916), (9260, -2020, 3205)), 2, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0209 : BasePool := (.leaf ⟨((-3853, -9220, 496), (-5380,
    1805, -8240), (7504, -3440, -5653)), 2, 2, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0210 : BasePool := (.node gPool8p94_pool94_part_0208
    gPool8p94_pool94_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0211 : BasePool := (.node gPool8p94_pool94_part_0207
    gPool8p94_pool94_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0212 : BasePool := (.leaf ⟨((-5645, 8260, 80),
    (-7748, -5261, -3520), (-2864, -2048, 9365)), 2, 4, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0213 : BasePool := (.leaf ⟨((1165, 9472, -3004),
    (8480, 629, 5272), (5180, -3160, -7955)), 2, 5, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0214 : BasePool := (.node gPool8p94_pool94_part_0212
    gPool8p94_pool94_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0215 : BasePool := (.leaf ⟨((3245, -2380, 9160),
    (-1100, 9523, 2864), (-9400, -1936, 2827)), 2, 5, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0216 : BasePool := (.leaf ⟨((9715, 304, 2372), (-2320,
    3605, 9040), (-580, -9328, 3571)), 2, 5, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0217 : BasePool := (.node gPool8p94_pool94_part_0215
    gPool8p94_pool94_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0218 : BasePool := (.node gPool8p94_pool94_part_0214
    gPool8p94_pool94_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0219 : BasePool := (.node gPool8p94_pool94_part_0211
    gPool8p94_pool94_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0220 : BasePool := (.node gPool8p94_pool94_part_0204
    gPool8p94_pool94_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0221 : BasePool := (.leaf ⟨((-3245, -7736, -5452), (6520,
    -6005, 4640), (-6860, -2048, 6989)), 2, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0222 : BasePool := (.leaf ⟨((3307, 9440, -224), (-8800,
    2995, -3700), (-3424, 1420, 9293)), 3, 2, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0223 : BasePool := (.node gPool8p94_pool94_part_0221
    gPool8p94_pool94_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0224 : BasePool := (.leaf ⟨((-365, -7780, 6280), (-5284,
    5485, 6488), (-8488, -3080, -4309)), 3, 2, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0225 : BasePool := (.leaf ⟨((-493, 6460, -7624), (-9860,
    -1555, -680), (-1624, 7480, 6443)), 3, 2, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0226 : BasePool := (.node gPool8p94_pool94_part_0224
    gPool8p94_pool94_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0227 : BasePool := (.node gPool8p94_pool94_part_0223
    gPool8p94_pool94_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0228 : BasePool := (.leaf ⟨((3149, 9460, -832), (-9332,
    3245, 1576), (1760, 280, 9845)), 3, 3, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0229 : BasePool := (.leaf ⟨((2939, -7052, -6460), (3620,
    -5435, 7580), (-8852, -4564, 955)), 3, 4, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0230 : BasePool := (.node gPool8p94_pool94_part_0228
    gPool8p94_pool94_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0231 : BasePool := (.leaf ⟨((-2285, 9596, 1672), (5380,
    2675, -8000), (-8120, -928, -5771)), 3, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0232 : BasePool := (.leaf ⟨((2605, -8620, -4360), (4756,
    5075, -7192), (8408, -200, 5419)), 4, 2, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0233 : BasePool := (.node gPool8p94_pool94_part_0231
    gPool8p94_pool94_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0234 : BasePool := (.node gPool8p94_pool94_part_0230
    gPool8p94_pool94_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0235 : BasePool := (.node gPool8p94_pool94_part_0227
    gPool8p94_pool94_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0236 : BasePool := (.leaf ⟨((1595, 9820, 1060), (8236,
    -1915, 5348), (5452, 20, -8389)), 4,
    2, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0237 : BasePool := (.leaf ⟨((-245, 8120, 5840), (-4664,
    5075, -7252), (-8848, -2900, 3661)), 4, 2,
    24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0238 : BasePool := (.node gPool8p94_pool94_part_0236
    gPool8p94_pool94_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0239 : BasePool := (.leaf ⟨((3853, -2080, 8996), (-8320,
    3445, 4360), (-4004, -9160, -403)), 4,
    3, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0240 : BasePool := (.leaf ⟨((-9485, 2180, -2320), (892,
    8819, 4640), (3056, 4192, -8555)), 4, 4, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0241 : BasePool := (.node gPool8p94_pool94_part_0239
    gPool8p94_pool94_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0242 : BasePool := (.node gPool8p94_pool94_part_0238
    gPool8p94_pool94_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0243 : BasePool := (.leaf ⟨((-3661, -7052, -6080),
    (-8180,
    -685, 5720), (-4448, 7064,
    -5515)), 4, 4, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0244 : BasePool := (.leaf ⟨((-685, 9976, -332), (9880,
    725,
    1400), (1420, -232, -9901)),
    4, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0245 : BasePool := (.node gPool8p94_pool94_part_0243
    gPool8p94_pool94_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0246 : BasePool := (.leaf ⟨((1555, 5240, -8380), (9640,
    1067, 2456), (2180, -8456, -4883)),
    4, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0247 : BasePool := (.leaf ⟨((-3595, -4880, 7960), (-560,
    8627, 5036), (-9320, 1364, -3373)), 4, 5,
    3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0248 : BasePool := (.node gPool8p94_pool94_part_0246
    gPool8p94_pool94_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0249 : BasePool := (.node gPool8p94_pool94_part_0245
    gPool8p94_pool94_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0250 : BasePool := (.node gPool8p94_pool94_part_0242
    gPool8p94_pool94_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0251 : BasePool := (.node gPool8p94_pool94_part_0235
    gPool8p94_pool94_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0252 : BasePool := (.node gPool8p94_pool94_part_0220
    gPool8p94_pool94_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0253 : BasePool := (.node gPool8p94_pool94_part_0189
    gPool8p94_pool94_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0254 : BasePool := (.node gPool8p94_pool94_part_0126
    gPool8p94_pool94_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0255 : BasePool := (.leaf ⟨((-8845, 3760, -2780),
    (-2320, -8693, -4376), (-4060, -3224, 8557)), 4, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0256 : BasePool := (.leaf ⟨((8845, -4060, -2320),
    (3620, 2803, 8896), (-2960, -8704, 3947)), 4, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0257 : BasePool := (.node gPool8p94_pool94_part_0255
    gPool8p94_pool94_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0258 : BasePool := (.leaf ⟨((-4435, -8588,
    2584), (-7220, 1709, -6712), (5320, -4840, -6955)), 4, 6, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0259 : BasePool := (.leaf ⟨((4165, -7924,
    -4468), (6020, 6085, -5180), (6820, -532, 7301)), 4, 6, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0260 : BasePool := (.node gPool8p94_pool94_part_0258
    gPool8p94_pool94_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0261 : BasePool := (.node gPool8p94_pool94_part_0257
    gPool8p94_pool94_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0262 : BasePool := (.leaf ⟨((-5895, -6954, 4122), (-7710,
    3303, -5454), (2430, -6390, -7305)), 0, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0263 : BasePool := (.leaf ⟨((2059, 8488, 4880), (-5800,
    5075, -6380), (-7888, -1516, 5965)), 2, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0264 : BasePool := (.node gPool8p94_pool94_part_0262
    gPool8p94_pool94_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0265 : BasePool := (.leaf ⟨((1805, 5312, 8284), (640,
    8341,
    -5488), (-9820, 1520, 1165)), 2, 6, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0266 : BasePool := (.leaf ⟨((-1459, -6560, 7412), (2912,
    -7445, -6016), (9460, 1280, 2995)), 3, 3, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0267 : BasePool := (.node gPool8p94_pool94_part_0265
    gPool8p94_pool94_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0268 : BasePool := (.node gPool8p94_pool94_part_0264
    gPool8p94_pool94_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0269 : BasePool := (.node gPool8p94_pool94_part_0261
    gPool8p94_pool94_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0270 : BasePool := (.leaf ⟨((629, 7528, 6560), (5800,
    5075,
    -6380), (-8128, 4204, -4045)), 3, 4, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0271 : BasePool := (.leaf ⟨((-5075, 4664, 7252), (-8120,
    245, -5840), (-2900, -8848, 3661)), 3, 5, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0272 : BasePool := (.node gPool8p94_pool94_part_0270
    gPool8p94_pool94_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0273 : BasePool := (.leaf ⟨((2885, 5764, 7652), (8620,
    1925,
    -4700), (-4180, 7948, -4411)), 3, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0274 : BasePool := (.leaf ⟨((9715, -304, -2372), (2320,
    3605, 9040), (580, -9328, 3571)), 3, 5, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0275 : BasePool := (.node gPool8p94_pool94_part_0273
    gPool8p94_pool94_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0276 : BasePool := (.node gPool8p94_pool94_part_0272
    gPool8p94_pool94_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0277 : BasePool := (.leaf ⟨((-2605, -8084, -5288),
    (-8980,
    4045, -1760), (3560, 4288, -8309)), 4, 6, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0278 : BasePool := (.leaf ⟨((4885, -8032, -3424), (8480,
    5299, -332), (2080, -2740, 9395)), 4, 6, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0279 : BasePool := (.node gPool8p94_pool94_part_0277
    gPool8p94_pool94_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0280 : BasePool := (.leaf ⟨((955, -620, -9940), (9820,
    1723,
    836), (1660, -9836, 773)), 2, 6, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0281 : BasePool := (.leaf ⟨((3115, -8680, 3880), (7096,
    -595, -7028), (6328, 4940, 5971)), 3, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0282 : BasePool := (.node gPool8p94_pool94_part_0280
    gPool8p94_pool94_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0283 : BasePool := (.node gPool8p94_pool94_part_0279
    gPool8p94_pool94_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0284 : BasePool := (.node gPool8p94_pool94_part_0276
    gPool8p94_pool94_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0285 : BasePool := (.node gPool8p94_pool94_part_0269
    gPool8p94_pool94_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0286 : BasePool := (.leaf ⟨((-6733, 7340, -944), (-6740,
    -5555, 4880), (3056, 3920,
    8683)), 2, 2, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0287 : BasePool := (.leaf ⟨((-4619, -8600, 2192), (7192,
    -5075, -4756), (5200, -620,
    8525)), 2, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0288 : BasePool := (.node gPool8p94_pool94_part_0286
    gPool8p94_pool94_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0289 : BasePool := (.leaf ⟨((-2871, 4878, -8250), (522,
    8679, 4950), (9570, 990,
    -2745)), 0, 4, 14, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0290 : BasePool := (.leaf ⟨((-1363, -1960, -9716),
    (-8120,
    5845, -40), (5684, 7880,
    -2387)), 2, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0291 : BasePool := (.node gPool8p94_pool94_part_0289
    gPool8p94_pool94_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0292 : BasePool := (.node gPool8p94_pool94_part_0288
    gPool8p94_pool94_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0293 : BasePool := (.leaf ⟨((-725, 9976, -232), (1880,
    365,
    9820), (9800,
    668, -1901)), 2, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0294 : BasePool := (.leaf ⟨((5645, -4892, 6656), (-6940,
    -7181, 608), (4480, -4960,
    -7445)), 3, 6, 24, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0295 : BasePool := (.node gPool8p94_pool94_part_0293
    gPool8p94_pool94_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0296 : BasePool := (.leaf ⟨((5555, 1268, 8224), (-140,
    9901,
    -1432), (-8320, 680,
    5515)), 2, 5, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0297 : BasePool := (.leaf ⟨((-9515, -2072, -2296),
    (-3080,
    7021, 6428), (280, 6820,
    -7315)), 2, 5, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0298 : BasePool := (.node gPool8p94_pool94_part_0296
    gPool8p94_pool94_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0299 : BasePool := (.node gPool8p94_pool94_part_0295
    gPool8p94_pool94_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0300 : BasePool := (.node gPool8p94_pool94_part_0292
    gPool8p94_pool94_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0301 : BasePool := (.leaf ⟨((4595, -2960, 8380), (8848,
    2411,
    -4000), (-836, 9248, 3725)), 4, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0302 : BasePool := (.leaf ⟨((-755, 6800, 7300), (-1520,
    7157, -6824),
    (-9860, -1624, 493)), 3, 5, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0303 : BasePool := (.node gPool8p94_pool94_part_0301
    gPool8p94_pool94_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0304 : BasePool := (.leaf ⟨((5165, 1672, -8404), (-5720,
    7979,
    -1928), (6380, 5800, 5075)), 3, 5, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0305 : BasePool := (.leaf ⟨((1939, -5852, 7880), (2660,
    8045, 5320),
    (-9448, 1064, 3115)), 2, 4, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0306 : BasePool := (.node gPool8p94_pool94_part_0304
    gPool8p94_pool94_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0307 : BasePool := (.node gPool8p94_pool94_part_0303
    gPool8p94_pool94_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0308 : BasePool := (.leaf ⟨((-3461, 7748, -5300), (7340,
    5755, 3620), (5852, -2636, -7675)), 3, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0309 : BasePool := (.leaf ⟨((5701, 6860, 4532), (-5468,
    -955,
    8324), (6140, -7220, 3205)), 4, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0310 : BasePool := (.node gPool8p94_pool94_part_0308
    gPool8p94_pool94_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0311 : BasePool := (.leaf ⟨((-3595, 7120, -6040), (-3440,
    -7027, -6236), (-8680, -164, 4973)), 3, 5, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0312 : BasePool := (.leaf ⟨((2827, 1936, 9400), (2864,
    -9523,
    1100), (9160, 2380, -3245)), 1, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0313 : BasePool := (.node gPool8p94_pool94_part_0311
    gPool8p94_pool94_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0314 : BasePool := (.node gPool8p94_pool94_part_0310
    gPool8p94_pool94_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0315 : BasePool := (.node gPool8p94_pool94_part_0307
    gPool8p94_pool94_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0316 : BasePool := (.node gPool8p94_pool94_part_0300
    gPool8p94_pool94_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0317 : BasePool := (.node gPool8p94_pool94_part_0285
    gPool8p94_pool94_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0318 : BasePool := (.leaf ⟨((-5573, 4420, 7036), (1100,
    -8005, 5900), (8236, 4060, 3973)), 1, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0319 : BasePool := (.leaf ⟨((-6443,
    1624, 7480), (-7624, -493, -6460), (-680, -9860, 1555)), 1, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0320 : BasePool := (.node gPool8p94_pool94_part_0318
    gPool8p94_pool94_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0321 : BasePool := (.leaf ⟨((-5701,
    5468, 6140), (-6860, 955, -7220), (-4532, -8324, 3205)), 1, 4, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0322 : BasePool := (.leaf ⟨((3245, 8840,
    3380), (8008, -4469, 4000), (5044, 1408, -8525)), 1, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0323 : BasePool := (.node gPool8p94_pool94_part_0321
    gPool8p94_pool94_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0324 : BasePool := (.node gPool8p94_pool94_part_0320
    gPool8p94_pool94_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0325 : BasePool := (.leaf ⟨((-1331, -8492, -5120), (4180,
    -5165, 7480), (-8992, -1144, 4235)), 1, 4, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0326 : BasePool := (.leaf ⟨((563, 9716, -2320), (8716,
    -1613, -4640), (-4880, -1760, -8555)), 1, 4, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0327 : BasePool := (.node gPool8p94_pool94_part_0325
    gPool8p94_pool94_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0328 : BasePool := (.leaf ⟨((-59, -3788, -9260), (-8540,
    -4805, 2020), (-5212, 7916, -3205)), 1, 4, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0329 : BasePool := (.leaf ⟨((-2555, 9460, -2020), (9572,
    2171, -1940), (-1396, -2428, -9605)), 2, 1, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0330 : BasePool := (.node gPool8p94_pool94_part_0328
    gPool8p94_pool94_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0331 : BasePool := (.node gPool8p94_pool94_part_0327
    gPool8p94_pool94_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0332 : BasePool := (.node gPool8p94_pool94_part_0324
    gPool8p94_pool94_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0333 : BasePool := (.leaf ⟨((7163, 5684, 4060), (-1316,
    -4613, 8780), (6860, -6820, -2555)),
    2, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0334 : BasePool := (.leaf ⟨((-7315, -6820, 280), (6428,
    -7021, -3080), (2296, -2072, 9515)), 2, 1,
    14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0335 : BasePool := (.node gPool8p94_pool94_part_0333
    gPool8p94_pool94_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0336 : BasePool := (.leaf ⟨((8821, -680, -4672), (872,
    9965,
    196), (4640, -580, 8845)), 2, 2, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0337 : BasePool := (.leaf ⟨((4147, 8980, -1504), (6380,
    -4045, -6560), (-6496, 1760, -7403)), 2, 2, 23,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0338 : BasePool := (.node gPool8p94_pool94_part_0336
    gPool8p94_pool94_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0339 : BasePool := (.node gPool8p94_pool94_part_0335
    gPool8p94_pool94_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0340 : BasePool := (.leaf ⟨((-2299, 9332, -2780), (9020,
    965, -4220), (-3668, -3476,
    -8635)), 2, 4, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0341 : BasePool := (.leaf ⟨((-8581, 3308, 3940), (-4700,
    -1925, -8620), (-2092, -9244,
    3205)), 2, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0342 : BasePool := (.node gPool8p94_pool94_part_0340
    gPool8p94_pool94_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0343 : BasePool := (.leaf ⟨((-1459, 7412, -6560), (9460,
    2995, 1280), (2912, -6016,
    -7445)), 2, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0344 : BasePool := (.leaf ⟨((-6635, 5680, 4880), (-6128,
    -371, -7900), (-4304, -8228,
    3725)), 2, 4, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0345 : BasePool := (.node gPool8p94_pool94_part_0343
    gPool8p94_pool94_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0346 : BasePool := (.node gPool8p94_pool94_part_0342
    gPool8p94_pool94_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0347 : BasePool := (.node gPool8p94_pool94_part_0339
    gPool8p94_pool94_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0348 : BasePool := (.node gPool8p94_pool94_part_0332
    gPool8p94_pool94_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0349 : BasePool := (.leaf ⟨((9797, 196, -2020), (596,
    -9797, 1940), (-1940, -2020, -9605)), 3, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0350 : BasePool := (.leaf ⟨((9523, -1936, 2380), (2864,
    2827,
    -9160), (1100, 9400, 3245)), 3, 1, 16, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0351 : BasePool := (.node gPool8p94_pool94_part_0349
    gPool8p94_pool94_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0352 : BasePool := (.leaf ⟨((-6707, 6560, -3476), (4960,
    7445, 4480), (5524, 1280, -8243)), 3, 2, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0353 : BasePool := (.leaf ⟨((-1747, 9580, -2296), (-8660,
    -2605,
    -4280), (-4696, 1240, 8747)), 3, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0354 : BasePool := (.node gPool8p94_pool94_part_0352
    gPool8p94_pool94_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0355 : BasePool := (.node gPool8p94_pool94_part_0351
    gPool8p94_pool94_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0356 : BasePool := (.leaf ⟨((-499, -7868, -6160),
    (700, 6125, -7880), (9968, -824, 245)), 3, 4, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0357 : BasePool := (.leaf ⟨((-9997, 304, -260), (304,
    1547, -9880), (-260, -9880, -1555)), 4, 1, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0358 : BasePool := (.node gPool8p94_pool94_part_0356
    gPool8p94_pool94_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0359 : BasePool := (.leaf ⟨((-9787, 2020, 484), (1420,
    4805, 8660), (1516, 8540, -4987)), 4, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0360 : BasePool := (.leaf ⟨((-4045, 8980, -1760), (8084,
    2605,
    -5288), (-4288, -3560, -8309)), 4, 2, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0361 : BasePool := (.node gPool8p94_pool94_part_0359
    gPool8p94_pool94_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0362 : BasePool := (.node gPool8p94_pool94_part_0358
    gPool8p94_pool94_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0363 : BasePool := (.node gPool8p94_pool94_part_0355
    gPool8p94_pool94_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0364 : BasePool := (.leaf ⟨((1067, 9400,
    3256), (-280, -3245, 9460), (9944, -1100, -83)), 4, 2, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0365 : BasePool := (.leaf ⟨((6643, -6724, -3280),
    (-6724, -3443, -6560), (3280, 6560, -6805)), 4, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0366 : BasePool := (.node gPool8p94_pool94_part_0364
    gPool8p94_pool94_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0367 : BasePool := (.leaf ⟨((3605, 9328,
    304), (-9040, 3571, -2372), (-2320, 580, 9715)), 4, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0368 : BasePool := (.leaf ⟨((3563, 6416, 6800),
    (-2384, -6413, 7300), (9040, -4220, -755)), 1, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0369 : BasePool := (.node gPool8p94_pool94_part_0367
    gPool8p94_pool94_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0370 : BasePool := (.node gPool8p94_pool94_part_0366
    gPool8p94_pool94_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0371 : BasePool := (.leaf ⟨((-2555,
    -6860, -6820), (-7292, -3269, 6020), (-6356, 6508, -4165)), 2, 4, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0372 : BasePool := (.leaf ⟨((5893, 3476,
    7300), (7676, -5243, -3700), (2540, 7780, -5755)), 3, 4, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0373 : BasePool := (.node gPool8p94_pool94_part_0371
    gPool8p94_pool94_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0374 : BasePool := (.leaf ⟨((-3323,
    -1036, -9380), (-8764, 4027, 2660), (3500, 9100, -2245)), 3, 4, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0375 : BasePool := (.leaf ⟨((1805, 9820,
    640), (-8284, 1165, 5488), (5312, -1520, 8341)), 4, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0376 : BasePool := (.node gPool8p94_pool94_part_0374
    gPool8p94_pool94_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0377 : BasePool := (.node gPool8p94_pool94_part_0373
    gPool8p94_pool94_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0378 : BasePool := (.node gPool8p94_pool94_part_0370
    gPool8p94_pool94_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0379 : BasePool := (.node gPool8p94_pool94_part_0363
    gPool8p94_pool94_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0380 : BasePool := (.node gPool8p94_pool94_part_0348
    gPool8p94_pool94_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0381 : BasePool := (.node gPool8p94_pool94_part_0317
    gPool8p94_pool94_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0382 : BasePool := (.leaf ⟨((-685, 9880, 1420), (9976,
    725,
    -232), (-332, 1400, -9901)), 4,
    2, 22, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0383 : BasePool := (.leaf ⟨((3643, 4676, 8060), (6476,
    -7493, 1420), (6700, 4700, -5755)), 4, 4, 9,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0384 : BasePool := (.node gPool8p94_pool94_part_0382
    gPool8p94_pool94_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0385 : BasePool := (.leaf ⟨((5125, -6700, -5380), (1828,
    6971, -6940), (8396, 2572, 4795)), 4, 4,
    16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0386 : BasePool := (.leaf ⟨((1525, 6248, 7664), (-8600,
    -2989, 4148), (4880, -7220, 4915)), 4, 5, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0387 : BasePool := (.node gPool8p94_pool94_part_0385
    gPool8p94_pool94_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0388 : BasePool := (.node gPool8p94_pool94_part_0384
    gPool8p94_pool94_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0389 : BasePool := (.leaf ⟨((-2059, -1240, -9712), (9512,
    -2605, -1684), (-2320, -9580,
    1715)), 1, 2, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0390 : BasePool := (.leaf ⟨((-3115, 9448, 1064), (-7880,
    -1939, -5852), (-5320, -2660,
    8045)), 3, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0391 : BasePool := (.node gPool8p94_pool94_part_0389
    gPool8p94_pool94_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0392 : BasePool := (.leaf ⟨((187, -2380, 9716), (-1540,
    9595, 2380), (-9884, -1540,
    -187)), 4, 2, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0393 : BasePool := (.leaf ⟨((9589, 2248, 1760), (-760,
    7955,
    -6020), (-2752, 5636, 7795)),
    2, 4, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0394 : BasePool := (.node gPool8p94_pool94_part_0392
    gPool8p94_pool94_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0395 : BasePool := (.node gPool8p94_pool94_part_0391
    gPool8p94_pool94_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0396 : BasePool := (.node gPool8p94_pool94_part_0388
    gPool8p94_pool94_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0397 : BasePool := (.leaf ⟨((-5485, -3080, -7780), (6488,
    4309, -6280),
    (5284, -8488, -365)), 3, 1, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0398 : BasePool := (.leaf ⟨((-4843, -8576, -1760), (7424,
    -2957, -6020),
    (4640, -4220, 7795)), 4, 4, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0399 : BasePool := (.node gPool8p94_pool94_part_0397
    gPool8p94_pool94_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0400 : BasePool := (.leaf ⟨((-3335, -6670, 6670), (-7682,
    -2185,
    -6026), (5474, -7130, -4393)), 3, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0401 : BasePool := (.leaf ⟨((-3225, 7938, 5166), (-630,
    -5625,
    8250), (9450, 2334, 2313)), 0, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0402 : BasePool := (.node gPool8p94_pool94_part_0400
    gPool8p94_pool94_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0403 : BasePool := (.node gPool8p94_pool94_part_0399
    gPool8p94_pool94_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0404 : BasePool := (.leaf ⟨((-7911, 3930, -4698),
    (-5790, -2295, 7830), (1998, 8910, 4089)), 0, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0405 : BasePool := (.leaf ⟨((2885, -8620, -4180), (-5732,
    -5051, 6460), (-7676, 532, -6395)), 1, 1, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0406 : BasePool := (.node gPool8p94_pool94_part_0404
    gPool8p94_pool94_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0407 : BasePool := (.leaf ⟨((9205, -560, 3880), (-3568,
    -5299, 7700), (1624, -8468, -5075)), 1, 1, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0408 : BasePool := (.leaf ⟨((-4205, 4060, -8120), (8540,
    -1267, -5056), (-3080, -9056, -2933)), 1, 5, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0409 : BasePool := (.node gPool8p94_pool94_part_0407
    gPool8p94_pool94_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0410 : BasePool := (.node gPool8p94_pool94_part_0406
    gPool8p94_pool94_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0411 : BasePool := (.node gPool8p94_pool94_part_0403
    gPool8p94_pool94_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0412 : BasePool := (.node gPool8p94_pool94_part_0396
    gPool8p94_pool94_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0413 : BasePool := (.leaf ⟨((-755, -8912, -4484), (9040,
    1291, -4088), (4220, -4360, 7955)), 1, 6, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0414 : BasePool := (.leaf ⟨((5845, -4904, 6472), (-7480,
    -6355, 1940), (3160, -5972, -7379)), 1, 6, 20, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0415 : BasePool := (.node gPool8p94_pool94_part_0413
    gPool8p94_pool94_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0416 : BasePool := (.leaf ⟨((1555, 8380, -5240), (-2180,
    -4883, -8456), (-9640, 2456, 1067)), 1, 6, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0417 : BasePool := (.leaf ⟨((5677, 8236, 200), (-5036,
    3277,
    8000), (6520, -4640, 6005)), 2, 1, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0418 : BasePool := (.node gPool8p94_pool94_part_0416
    gPool8p94_pool94_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0419 : BasePool := (.node gPool8p94_pool94_part_0415
    gPool8p94_pool94_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0420 : BasePool := (.leaf ⟨((8845, -4640, -580), (4672,
    8821, 680), (196, -872, 9965)), 2, 1, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0421 : BasePool := (.leaf ⟨((6989, 6752, 2380), (4640,
    -6805, 5680), (5452, -2864, -7885)), 2, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0422 : BasePool := (.node gPool8p94_pool94_part_0420
    gPool8p94_pool94_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0423 : BasePool := (.leaf ⟨((2171, 1940, -9572), (2428,
    -9605, -1396), (-9460, -2020, -2555)), 2, 2, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0424 : BasePool := (.leaf ⟨((5771, 8120, 928), (-8072,
    5485,
    2204), (1280, -2020, 9715)), 2, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0425 : BasePool := (.node gPool8p94_pool94_part_0423
    gPool8p94_pool94_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0426 : BasePool := (.node gPool8p94_pool94_part_0422
    gPool8p94_pool94_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0427 : BasePool := (.node gPool8p94_pool94_part_0419
    gPool8p94_pool94_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0428 : BasePool := (.leaf ⟨((-725, 9880, 1400), (-3016,
    -1555, 9412), (9512, 260, 3091)), 2,
    2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0429 : BasePool := (.leaf ⟨((4987, -8180, -2884), (7300,
    5755, -3700), (4684, -260, 8837)), 2, 2, 22,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0430 : BasePool := (.node gPool8p94_pool94_part_0428
    gPool8p94_pool94_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0431 : BasePool := (.leaf ⟨((5893, 7300, 3476), (-2540,
    5755, -7780), (-7676, 3700, 5243)), 2, 3, 9,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0432 : BasePool := (.leaf ⟨((1939, 2980, -9352), (-548,
    -9485, -3136), (-9800, 1120, -1675)), 2, 3, 18,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0433 : BasePool := (.node gPool8p94_pool94_part_0431
    gPool8p94_pool94_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0434 : BasePool := (.node gPool8p94_pool94_part_0430
    gPool8p94_pool94_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0435 : BasePool := (.leaf ⟨((5845, -4904, -6472), (-7480,
    -6355, -1940), (-3160, 5972,
    -7379)), 2, 5, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0436 : BasePool := (.leaf ⟨((9205, 40, 3920), (40, 10003,
    -196), (-3920, 196, 9203)), 2,
    5, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0437 : BasePool := (.node gPool8p94_pool94_part_0435
    gPool8p94_pool94_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0438 : BasePool := (.leaf ⟨((571, -9820, 1828), (2828,
    1915,
    9404), (-9580, -20, 2885)), 3,
    2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0439 : BasePool := (.leaf ⟨((-5419, 4360, -7192), (-8408,
    -2605, 4756), (200, 8620, 5075)), 3, 2, 11,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0440 : BasePool := (.node gPool8p94_pool94_part_0438
    gPool8p94_pool94_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0441 : BasePool := (.node gPool8p94_pool94_part_0437
    gPool8p94_pool94_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0442 : BasePool := (.node gPool8p94_pool94_part_0434
    gPool8p94_pool94_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0443 : BasePool := (.node gPool8p94_pool94_part_0427
    gPool8p94_pool94_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0444 : BasePool := (.node gPool8p94_pool94_part_0412
    gPool8p94_pool94_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0445 : BasePool := (.leaf ⟨((7315, -2020, 6520), (-4316,
    6035, 6712),
    (-5288, -7720, 3541)), 3, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0446 : BasePool := (.leaf ⟨((2803, -4060, 8704), (-3620,
    -8845, -2960),
    (8896, -2320, -3947)), 3, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0447 : BasePool := (.node gPool8p94_pool94_part_0445
    gPool8p94_pool94_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0448 : BasePool := (.leaf ⟨((3725, 8380, -4000), (-8644,
    1555,
    -4792), (-3392, 5240, 7819)), 3, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0449 : BasePool := (.leaf ⟨((4525, 7064, 5452), (8120,
    -725,
    -5800),
    (-3700, 7048, -6061)), 3, 5, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0450 : BasePool := (.node gPool8p94_pool94_part_0448
    gPool8p94_pool94_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0451 : BasePool := (.node gPool8p94_pool94_part_0447
    gPool8p94_pool94_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0452 : BasePool := (.leaf ⟨((5755, -3700, 7300), (7780,
    5243,
    -3476), (-2540, 7676, 5893)), 3, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0453 : BasePool := (.leaf ⟨((5165, 8404, -1672), (-6380,
    5075,
    5800), (5720, -1928, 7979)), 3, 6, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0454 : BasePool := (.node gPool8p94_pool94_part_0452
    gPool8p94_pool94_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0455 : BasePool := (.leaf ⟨((-5645, 8240, 580), (80, 757,
    -9976), (-8260, -5624, -493)), 3, 6, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0456 : BasePool := (.leaf ⟨((4045, 8084, 4288), (8980,
    -2605,
    -3560), (-1760, 5288, -8309)), 3, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0457 : BasePool := (.node gPool8p94_pool94_part_0455
    gPool8p94_pool94_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0458 : BasePool := (.node gPool8p94_pool94_part_0454
    gPool8p94_pool94_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0459 : BasePool := (.node gPool8p94_pool94_part_0451
    gPool8p94_pool94_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0460 : BasePool := (.leaf ⟨((-4843, 2176,
    -8480), (7424, 6157, -2660), (4640, -7580, -4595)), 4, 1, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0461 : BasePool := (.leaf ⟨((-755, 4220,
    -9040), (-4484, 7955, 4088), (8912, 4360, 1291)), 4, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0462 : BasePool := (.node gPool8p94_pool94_part_0460
    gPool8p94_pool94_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0463 : BasePool := (.leaf ⟨((7301, -5180,
    4468), (-532, 6085, 7924), (-6820, -6020, 4165)), 4, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0464 : BasePool := (.leaf ⟨((5125, -8380, -1900),
    (2036, -965, 9748), (-8348, -5380, 1211)), 4, 2, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0465 : BasePool := (.node gPool8p94_pool94_part_0463
    gPool8p94_pool94_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0466 : BasePool := (.node gPool8p94_pool94_part_0462
    gPool8p94_pool94_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0467 : BasePool := (.leaf ⟨((-2125,
    5620, -8000), (-1676, -8275, -5368), (-9632, 200, 2699)), 4, 2, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0468 : BasePool := (.leaf ⟨((9211, -3700,
    -1252), (3748, 9275, 164), (1100, -620, 9925)), 4, 2, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0469 : BasePool := (.node gPool8p94_pool94_part_0467
    gPool8p94_pool94_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0470 : BasePool := (.leaf ⟨((-1229, -6700,
    7328), (9772, -2125, -304), (1760, 7120, 6805)), 4, 2, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0471 : BasePool := (.leaf ⟨((-6779, 4220, -6028),
    (7028, 1285, -7004), (-2180, -8980, -3835)), 4, 3, 4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0472 : BasePool := (.node gPool8p94_pool94_part_0470
    gPool8p94_pool94_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0473 : BasePool := (.node gPool8p94_pool94_part_0469
    gPool8p94_pool94_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0474 : BasePool := (.node gPool8p94_pool94_part_0466
    gPool8p94_pool94_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0475 : BasePool := (.node gPool8p94_pool94_part_0459
    gPool8p94_pool94_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0476 : BasePool := (.leaf ⟨((8555, 928, 5104), (-1760,
    9779,
    1172), (-4880, -1900, 8525)), 4, 5, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0477 : BasePool := (.leaf ⟨((1675, -9352, -3136), (9800,
    1939, -548), (1120, -2980, 9485)), 4, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0478 : BasePool := (.node gPool8p94_pool94_part_0476
    gPool8p94_pool94_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0479 : BasePool := (.leaf ⟨((-365, 6728, -7396), (6520,
    5771, 4928), (7580, -4640, -4595)), 4, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0480 : BasePool := (.leaf ⟨((-725, -8968, 4376), (5800,
    -3949, -7132), (8120, 2020, 5485)), 4, 5, 16, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0481 : BasePool := (.node gPool8p94_pool94_part_0479
    gPool8p94_pool94_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0482 : BasePool := (.node gPool8p94_pool94_part_0478
    gPool8p94_pool94_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0483 : BasePool := (.leaf ⟨((6955, 6920, -1960), (680,
    -3347, -9404), (-7160, 6404, -2797)), 4, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0484 : BasePool := (.leaf ⟨((6355, -7720, -340), (-6040,
    -5237, 6016), (-4820, -3616, -7987)), 4, 6, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0485 : BasePool := (.node gPool8p94_pool94_part_0483
    gPool8p94_pool94_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0486 : BasePool := (.leaf ⟨((7315, 6520, 2020), (5288,
    -3541, -7720), (-4316, 6712, -6035)), 1, 1, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0487 : BasePool := (.leaf ⟨((-3853, 8320, -4004), (-2080,
    3445, 9160), (8996, 4360, 403)), 4, 2, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0488 : BasePool := (.node gPool8p94_pool94_part_0486
    gPool8p94_pool94_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0489 : BasePool := (.node gPool8p94_pool94_part_0485
    gPool8p94_pool94_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0490 : BasePool := (.node gPool8p94_pool94_part_0482
    gPool8p94_pool94_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0491 : BasePool := (.leaf ⟨((571, 6740, -7372), (-9628,
    -1595, -2204), (-2660, 7220, 6395)),
    4, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0492 : BasePool := (.leaf ⟨((-6395, -6460, -4180),
    (-6460,
    1555, 7480), (-4180, 7480, -5165)), 4,
    0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0493 : BasePool := (.node gPool8p94_pool94_part_0491
    gPool8p94_pool94_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0494 : BasePool := (.leaf ⟨((595, 7096, -7028), (-8680,
    -3115, -3880), (-4940, 6328, 5971)), 1,
    6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0495 : BasePool := (.leaf ⟨((-2317, 6944, 6820), (-6944,
    3733, -6160), (-6820, -6160, 3955)), 2, 1,
    8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0496 : BasePool := (.node gPool8p94_pool94_part_0494
    gPool8p94_pool94_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0497 : BasePool := (.node gPool8p94_pool94_part_0493
    gPool8p94_pool94_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0498 : BasePool := (.leaf ⟨((9797, -2020, 196), (-1940,
    -9605, -2020), (596, 1940,
    -9797)), 2, 2, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0499 : BasePool := (.leaf ⟨((1235, 980, 9880), (-9836,
    -1235, 1352), (1352, -9880, 811)),
    2, 2, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0500 : BasePool := (.node gPool8p94_pool94_part_0498
    gPool8p94_pool94_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0501 : BasePool := (.leaf ⟨((-245, 2000, 9800), (6160,
    -7693, 1724), (7880, 6076, -1043)),
    4, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0502 : BasePool := (.leaf ⟨((365, -2456, -9692), (9320,
    3595, -560), (3620, -9008, 2419)), 4, 6,
    20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0503 : BasePool := (.node gPool8p94_pool94_part_0501
    gPool8p94_pool94_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0504 : BasePool := (.node gPool8p94_pool94_part_0500
    gPool8p94_pool94_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0505 : BasePool := (.node gPool8p94_pool94_part_0497
    gPool8p94_pool94_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0506 : BasePool := (.node gPool8p94_pool94_part_0490
    gPool8p94_pool94_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0507 : BasePool := (.node gPool8p94_pool94_part_0475
    gPool8p94_pool94_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0508 : BasePool := (.node gPool8p94_pool94_part_0444
    gPool8p94_pool94_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0509 : BasePool := (.node gPool8p94_pool94_part_0381
    gPool8p94_pool94_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p94_pool94_part_0510 : BasePool := (.node gPool8p94_pool94_part_0254
    gPool8p94_pool94_part_0509)

/-- Generated certificate root. -/
noncomputable def pool94 : BasePool := gPool8p94_pool94_part_0510

theorem pool94_ok : poolValid 23 29 dirs23 dirs29 pool94 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
