/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p63 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool63` for the quad geo pool8p63 case. -/
noncomputable abbrev gPool8p63_pool63_part_0000 : BasePool := (.leaf ⟨((2363, -2780, 9316), (-340,
    -9605, -2780), (9716, 340, -2363)), 4, 3, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0001 : BasePool := (.leaf ⟨((109, -9820, -1912), (7588,
    -1165,
    6416), (-6520, -1520, 7435)), 4, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0002 : BasePool := (.node gPool8p63_pool63_part_0000
    gPool8p63_pool63_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0003 : BasePool := (.leaf ⟨((2299, 9020, 3668), (-9332,
    965,
    3476), (2780, -4220, 8635)), 4, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0004 : BasePool := (.leaf ⟨((5203, 6860, 5096), (-6860,
    -205, 7280),
    (5096, -7280, 4597)), 4, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0005 : BasePool := (.node gPool8p63_pool63_part_0003
    gPool8p63_pool63_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0006 : BasePool := (.node gPool8p63_pool63_part_0002
    gPool8p63_pool63_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0007 : BasePool := (.leaf ⟨((-3949, 5800, 7132), (-8968,
    -725, -4376), (-2020, -8120, 5485)), 4, 3, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0008 : BasePool := (.leaf ⟨((5203, 5096, 6860), (-5096,
    -4597,
    7280), (6860, -7280, 205)), 4, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0009 : BasePool := (.node gPool8p63_pool63_part_0007
    gPool8p63_pool63_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0010 : BasePool := (.leaf ⟨((-7379, 5972, -3160), (1940,
    6355,
    7480), (6472, 4904, -5845)), 4, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0011 : BasePool := (.leaf ⟨((-8909, 812, -4480), (-3500,
    5075, 7880),
    (2912, 8584, -4235)), 4, 4, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0012 : BasePool := (.node gPool8p63_pool63_part_0010
    gPool8p63_pool63_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0013 : BasePool := (.node gPool8p63_pool63_part_0009
    gPool8p63_pool63_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0014 : BasePool := (.node gPool8p63_pool63_part_0006
    gPool8p63_pool63_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0015 : BasePool := (.leaf ⟨((4915, 4880, 7220), (6128,
    -7829, 1120), (6196, 3872, -6835)), 4, 4, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0016 : BasePool := (.leaf ⟨((-7675, -5300, -3620),
    (-5852,
    3461, 7340), (-2636, 7748, -5755)), 4, 4, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0017 : BasePool := (.node gPool8p63_pool63_part_0015
    gPool8p63_pool63_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0018 : BasePool := (.leaf ⟨((883, 956, 9920), (8644,
    4883, -1240), (-4960, 8680, -395)), 4, 4, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0019 : BasePool := (.leaf ⟨((-9485, 548, -3136), (-2980,
    1939,
    9352), (1120, 9800, -1675)), 4, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0020 : BasePool := (.node gPool8p63_pool63_part_0018
    gPool8p63_pool63_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0021 : BasePool := (.node gPool8p63_pool63_part_0017
    gPool8p63_pool63_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0022 : BasePool := (.leaf ⟨((-3245, 5900, 7400),
    (-6860, 3923, -6136), (-6520, -7064, 2773)), 4, 5, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0023 : BasePool := (.leaf ⟨((8845, 32, 4676), (-4640,
    1301, 8768), (-580, -9920, 1165)), 4, 5, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0024 : BasePool := (.node gPool8p63_pool63_part_0022
    gPool8p63_pool63_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0025 : BasePool := (.leaf ⟨((595, 2312, 9716), (4760,
    8491, -2312), (-8780, 4760, -595)), 4, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0026 : BasePool := (.leaf ⟨((4085, 304, -9128), (4880,
    -8525,
    1900), (-7720, -5228, -3629)), 4, 5, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0027 : BasePool := (.node gPool8p63_pool63_part_0025
    gPool8p63_pool63_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0028 : BasePool := (.node gPool8p63_pool63_part_0024
    gPool8p63_pool63_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0029 : BasePool := (.node gPool8p63_pool63_part_0021
    gPool8p63_pool63_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0030 : BasePool := (.node gPool8p63_pool63_part_0014
    gPool8p63_pool63_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0031 : BasePool := (.leaf ⟨((-1805,
    3440, -9220), (8240, 5653, 496), (5380, -7504, -3853)), 4, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0032 : BasePool := (.leaf ⟨((-3955, -836,
    -9152), (9020, 1555, -4040), (1760, -9848, 139)), 4, 6, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0033 : BasePool := (.node gPool8p63_pool63_part_0031
    gPool8p63_pool63_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0034 : BasePool := (.leaf ⟨((-2995, 2320,
    -9260), (6800, -6293, -3776), (-6700, -7424, 307)), 4, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0035 : BasePool := (.leaf ⟨((-7315, 3868,
    -5624), (-2020, -9101, -3632), (-6520, -1520, 7435)), 4, 6, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0036 : BasePool := (.node gPool8p63_pool63_part_0034
    gPool8p63_pool63_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0037 : BasePool := (.node gPool8p63_pool63_part_0033
    gPool8p63_pool63_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0038 : BasePool := (.leaf ⟨((8275, -3532, 4376), (-5300,
    -7501, 3968), (1880, -5600, -8075)), 4, 6, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0039 : BasePool := (.leaf ⟨((-4393, 5474, -7130), (6670,
    -3335, -6670), (-6026, -7682, -2185)), 2, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0040 : BasePool := (.node gPool8p63_pool63_part_0038
    gPool8p63_pool63_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0041 : BasePool := (.leaf ⟨((1081, -1058, 9890), (-5842,
    -8119, -230), (8050, -5750, -1495)), 2, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0042 : BasePool := (.leaf ⟨((-2059, -7888, 5800), (-2320,
    -5365, -8120), (9512, -3016, -725)), 2, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0043 : BasePool := (.node gPool8p63_pool63_part_0041
    gPool8p63_pool63_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0044 : BasePool := (.node gPool8p63_pool63_part_0040
    gPool8p63_pool63_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0045 : BasePool := (.node gPool8p63_pool63_part_0037
    gPool8p63_pool63_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0046 : BasePool := (.leaf ⟨((7795, -4220, 4640), (-5020,
    -8635, 580), (3760, -2780, -8845)),
    2, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0047 : BasePool := (.leaf ⟨((-2005, -6040, 7720), (-7960,
    -3595, -4880), (5720, -7120, -4085)), 2,
    0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0048 : BasePool := (.node gPool8p63_pool63_part_0046
    gPool8p63_pool63_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0049 : BasePool := (.leaf ⟨((-4311, -2010, 8802), (7710,
    -5895, 2430), (4698, 7830, 4089)), 0,
    2, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0050 : BasePool := (.leaf ⟨((5075, -4756, 7192), (-6380,
    -7685, -580), (5800, -4292, -6931)), 2, 5, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0051 : BasePool := (.node gPool8p63_pool63_part_0049
    gPool8p63_pool63_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0052 : BasePool := (.node gPool8p63_pool63_part_0048
    gPool8p63_pool63_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0053 : BasePool := (.leaf ⟨((-8845, -3620, -2960), (-580,
    -5435, 8380), (-4640, 7580, 4595)),
    4, 0, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0054 : BasePool := (.leaf ⟨((-153, -1770, 9846), (-6654,
    -7335, -1422), (7470, -6570, -1065)), 0,
    2, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0055 : BasePool := (.node gPool8p63_pool63_part_0053
    gPool8p63_pool63_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0056 : BasePool := (.leaf ⟨((8315, -1420, -5380), (5116,
    5755, 6388), (2188, -8060, 5509)), 1,
    2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0057 : BasePool := (.leaf ⟨((-7315, -280, -6820), (2296,
    -9515, -2072), (-6428, -3080, 7021)), 1, 2,
    13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0058 : BasePool := (.node gPool8p63_pool63_part_0056
    gPool8p63_pool63_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0059 : BasePool := (.node gPool8p63_pool63_part_0055
    gPool8p63_pool63_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0060 : BasePool := (.node gPool8p63_pool63_part_0052
    gPool8p63_pool63_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0061 : BasePool := (.node gPool8p63_pool63_part_0045
    gPool8p63_pool63_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0062 : BasePool := (.node gPool8p63_pool63_part_0030
    gPool8p63_pool63_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0063 : BasePool := (.leaf ⟨((-4525, -2380, 8600), (8716,
    -3245,
    3688), (1912, 9160, 3541)), 1, 2, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0064 : BasePool := (.leaf ⟨((-109, -6520, -7588), (-1912,
    -7435,
    6416), (-9820, 1520, -1165)), 1, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0065 : BasePool := (.node gPool8p63_pool63_part_0063
    gPool8p63_pool63_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0066 : BasePool := (.leaf ⟨((7955, -580, -6040), (956,
    -9715,
    2192), (-5992, -2320, -7669)), 1, 3, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0067 : BasePool := (.leaf ⟨((-6635, 5680, -4880), (-6128,
    -371,
    7900), (4304, 8228, 3725)), 1, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0068 : BasePool := (.node gPool8p63_pool63_part_0066
    gPool8p63_pool63_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0069 : BasePool := (.node gPool8p63_pool63_part_0065
    gPool8p63_pool63_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0070 : BasePool := (.leaf ⟨((-5435, -3620, -7580),
    (7052, 2939, -6460), (4564, -8852, 955)), 1, 4, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0071 : BasePool := (.leaf ⟨((-4235, 7480, -5120), (-8312,
    -5459, -1100), (-3616, 3788, 8525)), 1, 4, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0072 : BasePool := (.node gPool8p63_pool63_part_0070
    gPool8p63_pool63_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0073 : BasePool := (.leaf ⟨((-8147, -5804, -200),
    (-1004, 1747, -9800), (5720, -7960, -2005)), 1, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0074 : BasePool := (.leaf ⟨((6835, 1120, -7220),
    (-3872, -7829, -4880), (-6196, 6128, -4915)), 1, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0075 : BasePool := (.node gPool8p63_pool63_part_0073
    gPool8p63_pool63_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0076 : BasePool := (.node gPool8p63_pool63_part_0072
    gPool8p63_pool63_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0077 : BasePool := (.node gPool8p63_pool63_part_0069
    gPool8p63_pool63_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0078 : BasePool := (.leaf ⟨((-7795, -6160, -1180), (3760,
    -3083, -8744), (5020, -7256, 4717)), 1, 5, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0079 : BasePool := (.leaf ⟨((6355, -6380, -4360), (-7724,
    -5075, -3832), (232, 5800, -8149)), 2, 2, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0080 : BasePool := (.node gPool8p63_pool63_part_0078
    gPool8p63_pool63_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0081 : BasePool := (.leaf ⟨((-4843, 4640, -7424), (8480,
    4595, -2660), (2176, -7580, -6157)), 2, 2, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0082 : BasePool := (.leaf ⟨((-2285, 4420, -8680), (9724,
    1555, -1768), (568, -8840, -4651)), 2, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0083 : BasePool := (.node gPool8p63_pool63_part_0081
    gPool8p63_pool63_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0084 : BasePool := (.node gPool8p63_pool63_part_0080
    gPool8p63_pool63_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0085 : BasePool := (.leaf ⟨((3461, 7340, -5852), (7748,
    -5755, -2636), (-5300, -3620, -7675)), 2,
    2, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0086 : BasePool := (.leaf ⟨((-6899, 1060, -7168), (7132,
    -755, -6976), (-1280, -9920, -235)), 2, 3,
    5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0087 : BasePool := (.node gPool8p63_pool63_part_0085
    gPool8p63_pool63_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0088 : BasePool := (.leaf ⟨((1747, -8660, -4696), (-9580,
    -2605, 1240), (-2296, 4280, -8747)), 2,
    3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0089 : BasePool := (.leaf ⟨((1165, 3280, 9380), (-944,
    -9365, 3392), (9892, -1280, -781)), 2, 3, 13,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0090 : BasePool := (.node gPool8p63_pool63_part_0088
    gPool8p63_pool63_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0091 : BasePool := (.node gPool8p63_pool63_part_0087
    gPool8p63_pool63_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0092 : BasePool := (.node gPool8p63_pool63_part_0084
    gPool8p63_pool63_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0093 : BasePool := (.node gPool8p63_pool63_part_0077
    gPool8p63_pool63_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0094 : BasePool := (.leaf ⟨((3731, -9160, -1508), (9208,
    3445, 1856),
    (-1180, -2080, 9715)), 2, 3, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0095 : BasePool := (.leaf ⟨((-6587, -5684, 4940), (-6916,
    7163, -980),
    (-2980, -4060, -8645)), 2, 4, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0096 : BasePool := (.node gPool8p63_pool63_part_0094
    gPool8p63_pool63_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0097 : BasePool := (.leaf ⟨((2773, 6136, 7400), (-7064,
    -3923,
    5900), (6520, -6860, 3245)), 2, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0098 : BasePool := (.leaf ⟨((5677, -5036, -6520), (-8236,
    -3277,
    -4640), (200, 8000, -6005)), 2, 4, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0099 : BasePool := (.node gPool8p63_pool63_part_0097
    gPool8p63_pool63_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0100 : BasePool := (.node gPool8p63_pool63_part_0096
    gPool8p63_pool63_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0101 : BasePool := (.leaf ⟨((2995, -6800, -6700),
    (8240, 5387, -1784), (4820, -4984, 7213)), 2, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0102 : BasePool := (.leaf ⟨((1805, -3364, -9248),
    (-2780, 8845, -3760), (9440, 3248, 661)), 2, 6, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0103 : BasePool := (.node gPool8p63_pool63_part_0101
    gPool8p63_pool63_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0104 : BasePool := (.leaf ⟨((9325, -1352, -3364),
    (-200, -9461, 3248), (-3620, -2960, -8845)), 2, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0105 : BasePool := (.leaf ⟨((4147, -5104, -7540),
    (9104, 2197, 3520), (-140, -8320, 5555)), 4, 1, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0106 : BasePool := (.node gPool8p63_pool63_part_0104
    gPool8p63_pool63_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0107 : BasePool := (.node gPool8p63_pool63_part_0103
    gPool8p63_pool63_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0108 : BasePool := (.node gPool8p63_pool63_part_0100
    gPool8p63_pool63_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0109 : BasePool := (.leaf ⟨((6931, 7160, -892), (7192,
    -6955, 56), (-580, -680, -9965)), 4, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0110 : BasePool := (.leaf ⟨((4411,
    -4540, 7748), (52, 8645, 5036), (-8980, -2180, 3835)), 4, 2, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0111 : BasePool := (.node gPool8p63_pool63_part_0109
    gPool8p63_pool63_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0112 : BasePool := (.leaf ⟨((-9709,
    700, -2312), (1412, -6125, -7784), (-1960, -7880, 5845)), 4, 2, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0113 : BasePool := (.leaf ⟨((1133,
    -2780, 9544), (-9820, -1805, 640), (1544, -9440, -2933)), 4, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0114 : BasePool := (.node gPool8p63_pool63_part_0112
    gPool8p63_pool63_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0115 : BasePool := (.node gPool8p63_pool63_part_0111
    gPool8p63_pool63_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0116 : BasePool := (.leaf ⟨((2509, 7280, -6388), (7888,
    -5365, -3016), (-5620, -4280, -7085)), 4, 2, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0117 : BasePool := (.leaf ⟨((-3245, 8180, 4760), (-8756,
    -685, -4792), (-3592, -5720, 7381)), 4, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0118 : BasePool := (.node gPool8p63_pool63_part_0116
    gPool8p63_pool63_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0119 : BasePool := (.leaf ⟨((-1595, -580, 9860), (-8236,
    -5435, -1652), (5452, -8380, 389)), 4, 3, 18,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0120 : BasePool := (.leaf ⟨((-725, 4376, -8968), (8120,
    5485, 2020), (5800, -7132, -3949)), 4, 6, 9,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0121 : BasePool := (.node gPool8p63_pool63_part_0119
    gPool8p63_pool63_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0122 : BasePool := (.node gPool8p63_pool63_part_0118
    gPool8p63_pool63_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0123 : BasePool := (.node gPool8p63_pool63_part_0115
    gPool8p63_pool63_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0124 : BasePool := (.node gPool8p63_pool63_part_0108
    gPool8p63_pool63_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0125 : BasePool := (.node gPool8p63_pool63_part_0093
    gPool8p63_pool63_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0126 : BasePool := (.node gPool8p63_pool63_part_0062
    gPool8p63_pool63_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0127 : BasePool := (.leaf ⟨((8631, -5058, 150), (-4842,
    -8169, 3150), (-1470, -2790, -9495)), 0, 4, 23, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0128 : BasePool := (.leaf ⟨((8339, -4060, 3752), (-5348,
    -4205, 7336), (-1400, -8120, -5675)), 1, 2, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0129 : BasePool := (.node gPool8p63_pool63_part_0127
    gPool8p63_pool63_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0130 : BasePool := (.leaf ⟨((-6413, 7300, -2384),
    (4220, 755, -9040), (-6416, -6800, -3563)), 1, 2, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0131 : BasePool := (.leaf ⟨((-2885, -9580, 20),
    (-1828, 571, 9820), (-9404, 2828, -1915)), 4, 1, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0132 : BasePool := (.node gPool8p63_pool63_part_0130
    gPool8p63_pool63_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0133 : BasePool := (.node gPool8p63_pool63_part_0129
    gPool8p63_pool63_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0134 : BasePool := (.leaf ⟨((-6989,
    -5452, 4640), (-6860, 3245, -6520), (2048, -7736, -6005)), 4, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0135 : BasePool := (.leaf ⟨((-4025,
    -1334, 9062), (5750, 7337, 3634), (-7130, 6670, -2185)), 2, 6, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0136 : BasePool := (.node gPool8p63_pool63_part_0134
    gPool8p63_pool63_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0137 : BasePool := (.leaf ⟨((1421,
    -2320, -9628), (928, 9715, -2204), (9860, -580, 1595)), 1, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0138 : BasePool := (.leaf ⟨((-9965, 680,
    -580), (-680, -1555, 9860), (580, 9860, 1595)), 4, 0, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0139 : BasePool := (.node gPool8p63_pool63_part_0137
    gPool8p63_pool63_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0140 : BasePool := (.node gPool8p63_pool63_part_0136
    gPool8p63_pool63_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0141 : BasePool := (.node gPool8p63_pool63_part_0133
    gPool8p63_pool63_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0142 : BasePool := (.leaf ⟨((-1595, -6740, 7220), (-9628,
    -571, -2660), (2204, -7372, -6395)), 2, 4, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0143 : BasePool := (.leaf ⟨((-1595, -2204, -9628), (-580,
    -9715, 2320), (-9860, 928, 1421)), 2, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0144 : BasePool := (.node gPool8p63_pool63_part_0142
    gPool8p63_pool63_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0145 : BasePool := (.leaf ⟨((-3289, 9430, 598), (5750,
    1495,
    8050), (7498, 2990, -5911)), 4, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0146 : BasePool := (.leaf ⟨((-205,
    -7280, -6860), (1120, -6835, 7220), (-9940, -620, 955)), 4, 0, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0147 : BasePool := (.node gPool8p63_pool63_part_0145
    gPool8p63_pool63_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0148 : BasePool := (.node gPool8p63_pool63_part_0144
    gPool8p63_pool63_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0149 : BasePool := (.leaf ⟨((9705, 2430, 90), (-2358,
    9495,
    -2094), (-594, 2010, 9783)), 0, 2, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0150 : BasePool := (.leaf ⟨((3255,
    8550, -4050), (-1890, -3609, -9138), (-9270, 3738, 441)), 0, 6, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0151 : BasePool := (.node gPool8p63_pool63_part_0149
    gPool8p63_pool63_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0152 : BasePool := (.leaf ⟨((2605, -9428, 2104), (-2540,
    -2771, -9272), (9320, 1880, -3115)), 1, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0153 : BasePool := (.leaf ⟨((1555, 9412, -3016), (-260,
    3091, 9512), (9880, -1400, 725)), 2, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0154 : BasePool := (.node gPool8p63_pool63_part_0152
    gPool8p63_pool63_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0155 : BasePool := (.node gPool8p63_pool63_part_0151
    gPool8p63_pool63_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0156 : BasePool := (.node gPool8p63_pool63_part_0148
    gPool8p63_pool63_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0157 : BasePool := (.node gPool8p63_pool63_part_0141
    gPool8p63_pool63_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0158 : BasePool := (.leaf ⟨((-3445, -9160, 2080), (4360,
    403, 8996), (-8320, 4004, 3853)), 2, 6,
    23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0159 : BasePool := (.leaf ⟨((-245, 5840, 8120), (-8848,
    3661, -2900), (-4664, -7252, 5075)), 4, 1, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0160 : BasePool := (.node gPool8p63_pool63_part_0158
    gPool8p63_pool63_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0161 : BasePool := (.leaf ⟨((-5543, 7774, 2990), (-2990,
    1495, -9430), (-7774, -6118, 1495)), 2, 4,
    0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0162 : BasePool := (.leaf ⟨((955, 9820, -1660), (-7580,
    -365, -6520), (-6460, 1880, 7405)), 2, 0, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0163 : BasePool := (.node gPool8p63_pool63_part_0161
    gPool8p63_pool63_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0164 : BasePool := (.node gPool8p63_pool63_part_0160
    gPool8p63_pool63_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0165 : BasePool := (.leaf ⟨((5481, 7830, -2958), (-450,
    -3255, -9450), (-8358, 5310,
    -1431)), 0, 3, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0166 : BasePool := (.leaf ⟨((-855, 4470, 8910), (9570,
    2871,
    -522), (-2790, 8478, -4521)),
    0, 5, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0167 : BasePool := (.node gPool8p63_pool63_part_0165
    gPool8p63_pool63_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0168 : BasePool := (.leaf ⟨((-2603, -3896, 8840), (-9304,
    -1453, -3380), (2600, -9100,
    -3245)), 2, 4, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0169 : BasePool := (.leaf ⟨((-9043, -1576, -3980),
    (-4024,
    -43, 9160), (-1460, 9880,
    -595)), 2, 4, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0170 : BasePool := (.node gPool8p63_pool63_part_0168
    gPool8p63_pool63_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0171 : BasePool := (.node gPool8p63_pool63_part_0167
    gPool8p63_pool63_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0172 : BasePool := (.node gPool8p63_pool63_part_0164
    gPool8p63_pool63_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0173 : BasePool := (.leaf ⟨((5845, 7880, 1960), (-7784,
    6125,
    -1412), (-2312, -700, 9709)), 3, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0174 : BasePool := (.leaf ⟨((389, -9860, 1652), (-5452,
    -1595,
    -8236), (8380, -580, -5435)), 3, 2, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0175 : BasePool := (.node gPool8p63_pool63_part_0173
    gPool8p63_pool63_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0176 : BasePool := (.leaf ⟨((-571, 9628, 2660), (6740,
    -1595,
    7220), (7372, 2204, -6395)), 3, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0177 : BasePool := (.leaf ⟨((5075, -812, -8584), (3500,
    -8909, 2912),
    (-7880, -4480, -4235)), 3, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0178 : BasePool := (.node gPool8p63_pool63_part_0176
    gPool8p63_pool63_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0179 : BasePool := (.node gPool8p63_pool63_part_0175
    gPool8p63_pool63_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0180 : BasePool := (.leaf ⟨((-3245, -8716, 3688), (2380,
    -4525, -8600), (9160, -1912, 3541)), 3, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0181 : BasePool := (.leaf ⟨((3595, 3440, 8680), (7120,
    -7027,
    -164), (6040, 6236, -4973)), 3, 6, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0182 : BasePool := (.node gPool8p63_pool63_part_0180
    gPool8p63_pool63_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0183 : BasePool := (.leaf ⟨((-4085, 3248, 8536), (-7120,
    -6989, -748), (5720, -6380, 5165)), 3, 6, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0184 : BasePool := (.leaf ⟨((1817, 2806, -9430), (1610,
    -9545,
    -2530), (-9706, -1058, -2185)), 3, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0185 : BasePool := (.node gPool8p63_pool63_part_0183
    gPool8p63_pool63_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0186 : BasePool := (.node gPool8p63_pool63_part_0182
    gPool8p63_pool63_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0187 : BasePool := (.node gPool8p63_pool63_part_0179
    gPool8p63_pool63_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0188 : BasePool := (.node gPool8p63_pool63_part_0172
    gPool8p63_pool63_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0189 : BasePool := (.node gPool8p63_pool63_part_0157
    gPool8p63_pool63_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0190 : BasePool := (.leaf ⟨((-5845, -3160, 7480), (-6472,
    7379, -1940), (-4904, -5972, -6355)), 2, 1, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0191 : BasePool := (.leaf ⟨((757, -9976, -80), (5624,
    493,
    -8260), (8240, 580, 5645)), 3, 4, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0192 : BasePool := (.node gPool8p63_pool63_part_0190
    gPool8p63_pool63_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0193 : BasePool := (.leaf ⟨((-9705, 1386, -1998), (1890,
    -873, -9786), (-1530, -9870, 585)), 0, 6, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0194 : BasePool := (.leaf ⟨((-5075, 8236, 2552), (-8620,
    -4915, -1280), (200, -2848, 9589)), 2, 6, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0195 : BasePool := (.node gPool8p63_pool63_part_0193
    gPool8p63_pool63_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0196 : BasePool := (.node gPool8p63_pool63_part_0192
    gPool8p63_pool63_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0197 : BasePool := (.leaf ⟨((8203, -5104, -2600), (-304,
    4147, -9100), (5720, 7540, 3245)), 3, 4, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0198 : BasePool := (.leaf ⟨((6835, 5104, 5228), (-7280,
    5365, 4280), (-620, -6728, 7379)), 2, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0199 : BasePool := (.node gPool8p63_pool63_part_0197
    gPool8p63_pool63_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0200 : BasePool := (.leaf ⟨((9965, 892, 56), (-580, 6931,
    -7192), (-680, 7160, 6955)), 3, 5, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0201 : BasePool := (.leaf ⟨((7955, -580, 6040), (-4220,
    -7685, 4820), (4360, -6380, -6355)), 2, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0202 : BasePool := (.node gPool8p63_pool63_part_0200
    gPool8p63_pool63_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0203 : BasePool := (.node gPool8p63_pool63_part_0199
    gPool8p63_pool63_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0204 : BasePool := (.node gPool8p63_pool63_part_0196
    gPool8p63_pool63_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0205 : BasePool := (.leaf ⟨((3255, -3078, 8946), (-6030,
    6615, 4470), (-7290, -6846, 297)), 0, 5,
    1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0206 : BasePool := (.leaf ⟨((685, -8180, 5720), (1420,
    5755,
    8060), (-9880, 260, 1555)), 2, 0, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0207 : BasePool := (.node gPool8p63_pool63_part_0205
    gPool8p63_pool63_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0208 : BasePool := (.leaf ⟨((-7545, 2610, -6030), (-1926,
    -9657, -1770), (-6282, -174, 7785)), 0, 4, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0209 : BasePool := (.leaf ⟨((5625, -4950, 6630), (4446,
    -4953, -7470), (6978, 7146, -585)), 0, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0210 : BasePool := (.node gPool8p63_pool63_part_0208
    gPool8p63_pool63_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0211 : BasePool := (.node gPool8p63_pool63_part_0207
    gPool8p63_pool63_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0212 : BasePool := (.leaf ⟨((-7237, 6740, -1516), (-580,
    1595, 9860), (6884, 7220, -763)), 1, 2, 2,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0213 : BasePool := (.leaf ⟨((563, -2320, 9716), (-4880,
    -8555, -1760), (8716, -4640, -1613)), 1, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0214 : BasePool := (.node gPool8p63_pool63_part_0212
    gPool8p63_pool63_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0215 : BasePool := (.leaf ⟨((-8635, -4756, -1708), (5020,
    -7685, -3980), (580, -4292, 9019)), 1, 5, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0216 : BasePool := (.leaf ⟨((1723, 9820, 836), (-620,
    955,
    -9940), (-9836, 1660, 773)), 2, 3, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0217 : BasePool := (.node gPool8p63_pool63_part_0215
    gPool8p63_pool63_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0218 : BasePool := (.node gPool8p63_pool63_part_0214
    gPool8p63_pool63_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0219 : BasePool := (.node gPool8p63_pool63_part_0211
    gPool8p63_pool63_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0220 : BasePool := (.node gPool8p63_pool63_part_0204
    gPool8p63_pool63_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0221 : BasePool := (.leaf ⟨((-5333, -7256, -4360),
    (-8056,
    5933, -20), (2600, 3500, -9005)),
    2, 4, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0222 : BasePool := (.leaf ⟨((77, -8236, 5680), (-8236,
    -3277, -4640), (5680, -4640, -6805)), 2, 4,
    21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0223 : BasePool := (.node gPool8p63_pool63_part_0221
    gPool8p63_pool63_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0224 : BasePool := (.leaf ⟨((-5741, 5788, -5800), (-4700,
    3475, 8120), (6712, 7384, 725)), 2, 4,
    21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0225 : BasePool := (.leaf ⟨((4885, 8032, -3424), (-8480,
    5299, 332), (2080, 2740, 9395)), 2, 5, 22,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0226 : BasePool := (.node gPool8p63_pool63_part_0224
    gPool8p63_pool63_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0227 : BasePool := (.node gPool8p63_pool63_part_0223
    gPool8p63_pool63_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0228 : BasePool := (.leaf ⟨((3595, -872, 9296), (6040,
    -7379, -3028), (7120, 6700, -2125)),
    2, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0229 : BasePool := (.leaf ⟨((-4499, -8932, -280), (8540,
    -4205, -3080), (2632, -1624, 9515)), 4, 1,
    21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0230 : BasePool := (.node gPool8p63_pool63_part_0228
    gPool8p63_pool63_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0231 : BasePool := (.leaf ⟨((3851, -8240, 4168), (-1168,
    4045, 9076), (-9160, -3980, 595)), 4, 2,
    13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0232 : BasePool := (.leaf ⟨((3451, -4060, 8468), (-4468,
    -8645, -2324), (8260, -2980, -4795)), 4, 2, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0233 : BasePool := (.node gPool8p63_pool63_part_0231
    gPool8p63_pool63_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0234 : BasePool := (.node gPool8p63_pool63_part_0230
    gPool8p63_pool63_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0235 : BasePool := (.node gPool8p63_pool63_part_0227
    gPool8p63_pool63_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0236 : BasePool := (.leaf ⟨((-8917, 4360, -1256), (3160,
    7955, 5180), (3256, 4220,
    -8467)), 4, 2, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0237 : BasePool := (.leaf ⟨((-9715, 2320, 580), (-304,
    -3605, 9328), (2372, 9040, 3571)),
    4, 2, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0238 : BasePool := (.node gPool8p63_pool63_part_0236
    gPool8p63_pool63_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0239 : BasePool := (.leaf ⟨((6587, -4700, 5884), (7340,
    5755, -3620), (-1684, 6700,
    7237)), 4, 3, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0240 : BasePool := (.leaf ⟨((2125, -6700, -7120), (9772,
    1229, 1760), (-304, -7328,
    6805)), 4, 4, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0241 : BasePool := (.node gPool8p63_pool63_part_0239
    gPool8p63_pool63_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0242 : BasePool := (.node gPool8p63_pool63_part_0238
    gPool8p63_pool63_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0243 : BasePool := (.leaf ⟨((-8429, -328, -5380), (440,
    -9995, -80),
    (-5372, -304, 8435)), 4, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0244 : BasePool := (.leaf ⟨((2245, -8260, 5180), (5908,
    5381, 6020), (-7756,
    1708, 6085)), 4, 4, 23, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0245 : BasePool := (.node gPool8p63_pool63_part_0243
    gPool8p63_pool63_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0246 : BasePool := (.leaf ⟨((-6035, 7720, -2020), (2264,
    4085, 8848), (7652,
    4880, -4211)), 2, 3, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0247 : BasePool := (.leaf ⟨((-5555, -7340, -3920), (140,
    -4795, 8780), (-8320, 4820,
    2765)), 1, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0248 : BasePool := (.node gPool8p63_pool63_part_0246
    gPool8p63_pool63_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0249 : BasePool := (.node gPool8p63_pool63_part_0245
    gPool8p63_pool63_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0250 : BasePool := (.node gPool8p63_pool63_part_0242
    gPool8p63_pool63_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0251 : BasePool := (.node gPool8p63_pool63_part_0235
    gPool8p63_pool63_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0252 : BasePool := (.node gPool8p63_pool63_part_0220
    gPool8p63_pool63_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0253 : BasePool := (.node gPool8p63_pool63_part_0189
    gPool8p63_pool63_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0254 : BasePool := (.node gPool8p63_pool63_part_0126
    gPool8p63_pool63_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0255 : BasePool := (.leaf ⟨((-9225,
    -2202, 3186), (-3630, 7785, -5130), (-1350, -5886, -7977)), 0, 6, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0256 : BasePool := (.leaf ⟨((-7315,
    4316, 5288), (2020, -6035, 7720), (6520, 6712, 3541)), 1, 5, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0257 : BasePool := (.node gPool8p63_pool63_part_0255
    gPool8p63_pool63_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0258 : BasePool := (.leaf ⟨((4795,
    8260, -2980), (140, 3323, 9436), (8780, -4564, 1477)), 2, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0259 : BasePool := (.leaf ⟨((-8845, -2320,
    -4060), (-4640, 3277, 8236), (-580, 9164, -3973)), 1, 5, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0260 : BasePool := (.node gPool8p63_pool63_part_0258
    gPool8p63_pool63_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0261 : BasePool := (.node gPool8p63_pool63_part_0257
    gPool8p63_pool63_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0262 : BasePool := (.leaf ⟨((-8275, 200, -5620), (1880,
    -9325, -3100), (-5300, -3620, 7675)), 1, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0263 : BasePool := (.leaf ⟨((-8005, 596, 5972), (5380,
    5125,
    6700), (-2660, 8572, -4421)), 1, 6, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0264 : BasePool := (.node gPool8p63_pool63_part_0262
    gPool8p63_pool63_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0265 : BasePool := (.leaf ⟨((2827, -4880, 8264), (5680,
    7795, 2660), (-7736, 3940, 4973)), 2, 3, 5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0266 : BasePool := (.leaf ⟨((-4595, -8480, -2660),
    (-3280,
    -1165, 9380), (-8260, 5180, -2245)), 1, 0, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0267 : BasePool := (.node gPool8p63_pool63_part_0265
    gPool8p63_pool63_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0268 : BasePool := (.node gPool8p63_pool63_part_0264
    gPool8p63_pool63_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0269 : BasePool := (.node gPool8p63_pool63_part_0261
    gPool8p63_pool63_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0270 : BasePool := (.leaf ⟨((5125, -3380, 7900), (-7844,
    1915, 5908), (-3508, -9220, -1669)), 1, 2,
    3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0271 : BasePool := (.leaf ⟨((8275, 3532, 4376), (5300,
    -7501, -3968), (1880, 5600, -8075)), 2, 5, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0272 : BasePool := (.node gPool8p63_pool63_part_0270
    gPool8p63_pool63_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0273 : BasePool := (.leaf ⟨((-7015, -6670, -2530), (230,
    3335, -9430), (7130, -6670, -2185)), 1, 0,
    0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0274 : BasePool := (.leaf ⟨((3225, 630, 9450), (-7938,
    5625,
    2334), (-5166, -8250, 2313)), 0, 3, 15,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0275 : BasePool := (.node gPool8p63_pool63_part_0273
    gPool8p63_pool63_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0276 : BasePool := (.node gPool8p63_pool63_part_0272
    gPool8p63_pool63_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0277 : BasePool := (.leaf ⟨((-7785, -5130, 3630), (-3762,
    -825, -9234), (5034, -8550,
    -1287)), 0, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0278 : BasePool := (.leaf ⟨((7785, -5130, 3630), (-5886,
    -7977, 1350), (2202, -3186,
    -9225)), 0, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0279 : BasePool := (.node gPool8p63_pool63_part_0277
    gPool8p63_pool63_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0280 : BasePool := (.leaf ⟨((-4045, 6128, -6796), (9040,
    3829, -1928), (1420,
    -6920, -7085)), 1, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0281 : BasePool := (.leaf ⟨((1595, 2204, 9628), (-7220,
    -6395, 2660), (6740,
    -7372, 571)), 2, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0282 : BasePool := (.node gPool8p63_pool63_part_0280
    gPool8p63_pool63_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0283 : BasePool := (.node gPool8p63_pool63_part_0279
    gPool8p63_pool63_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0284 : BasePool := (.node gPool8p63_pool63_part_0276
    gPool8p63_pool63_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0285 : BasePool := (.node gPool8p63_pool63_part_0269
    gPool8p63_pool63_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0286 : BasePool := (.leaf ⟨((-6349, 7168, 2900),
    (5600, 1675, 8120), (5332, 6776, -5075)), 3, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0287 : BasePool := (.leaf ⟨((-6955, 5320, -4840), (2584,
    -4435, -8588), (-6712, -7220, 1709)), 3, 2, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0288 : BasePool := (.node gPool8p63_pool63_part_0286
    gPool8p63_pool63_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0289 : BasePool := (.leaf ⟨((2555, 4060, 8780),
    (8468, 3451, -4060), (-4676, 8468, -2555)), 3, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0290 : BasePool := (.leaf ⟨((-8909, 812, 4480), (-3500,
    5075, -7880), (-2912, -8584, -4235)), 3, 4, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0291 : BasePool := (.node gPool8p63_pool63_part_0289
    gPool8p63_pool63_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0292 : BasePool := (.node gPool8p63_pool63_part_0288
    gPool8p63_pool63_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0293 : BasePool := (.leaf ⟨((1901, 232,
    -9820), (9800, -725, 1880), (-668, -9976, -365)), 3, 4, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0294 : BasePool := (.leaf ⟨((1163, -584, 9920),
    (-4616, 8813, 1060), (-8800, -4700, 755)), 3, 4, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0295 : BasePool := (.node gPool8p63_pool63_part_0293
    gPool8p63_pool63_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0296 : BasePool := (.leaf ⟨((-725, -5800,
    -8120), (-4808, -6931, 5380), (-8744, 4292, -2285)), 3, 4, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0297 : BasePool := (.leaf ⟨((9205, -3160,
    2320), (3160, 2477, -9164), (2320, 9164, 3277)), 3, 5, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0298 : BasePool := (.node gPool8p63_pool63_part_0296
    gPool8p63_pool63_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0299 : BasePool := (.node gPool8p63_pool63_part_0295
    gPool8p63_pool63_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0300 : BasePool := (.node gPool8p63_pool63_part_0292
    gPool8p63_pool63_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0301 : BasePool := (.leaf ⟨((395, 4960, 8680), (-3968,
    8051,
    -4420), (-9176, -3268, 2285)), 4, 1, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0302 : BasePool := (.leaf ⟨((-6523, 580, 7564), (-7540,
    -1595, -6380), (836, -9860, 1477)), 4, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0303 : BasePool := (.node gPool8p63_pool63_part_0301
    gPool8p63_pool63_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0304 : BasePool := (.leaf ⟨((8627, -3500, 3664), (-4180,
    -9005, 1240), (2864, -2600, -9227)), 4, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0305 : BasePool := (.leaf ⟨((-8813, 4700, 584), (-1060,
    -755, -9920), (-4616, -8800, 1163)), 4, 3, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0306 : BasePool := (.node gPool8p63_pool63_part_0304
    gPool8p63_pool63_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0307 : BasePool := (.node gPool8p63_pool63_part_0303
    gPool8p63_pool63_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0308 : BasePool := (.leaf ⟨((4795, -6940, -5380), (-7340,
    197, -6796), (4820, 7204, -4997)), 4, 6, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0309 : BasePool := (.leaf ⟨((-9083, 3244, 2660), (356,
    6917,
    -7220), (-4180, -6460, -6395)), 2, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0310 : BasePool := (.node gPool8p63_pool63_part_0308
    gPool8p63_pool63_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0311 : BasePool := (.leaf ⟨((4595, 4640, -7580), (4928,
    5771, 6520), (7396, -6728, 365)), 2, 4, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0312 : BasePool := (.leaf ⟨((-4205, 7336, 5348), (-8120,
    -5675, 1400), (4060, -3752, 8339)), 2, 5, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0313 : BasePool := (.node gPool8p63_pool63_part_0311
    gPool8p63_pool63_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0314 : BasePool := (.node gPool8p63_pool63_part_0310
    gPool8p63_pool63_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0315 : BasePool := (.node gPool8p63_pool63_part_0307
    gPool8p63_pool63_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0316 : BasePool := (.node gPool8p63_pool63_part_0300
    gPool8p63_pool63_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0317 : BasePool := (.node gPool8p63_pool63_part_0285
    gPool8p63_pool63_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0318 : BasePool := (.leaf ⟨((-9677, 2540, -64), (620,
    2605,
    9640), (2464,
    9320, -2677)), 4, 3, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0319 : BasePool := (.leaf ⟨((-7335, -6786, 498), (-6570,
    6873, -3114), (1770,
    -2610, -9495)), 0, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0320 : BasePool := (.node gPool8p63_pool63_part_0318
    gPool8p63_pool63_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0321 : BasePool := (.leaf ⟨((-10005, 0, 0), (0, 7245,
    -6900), (0, -6900,
    -7245)), 0, 0, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0322 : BasePool := (.leaf ⟨((-4205, -8120, -4060),
    (-8120,
    5365, -2320), (4060, 2320,
    -8845)), 2, 0, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0323 : BasePool := (.node gPool8p63_pool63_part_0321
    gPool8p63_pool63_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0324 : BasePool := (.node gPool8p63_pool63_part_0320
    gPool8p63_pool63_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0325 : BasePool := (.leaf ⟨((-9545, 2990, 230), (230,
    1495,
    -9890),
    (-2990, -9430, -1495)), 4, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0326 : BasePool := (.leaf ⟨((2871, 9222, -2610), (-522,
    2871, 9570), (9570,
    -2610, 1305)), 0, 4, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0327 : BasePool := (.node gPool8p63_pool63_part_0325
    gPool8p63_pool63_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0328 : BasePool := (.leaf ⟨((8855, 1610, -4370), (-2530,
    9545, -1610), (3910,
    2530, 8855)), 2, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0329 : BasePool := (.leaf ⟨((1035, 5520, 8280), (3312,
    7659,
    -5520), (-9384, 3312,
    -1035)), 0, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0330 : BasePool := (.node gPool8p63_pool63_part_0328
    gPool8p63_pool63_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0331 : BasePool := (.node gPool8p63_pool63_part_0327
    gPool8p63_pool63_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0332 : BasePool := (.node gPool8p63_pool63_part_0324
    gPool8p63_pool63_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0333 : BasePool := (.leaf ⟨((-7659, 5520, -3312), (3312,
    -1035,
    -9384), (-5520, -8280, -1035)), 0, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0334 : BasePool := (.leaf ⟨((5771, 4640, 6728), (928,
    -8555,
    5104),
    (8120, -2320, -5365)), 1, 2, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0335 : BasePool := (.node gPool8p63_pool63_part_0333
    gPool8p63_pool63_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0336 : BasePool := (.leaf ⟨((9019, -4292, 580), (4060,
    8845,
    2320),
    (-1508, -1856, 9715)), 1, 4, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0337 : BasePool := (.leaf ⟨((8845, -4292, 1856), (-4060,
    -9019, -1508),
    (2320, 580, -9715)), 2, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0338 : BasePool := (.node gPool8p63_pool63_part_0336
    gPool8p63_pool63_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0339 : BasePool := (.node gPool8p63_pool63_part_0335
    gPool8p63_pool63_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0340 : BasePool := (.leaf ⟨((-9541, -2900, 812), (812,
    -5075,
    -8584), (2900, -8120, 5075)), 3, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0341 : BasePool := (.leaf ⟨((-5365, -7888, 3016), (2320,
    2059, 9512),
    (-8120, 5800, 725)), 2, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0342 : BasePool := (.node gPool8p63_pool63_part_0340
    gPool8p63_pool63_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0343 : BasePool := (.leaf ⟨((-8505, -5250, 450), (450,
    -1575, -9870),
    (5250, -8370, 1575)), 0, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0344 : BasePool := (.leaf ⟨((-8505, 450, -5250), (5250,
    1575, -8370), (450,
    -9870, -1575)), 0, 0, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0345 : BasePool := (.node gPool8p63_pool63_part_0343
    gPool8p63_pool63_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0346 : BasePool := (.node gPool8p63_pool63_part_0342
    gPool8p63_pool63_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0347 : BasePool := (.node gPool8p63_pool63_part_0339
    gPool8p63_pool63_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0348 : BasePool := (.node gPool8p63_pool63_part_0332
    gPool8p63_pool63_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0349 : BasePool := (.leaf ⟨((4455, 930, 8910),
    (8190, -4455, -3630), (3630, 8910, -2745)), 0, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0350 : BasePool := (.leaf ⟨((-3255, -1890, -9270),
    (-8370, 5145, 1890), (4410, 8370, -3255)), 0, 0, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0351 : BasePool := (.node gPool8p63_pool63_part_0349
    gPool8p63_pool63_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0352 : BasePool := (.leaf ⟨((-4455, -8190,
    -3630), (-930, 4455, -8910), (8910, -3630, -2745)), 0, 0, 24, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0353 : BasePool := (.leaf ⟨((9495, -150,
    3150), (1350, 9225, -3630), (-2850, 3870, 8775)), 0, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0354 : BasePool := (.node gPool8p63_pool63_part_0352
    gPool8p63_pool63_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0355 : BasePool := (.node gPool8p63_pool63_part_0351
    gPool8p63_pool63_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0356 : BasePool := (.leaf ⟨((7337, 6670, -1334), (5566,
    -7015, -4462), (-3910, 2530, -8855)), 4, 2, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0357 : BasePool := (.leaf ⟨((-9495, 2610, 1770), (1470,
    -1305, 9810), (2790, 9570, 855)), 0, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0358 : BasePool := (.node gPool8p63_pool63_part_0356
    gPool8p63_pool63_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0359 : BasePool := (.leaf ⟨((-2185, -9062, 3634), (-7130,
    4025, 5750), (-6670, -1334, -7337)), 4, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0360 : BasePool := (.leaf ⟨((-7015, 230, -7130), (-6026,
    -5543, 5750), (-3818, 8326, 4025)), 2, 1, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0361 : BasePool := (.node gPool8p63_pool63_part_0359
    gPool8p63_pool63_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0362 : BasePool := (.node gPool8p63_pool63_part_0358
    gPool8p63_pool63_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0363 : BasePool := (.node gPool8p63_pool63_part_0355
    gPool8p63_pool63_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0364 : BasePool := (.leaf ⟨((-7015, -7130, 230), (3818,
    -4025, -8326), (6026, -5750, 5543)), 3, 2,
    0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0365 : BasePool := (.leaf ⟨((7305, 1890, -6570), (-2430,
    9705, 90), (6390, 1530, 7545)), 0, 0, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0366 : BasePool := (.node gPool8p63_pool63_part_0364
    gPool8p63_pool63_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0367 : BasePool := (.leaf ⟨((7545, -90, -6570), (-1530,
    9705, -1890), (6390, 2430, 7305)), 0, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0368 : BasePool := (.leaf ⟨((9705, -1890, 1530), (2430,
    7305, -6390), (90, 6570, 7545)), 0, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0369 : BasePool := (.node gPool8p63_pool63_part_0367
    gPool8p63_pool63_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0370 : BasePool := (.node gPool8p63_pool63_part_0366
    gPool8p63_pool63_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0371 : BasePool := (.leaf ⟨((4235, 7880, -4480), (-7480,
    245, -6640), (-5120, 6160, 5995)), 1, 0, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0372 : BasePool := (.leaf ⟨((-5075, -6380, 5800), (-7700,
    325, -6380), (3880, -7700, -5075)), 1, 0, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0373 : BasePool := (.node gPool8p63_pool63_part_0371
    gPool8p63_pool63_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0374 : BasePool := (.leaf ⟨((-4805, 2020, -8540), (-7780,
    -5485, 3080), (-4060, 8120, 4205)), 1, 0, 22,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0375 : BasePool := (.leaf ⟨((7955, -4220, 4360), (580,
    7685,
    6380), (-6040, -4820, 6355)), 4, 0, 16,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0376 : BasePool := (.node gPool8p63_pool63_part_0374
    gPool8p63_pool63_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0377 : BasePool := (.node gPool8p63_pool63_part_0373
    gPool8p63_pool63_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0378 : BasePool := (.node gPool8p63_pool63_part_0370
    gPool8p63_pool63_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0379 : BasePool := (.node gPool8p63_pool63_part_0363
    gPool8p63_pool63_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0380 : BasePool := (.node gPool8p63_pool63_part_0348
    gPool8p63_pool63_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0381 : BasePool := (.node gPool8p63_pool63_part_0317
    gPool8p63_pool63_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0382 : BasePool := (.leaf ⟨((-2555, -6860, -6820),
    (-9460,
    3245, 280), (2020, 6520, -7315)), 2, 0, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0383 : BasePool := (.leaf ⟨((9515, -280, -3080), (280,
    -9845,
    1760), (-3080, -1760, -9355)), 2, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0384 : BasePool := (.node gPool8p63_pool63_part_0382
    gPool8p63_pool63_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0385 : BasePool := (.leaf ⟨((7955, 6020, 760), (-5180,
    6085,
    6020), (3160, -5180, 7955)), 2, 0, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0386 : BasePool := (.leaf ⟨((-2995, -9440, -1420), (8240,
    -1805,
    -5380), (4820, -2780, 8315)), 3, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0387 : BasePool := (.node gPool8p63_pool63_part_0385
    gPool8p63_pool63_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0388 : BasePool := (.node gPool8p63_pool63_part_0384
    gPool8p63_pool63_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0389 : BasePool := (.leaf ⟨((3205, 9260, 2020),
    (9460, -2995, -1280), (-580, 2320, -9715)), 3, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0390 : BasePool := (.leaf ⟨((-2555, -6820, -6860),
    (2020, -7315, 6520), (-9460, 280, 3245)), 3, 0, 20, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0391 : BasePool := (.node gPool8p63_pool63_part_0389
    gPool8p63_pool63_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0392 : BasePool := (.leaf ⟨((-8555, 4640, 2320),
    (4960, 6005, 6280), (1520, 6520, -7435)), 3, 0, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0393 : BasePool := (.leaf ⟨((9515, -3080, -280), (-3080,
    -9355, -1760), (280, 1760, -9845)), 3, 0, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0394 : BasePool := (.node gPool8p63_pool63_part_0392
    gPool8p63_pool63_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0395 : BasePool := (.node gPool8p63_pool63_part_0391
    gPool8p63_pool63_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0396 : BasePool := (.node gPool8p63_pool63_part_0388
    gPool8p63_pool63_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0397 : BasePool := (.leaf ⟨((-1165,
    3280, -9380), (8480, -4595, -2660), (-5180, -8260, -2245)), 4, 0, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0398 : BasePool := (.leaf ⟨((-1165,
    -9380, 3280), (-5180, -2245, -8260), (8480, -2660, -4595)), 4, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0399 : BasePool := (.node gPool8p63_pool63_part_0397
    gPool8p63_pool63_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0400 : BasePool := (.leaf ⟨((-8635, 580, 5020), (-2780,
    -8845, -3760), (4220, -4640, 7795)), 4, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0401 : BasePool := (.leaf ⟨((-5755, -7340, -3620),
    (-2540,
    -2605, 9320), (-7780, 6280, -365)), 4, 0, 16, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0402 : BasePool := (.node gPool8p63_pool63_part_0400
    gPool8p63_pool63_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0403 : BasePool := (.node gPool8p63_pool63_part_0399
    gPool8p63_pool63_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0404 : BasePool := (.leaf ⟨((1555, 8380, 5240), (-9020,
    -965, 4220), (4040, -5380, 7405)), 2, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0405 : BasePool := (.leaf ⟨((2555, 8780, 4060), (-9580,
    1715, 2320), (1340, -4480, 8845)), 2, 0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0406 : BasePool := (.node gPool8p63_pool63_part_0404
    gPool8p63_pool63_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0407 : BasePool := (.leaf ⟨((2555, 4060, 8780), (1340,
    8845,
    -4480), (-9580, 2320, 1715)), 3, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0408 : BasePool := (.leaf ⟨((7405, 1880, 6460), (-6520,
    -365, 7580), (1660, -9820, 955)), 3, 0, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0409 : BasePool := (.node gPool8p63_pool63_part_0407
    gPool8p63_pool63_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0410 : BasePool := (.node gPool8p63_pool63_part_0406
    gPool8p63_pool63_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0411 : BasePool := (.node gPool8p63_pool63_part_0403
    gPool8p63_pool63_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0412 : BasePool := (.node gPool8p63_pool63_part_0396
    gPool8p63_pool63_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0413 : BasePool := (.leaf ⟨((-3115, -7880, 5320), (6520,
    -5845, -4840), (6920, 1960, 6955)),
    4, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0414 : BasePool := (.leaf ⟨((-9355, 3520, -440), (3520,
    9365, 80), (440, -80, -9995)), 4, 0, 11,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0415 : BasePool := (.node gPool8p63_pool63_part_0413
    gPool8p63_pool63_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0416 : BasePool := (.leaf ⟨((-2583, -6090, -7506), (9006,
    1305, -4158), (3510, -7830, 5145)), 0, 3,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0417 : BasePool := (.leaf ⟨((-8679, 522, 4950), (4878,
    2871,
    8250), (-990, 9570, -2745)), 0, 4, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0418 : BasePool := (.node gPool8p63_pool63_part_0416
    gPool8p63_pool63_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0419 : BasePool := (.node gPool8p63_pool63_part_0415
    gPool8p63_pool63_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0420 : BasePool := (.leaf ⟨((-5895, -2010, -7830),
    (-7710,
    4311, 4698), (2430, 8802, -4089)), 0, 5,
    22, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0421 : BasePool := (.leaf ⟨((-5895, -7830, -2010),
    (-2430,
    4089, -8802), (7710, -4698, -4311)), 0, 6, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0422 : BasePool := (.node gPool8p63_pool63_part_0420
    gPool8p63_pool63_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0423 : BasePool := (.leaf ⟨((-855, 9330, 3510), (-1770,
    -3609, 9162), (9810, 162, 1959)), 0, 6, 5,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0424 : BasePool := (.leaf ⟨((-9225, -3258, 2094), (-3870,
    7545, -5310), (150, -5706, -8217)), 0, 6, 16,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0425 : BasePool := (.node gPool8p63_pool63_part_0423
    gPool8p63_pool63_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0426 : BasePool := (.node gPool8p63_pool63_part_0422
    gPool8p63_pool63_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0427 : BasePool := (.node gPool8p63_pool63_part_0419
    gPool8p63_pool63_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0428 : BasePool := (.leaf ⟨((-8275, 1880, -5300), (-200,
    9325, 3620), (5620, 3100,
    -7675)), 2, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0429 : BasePool := (.leaf ⟨((1555, 4420, 8840), (4420,
    -8315, 3380), (8840, 3380, -3245)),
    2, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0430 : BasePool := (.node gPool8p63_pool63_part_0428
    gPool8p63_pool63_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0431 : BasePool := (.leaf ⟨((-9845, 280, 1760), (-280,
    9515,
    -3080), (-1760, -3080,
    -9355)), 2, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0432 : BasePool := (.leaf ⟨((-6125, 5800, -5380), (7880,
    5075, -3500), (700, -6380,
    -7675)), 2, 0, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0433 : BasePool := (.node gPool8p63_pool63_part_0431
    gPool8p63_pool63_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0434 : BasePool := (.node gPool8p63_pool63_part_0430
    gPool8p63_pool63_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0435 : BasePool := (.leaf ⟨((-6125, -5380, 5800), (700,
    -7675, -6380),
    (7880, -3500, 5075)), 3, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0436 : BasePool := (.leaf ⟨((7335, 6630, 1530), (4386,
    -6327, 6390), (5202,
    -4014, -7545)), 0, 1, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0437 : BasePool := (.node gPool8p63_pool63_part_0435
    gPool8p63_pool63_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0438 : BasePool := (.leaf ⟨((-8775, 3150, -3630), (-1386,
    5577, 8190),
    (4602, 7686, -4455)), 0, 1, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0439 : BasePool := (.leaf ⟨((9783, 1890, -906), (-1494,
    3255, -9342),
    (-1470, 9270, 3465)), 0, 2, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0440 : BasePool := (.node gPool8p63_pool63_part_0438
    gPool8p63_pool63_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0441 : BasePool := (.node gPool8p63_pool63_part_0437
    gPool8p63_pool63_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0442 : BasePool := (.node gPool8p63_pool63_part_0434
    gPool8p63_pool63_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0443 : BasePool := (.node gPool8p63_pool63_part_0427
    gPool8p63_pool63_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0444 : BasePool := (.node gPool8p63_pool63_part_0412
    gPool8p63_pool63_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0445 : BasePool := (.leaf ⟨((-7305,
    -6570, 1890), (-5778, 4455, -6846), (3654, -6090, -7047)), 0, 3, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0446 : BasePool := (.leaf ⟨((8439,
    -2610, 4698), (-5130, -1305, 8490), (-1602, -9570, -2439)), 0, 3, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0447 : BasePool := (.node gPool8p63_pool63_part_0445
    gPool8p63_pool63_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0448 : BasePool := (.leaf ⟨((-6345, -5790, 5130), (7734,
    -4887, 4050), (162, 6534, 7575)), 0, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0449 : BasePool := (.leaf ⟨((2727,
    9414, -2010), (3870, -2985, -8730), (-8814, 1602, -4455)), 0, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0450 : BasePool := (.node gPool8p63_pool63_part_0448
    gPool8p63_pool63_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0451 : BasePool := (.node gPool8p63_pool63_part_0447
    gPool8p63_pool63_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0452 : BasePool := (.leaf ⟨((9657, 174, -2610), (1770,
    -7785, 6030), (-1926, -6282, -7545)), 0, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0453 : BasePool := (.leaf ⟨((6009, -2862, 7470), (-6138,
    -7641, 2010), (5130, -5790, -6345)), 0, 4, 20, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0454 : BasePool := (.node gPool8p63_pool63_part_0452
    gPool8p63_pool63_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0455 : BasePool := (.leaf ⟨((-8775, -3150, 3630), (1386,
    5577, 8190), (-4602, 7686, -4455)), 0, 4, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0456 : BasePool := (.leaf ⟨((4311, 7302, 5310), (8898,
    -2439, -3870), (-1530, 6390, -7545)), 0, 4, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0457 : BasePool := (.node gPool8p63_pool63_part_0455
    gPool8p63_pool63_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0458 : BasePool := (.node gPool8p63_pool63_part_0454
    gPool8p63_pool63_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0459 : BasePool := (.node gPool8p63_pool63_part_0451
    gPool8p63_pool63_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0460 : BasePool := (.leaf ⟨((-6345, 2010, -7470), (-6546,
    3753, 6570), (4122, 9054, -1065)),
    0, 4, 24, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0461 : BasePool := (.leaf ⟨((-9495, -2430, 2010), (1350,
    2631, 9558), (-2850, 9342, -2169)), 0, 5,
    5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0462 : BasePool := (.node gPool8p63_pool63_part_0460
    gPool8p63_pool63_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0463 : BasePool := (.leaf ⟨((9975, -18, -774), (630,
    -5625,
    8250), (-450, -8274, -5607)), 0, 5,
    10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0464 : BasePool := (.leaf ⟨((-5655, -7830, 2610), (-7470,
    6201, 2418), (-3510, -582, -9351)), 0, 5, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0465 : BasePool := (.node gPool8p63_pool63_part_0463
    gPool8p63_pool63_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0466 : BasePool := (.node gPool8p63_pool63_part_0462
    gPool8p63_pool63_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0467 : BasePool := (.leaf ⟨((-7545, 6030, -2610), (-90,
    3879, 9222), (6570, 6978, -2871)),
    0, 5, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0468 : BasePool := (.leaf ⟨((9495, -3114, 498), (-2610,
    -6873, 6786), (-1770, -6570, -7335)), 0, 5,
    23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0469 : BasePool := (.node gPool8p63_pool63_part_0467
    gPool8p63_pool63_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0470 : BasePool := (.leaf ⟨((-5145, -6534, -5562), (1890,
    5463, -8166), (8370, -5250, -1575)),
    0, 5, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0471 : BasePool := (.leaf ⟨((-3465, -6738, -6534), (6330,
    3465, -6930), (6930, -6534, 3063)), 0, 5,
    24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0472 : BasePool := (.node gPool8p63_pool63_part_0470
    gPool8p63_pool63_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0473 : BasePool := (.node gPool8p63_pool63_part_0469
    gPool8p63_pool63_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0474 : BasePool := (.node gPool8p63_pool63_part_0466
    gPool8p63_pool63_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0475 : BasePool := (.node gPool8p63_pool63_part_0459
    gPool8p63_pool63_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0476 : BasePool := (.leaf ⟨((7785, 1926, 5982), (-6030,
    -393, 7974),
    (1770, -9810, 855)), 0, 6, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0477 : BasePool := (.leaf ⟨((8679, 1422, -4770), (-4122,
    -3321, -8490),
    (-2790, 9330, -2295)), 0, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0478 : BasePool := (.node gPool8p63_pool63_part_0476
    gPool8p63_pool63_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0479 : BasePool := (.leaf ⟨((-7335, -5130, -4470), (4194,
    1767,
    -8910), (5358, -8406, 855)), 0, 1, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0480 : BasePool := (.leaf ⟨((2871, -522, 9570), (-4878,
    -8679, 990),
    (8250, -4950, -2745)), 0, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0481 : BasePool := (.node gPool8p63_pool63_part_0479
    gPool8p63_pool63_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0482 : BasePool := (.node gPool8p63_pool63_part_0478
    gPool8p63_pool63_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0483 : BasePool := (.leaf ⟨((-8217, 2094, -5310), (-150,
    9225, 3870), (5706, 3258, -7545)), 0, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0484 : BasePool := (.leaf ⟨((9513, 234, -3090), (450,
    -9975,
    630), (-3066, -738, -9495)), 0, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0485 : BasePool := (.node gPool8p63_pool63_part_0483
    gPool8p63_pool63_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0486 : BasePool := (.leaf ⟨((-7335, -1530, -6630),
    (-2754,
    -8247, 4950), (-6222, 5454, 5625)), 0, 1, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0487 : BasePool := (.leaf ⟨((6951, -7182, -450), (6282,
    5751,
    5250), (-3510, -3930, 8505)), 0, 1, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0488 : BasePool := (.node gPool8p63_pool63_part_0486
    gPool8p63_pool63_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0489 : BasePool := (.node gPool8p63_pool63_part_0485
    gPool8p63_pool63_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0490 : BasePool := (.node gPool8p63_pool63_part_0482
    gPool8p63_pool63_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0491 : BasePool := (.leaf ⟨((-1959, -9810,
    -162), (3510, -855, 9330), (-9162, 1770, 3609)), 0, 2, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0492 : BasePool := (.leaf ⟨((7047, 6090, -3654),
    (6846, -4455, 5778), (1890, -6570, -7305)), 0, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0493 : BasePool := (.node gPool8p63_pool63_part_0491
    gPool8p63_pool63_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0494 : BasePool := (.leaf ⟨((-7335, -6630,
    -1530), (-6222, 5625, 5454), (-2754, 4950, -8247)), 0, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0495 : BasePool := (.leaf ⟨((5895, -2430,
    7710), (4122, -7305, -5454), (6954, 6390, -3303)), 0, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0496 : BasePool := (.node gPool8p63_pool63_part_0494
    gPool8p63_pool63_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0497 : BasePool := (.node gPool8p63_pool63_part_0493
    gPool8p63_pool63_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0498 : BasePool := (.leaf ⟨((-4521, 2790, -8478), (8910,
    855, -4470), (-522, -9570, -2871)), 0, 2, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0499 : BasePool := (.leaf ⟨((9495, -630, 3090), (738,
    9975,
    -234), (-3066, 450, 9513)), 0, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0500 : BasePool := (.node gPool8p63_pool63_part_0498
    gPool8p63_pool63_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0501 : BasePool := (.leaf ⟨((9705, 2430, -90), (-2358,
    9495,
    2094), (594, -2010, 9783)), 0, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0502 : BasePool := (.leaf ⟨((-2631,
    -9342, 2430), (9558, -2169, 2010), (-1350, 2850, 9495)), 0, 4, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0503 : BasePool := (.node gPool8p63_pool63_part_0501
    gPool8p63_pool63_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0504 : BasePool := (.node gPool8p63_pool63_part_0500
    gPool8p63_pool63_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0505 : BasePool := (.node gPool8p63_pool63_part_0497
    gPool8p63_pool63_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0506 : BasePool := (.node gPool8p63_pool63_part_0490
    gPool8p63_pool63_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0507 : BasePool := (.node gPool8p63_pool63_part_0475
    gPool8p63_pool63_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0508 : BasePool := (.node gPool8p63_pool63_part_0444
    gPool8p63_pool63_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0509 : BasePool := (.node gPool8p63_pool63_part_0381
    gPool8p63_pool63_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p63_pool63_part_0510 : BasePool := (.node gPool8p63_pool63_part_0254
    gPool8p63_pool63_part_0509)

/-- Generated certificate root. -/
noncomputable def pool63 : BasePool := gPool8p63_pool63_part_0510

theorem pool63_ok : poolValid 23 29 dirs23 dirs29 pool63 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
