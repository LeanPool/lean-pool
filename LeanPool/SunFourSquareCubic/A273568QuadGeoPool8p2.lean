/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p2 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool2` for the quad geo pool8p2 case. -/
noncomputable abbrev gPool8p2_pool2_part_0000 : BasePool := (.leaf ⟨((-4235, 1144, -8992), (7480,
    -5165, -4180), (-5120, -8492, 1331)), 2, 6, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0001 : BasePool := (.leaf ⟨((8845, 4672, -196), (-4640,
    8821, 872), (580, -680, 9965)), 2, 6, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0002 : BasePool := (.node gPool8p2_pool2_part_0000
    gPool8p2_pool2_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0003 : BasePool := (.leaf ⟨((-8845, 4292, -1856), (-4540,
    -6931, 5608), (1120, 5800, 8075)), 2, 6, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0004 : BasePool := (.leaf ⟨((-9845, -224, -1768), (-1280,
    7795,
    6140), (1240, 6268, -7699)), 2, 6, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0005 : BasePool := (.node gPool8p2_pool2_part_0003
    gPool8p2_pool2_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0006 : BasePool := (.node gPool8p2_pool2_part_0002
    gPool8p2_pool2_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0007 : BasePool := (.leaf ⟨((-7955, 2248, 5636),
    (760, 9589, -2752), (-6020, -1760, -7795)), 2, 6, 22, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0008 : BasePool := (.leaf ⟨((-7685, 3364, -5452),
    (-4820, -8645, 1460), (-4220, 3748, 8261)), 2, 6, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0009 : BasePool := (.node gPool8p2_pool2_part_0007
    gPool8p2_pool2_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0010 : BasePool := (.leaf ⟨((-4595, -4928,
    -7396), (-4640, -5771, 6728), (-7580, 6520, 365)), 2, 6, 23, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0011 : BasePool := (.leaf ⟨((6125, 7784,
    -1412), (-7880, 5845, -1960), (-700, 2312, 9709)), 2, 6, 23, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0012 : BasePool := (.node gPool8p2_pool2_part_0010
    gPool8p2_pool2_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0013 : BasePool := (.node gPool8p2_pool2_part_0009
    gPool8p2_pool2_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0014 : BasePool := (.node gPool8p2_pool2_part_0006
    gPool8p2_pool2_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0015 : BasePool := (.leaf ⟨((8315, 1508, 5356), (3380,
    -9019,
    -2708), (4420, 4060, -8005)), 2, 6, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0016 : BasePool := (.leaf ⟨((9715, -2204, -928), (-2020,
    -5485, -8120), (1280, 8072, -5771)), 2, 6, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0017 : BasePool := (.node gPool8p2_pool2_part_0015
    gPool8p2_pool2_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0018 : BasePool := (.leaf ⟨((-7435, 2696, -6128), (-6280,
    365,
    7780), (2320, 9628, 1421)), 2, 6, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0019 : BasePool := (.leaf ⟨((-3245, -6860, -6520), (-5900,
    -3923, 7064), (-7400, 6136, -2773)), 2, 6, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0020 : BasePool := (.node gPool8p2_pool2_part_0018
    gPool8p2_pool2_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0021 : BasePool := (.node gPool8p2_pool2_part_0017
    gPool8p2_pool2_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0022 : BasePool := (.leaf ⟨((9677, -1520, 2036), (2320,
    8555,
    -4640), (-1036, 4960, 8627)), 3, 2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0023 : BasePool := (.leaf ⟨((-9613, -2660, -784), (-2660,
    8045, 5320), (-784, 5320, -8437)), 3, 2, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0024 : BasePool := (.node gPool8p2_pool2_part_0022
    gPool8p2_pool2_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0025 : BasePool := (.leaf ⟨((-1421, -7780, -6128), (9628,
    365,
    -2696), (2320, -6280, 7435)), 3, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0026 : BasePool := (.leaf ⟨((8627, -4640, 2036), (-4960,
    -8555, 1520), (1036, -2320, -9677)), 3, 2, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0027 : BasePool := (.node gPool8p2_pool2_part_0025
    gPool8p2_pool2_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0028 : BasePool := (.node gPool8p2_pool2_part_0024
    gPool8p2_pool2_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0029 : BasePool := (.node gPool8p2_pool2_part_0021
    gPool8p2_pool2_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0030 : BasePool := (.node gPool8p2_pool2_part_0014
    gPool8p2_pool2_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0031 : BasePool := (.leaf ⟨((-6835, -7280, 620), (-5104,
    5365,
    6728), (-5228, 4280,
    -7379)), 3, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0032 : BasePool := (.leaf ⟨((-7669, 2320, -5992), (2192,
    9715,
    956), (6040, -580, -7955)),
    3, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0033 : BasePool := (.node gPool8p2_pool2_part_0031
    gPool8p2_pool2_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0034 : BasePool := (.leaf ⟨((-9461, 200, -3248), (1352,
    9325,
    -3364), (2960, -3620, -8845)),
    3, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0035 : BasePool := (.leaf ⟨((-6133, -5720, 5456), (-5720,
    -1555, -8060), (5456, -8060, -2317)), 3,
    2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0036 : BasePool := (.node gPool8p2_pool2_part_0034
    gPool8p2_pool2_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0037 : BasePool := (.node gPool8p2_pool2_part_0033
    gPool8p2_pool2_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0038 : BasePool := (.leaf ⟨((6349, 7220, -2768), (-7732,
    5965,
    -2176), (80, 3520,
    9365)), 3, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0039 : BasePool := (.leaf ⟨((6157, -400, 7876), (6160,
    -5995,
    -5120), (4924, 8000, -3443)),
    3, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0040 : BasePool := (.node gPool8p2_pool2_part_0038
    gPool8p2_pool2_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0041 : BasePool := (.leaf ⟨((3475, 9380, -200), (-9316,
    3475,
    1112), (1112, -200, 9941)),
    3, 2, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0042 : BasePool := (.leaf ⟨((2675, 7120, 6500), (496, 6635,
    -7472), (-9628, 2320, 1421)), 3, 2, 8,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0043 : BasePool := (.node gPool8p2_pool2_part_0041
    gPool8p2_pool2_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0044 : BasePool := (.node gPool8p2_pool2_part_0040
    gPool8p2_pool2_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0045 : BasePool := (.node gPool8p2_pool2_part_0037
    gPool8p2_pool2_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0046 : BasePool := (.leaf ⟨((-9019, -3380, 2708), (-1508,
    8315, 5356), (-4060, 4420,
    -8005)), 3, 2, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0047 : BasePool := (.leaf ⟨((8837, 3700, -2884), (260,
    5755,
    8180), (4684, -7300, 4987)),
    3, 2, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0048 : BasePool := (.node gPool8p2_pool2_part_0046
    gPool8p2_pool2_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0049 : BasePool := (.leaf ⟨((3475, 8120, -4700), (-7384,
    -725,
    -6712), (-5788, 5800,
    5741)), 3, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0050 : BasePool := (.leaf ⟨((-3083, -3760, -8744), (6160,
    -7795, 1180), (-7256, -5020,
    4717)), 3, 2, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0051 : BasePool := (.node gPool8p2_pool2_part_0049
    gPool8p2_pool2_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0052 : BasePool := (.node gPool8p2_pool2_part_0048
    gPool8p2_pool2_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0053 : BasePool := (.leaf ⟨((5555, 8320, 140), (-8224,
    5515,
    -1432),
    (-1268, 680, 9901)), 3, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0054 : BasePool := (.leaf ⟨((-7675, -6380, -700), (-2204,
    1595, 9628),
    (-6028, 7540, -2629)), 3, 2, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0055 : BasePool := (.node gPool8p2_pool2_part_0053
    gPool8p2_pool2_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0056 : BasePool := (.leaf ⟨((-5515, -680, -8320), (-8296,
    1555,
    5372), (928, 9860, -1421)), 3, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0057 : BasePool := (.leaf ⟨((2555, 9580, 1340), (-8516,
    2885,
    -4388),
    (-4588, -20, 8891)), 3, 2, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0058 : BasePool := (.node gPool8p2_pool2_part_0056
    gPool8p2_pool2_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0059 : BasePool := (.node gPool8p2_pool2_part_0055
    gPool8p2_pool2_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0060 : BasePool := (.node gPool8p2_pool2_part_0052
    gPool8p2_pool2_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0061 : BasePool := (.node gPool8p2_pool2_part_0045
    gPool8p2_pool2_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0062 : BasePool := (.node gPool8p2_pool2_part_0030
    gPool8p2_pool2_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0063 : BasePool := (.leaf ⟨((9979,
    -580, -428), (-172, -7685, 6404), (-700, -6380, -7675)), 3, 2, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0064 : BasePool := (.leaf ⟨((-8203, -5720,
    -304), (-2600, 3245, 9100), (-5104, 7540, -4147)), 3, 2, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0065 : BasePool := (.node gPool8p2_pool2_part_0063
    gPool8p2_pool2_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0066 : BasePool := (.leaf ⟨((4147,
    6380, 6496), (8980, -4045, -1760), (1504, 6560, -7403)), 3, 2, 22, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0067 : BasePool := (.leaf ⟨((5051, 8620,
    -532), (-5732, 2885, -7676), (-6460, 4180, 6395)), 3, 2, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0068 : BasePool := (.node gPool8p2_pool2_part_0066
    gPool8p2_pool2_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0069 : BasePool := (.node gPool8p2_pool2_part_0065
    gPool8p2_pool2_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0070 : BasePool := (.leaf ⟨((5755, 8180, -260), (5596,
    -4165,
    -7172), (-5972, 3980, -6971)), 3, 2, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0071 : BasePool := (.leaf ⟨((-8075, 1880, -5600), (4376,
    8275,
    -3532), (3968, -5300, -7501)), 3, 2, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0072 : BasePool := (.node gPool8p2_pool2_part_0070
    gPool8p2_pool2_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0073 : BasePool := (.leaf ⟨((301, -5320, -8468), (9368,
    3115,
    -1624), (3500, -7880, 5075)), 3, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0074 : BasePool := (.leaf ⟨((-6971, 260, -7172), (5972,
    5755,
    -5596), (3980, -8180, -4165)), 3, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0075 : BasePool := (.node gPool8p2_pool2_part_0073
    gPool8p2_pool2_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0076 : BasePool := (.node gPool8p2_pool2_part_0072
    gPool8p2_pool2_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0077 : BasePool := (.node gPool8p2_pool2_part_0069
    gPool8p2_pool2_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0078 : BasePool := (.leaf ⟨((-1165, -9920, -580), (6944,
    -395,
    -7192), (7108, -1240, 6931)), 3, 3,
    5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0079 : BasePool := (.leaf ⟨((9605, 580, -2740), (-1324,
    -7685,
    -6268), (-2468, 6380, -7301)), 3, 3, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0080 : BasePool := (.node gPool8p2_pool2_part_0078
    gPool8p2_pool2_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0081 : BasePool := (.leaf ⟨((-5261, -2080, -8252), (-6752,
    -4885, 5536), (-5180, 8480, 1165)), 3, 3,
    6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0082 : BasePool := (.leaf ⟨((9589, 200, 2848), (-2552,
    5075,
    8236), (-1280, -8620, 4915)), 3, 3, 8,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0083 : BasePool := (.node gPool8p2_pool2_part_0081
    gPool8p2_pool2_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0084 : BasePool := (.node gPool8p2_pool2_part_0080
    gPool8p2_pool2_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0085 : BasePool := (.leaf ⟨((7829, 2080, -5872), (928,
    -9715,
    -2204), (-6160, 1180, -7795)),
    3, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0086 : BasePool := (.leaf ⟨((-4597, -7280, 5096), (7280,
    205,
    6860), (-5096, 6860, 5203)), 3, 3,
    10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0087 : BasePool := (.node gPool8p2_pool2_part_0085
    gPool8p2_pool2_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0088 : BasePool := (.leaf ⟨((-5771, 1280, -8072), (928,
    -9715,
    -2204), (-8120, -2020, 5485)), 3,
    3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0089 : BasePool := (.leaf ⟨((5645, 580, 8240), (2236,
    -9715,
    -848), (7952, 2320, -5611)), 3, 3, 14,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0090 : BasePool := (.node gPool8p2_pool2_part_0088
    gPool8p2_pool2_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0091 : BasePool := (.node gPool8p2_pool2_part_0087
    gPool8p2_pool2_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0092 : BasePool := (.node gPool8p2_pool2_part_0084
    gPool8p2_pool2_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0093 : BasePool := (.node gPool8p2_pool2_part_0077
    gPool8p2_pool2_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0094 : BasePool := (.leaf ⟨((8525, -4880, -1900), (-5104,
    -8555, -928),
    (-1172, 1760, -9779)), 3, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0095 : BasePool := (.leaf ⟨((1477, 6380, 7564), (9860,
    -1595,
    -580), (836,
    7540, -6523)), 3, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0096 : BasePool := (.node gPool8p2_pool2_part_0094
    gPool8p2_pool2_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0097 : BasePool := (.leaf ⟨((-9005, -4180, 1240), (3476,
    -5165, 7832),
    (-2632, 7480, 6101)), 3, 3, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0098 : BasePool := (.leaf ⟨((2477, 3160, 9164), (-3160,
    9205,
    -2320), (-9164,
    -2320, 3277)), 3, 3, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0099 : BasePool := (.node gPool8p2_pool2_part_0097
    gPool8p2_pool2_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0100 : BasePool := (.node gPool8p2_pool2_part_0096
    gPool8p2_pool2_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0101 : BasePool := (.leaf ⟨((9197, -1340, 3704), (-580,
    8845,
    4640),
    (-3896, -4480, 8053)), 3, 3, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0102 : BasePool := (.leaf ⟨((-5515, -6080, 5720), (5536,
    -7795, -2948),
    (6248, 1540, 7661)), 3, 3, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0103 : BasePool := (.node gPool8p2_pool2_part_0101
    gPool8p2_pool2_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0104 : BasePool := (.leaf ⟨((-6061, -2552, -7540), (-440,
    -9355,
    3520), (-7948, 2464, 5555)), 3, 4, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0105 : BasePool := (.leaf ⟨((-9845, -1240, -1280), (-1768,
    7699, 6140),
    (224, 6268, -7795)), 3, 4, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0106 : BasePool := (.node gPool8p2_pool2_part_0104
    gPool8p2_pool2_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0107 : BasePool := (.node gPool8p2_pool2_part_0103
    gPool8p2_pool2_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0108 : BasePool := (.node gPool8p2_pool2_part_0100
    gPool8p2_pool2_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0109 : BasePool := (.leaf ⟨((8149, -3832, 4360),
    (5800, 5075, -6380), (232, 7724, 6355)), 3, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0110 : BasePool := (.leaf ⟨((-7237, -6884, -580), (1516,
    -763, -9860), (6740, -7220, 1595)), 3, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0111 : BasePool := (.node gPool8p2_pool2_part_0109
    gPool8p2_pool2_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0112 : BasePool := (.leaf ⟨((-9605, 1940, 2020), (2428,
    2171, 9460), (1396, 9572, -2555)), 3, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0113 : BasePool := (.leaf ⟨((-8315, 4820, -2780), (3452,
    8389,
    4220), (4364, 2548, -8635)), 3, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0114 : BasePool := (.node gPool8p2_pool2_part_0112
    gPool8p2_pool2_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0115 : BasePool := (.node gPool8p2_pool2_part_0111
    gPool8p2_pool2_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0116 : BasePool := (.leaf ⟨((9205, 560, 3880), (3568,
    -5299, -7700), (1624, 8468, -5075)), 3, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0117 : BasePool := (.leaf ⟨((8917, -3256, 3160), (1256,
    8467,
    5180), (-4360, -4220, 7955)), 3, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0118 : BasePool := (.node gPool8p2_pool2_part_0116
    gPool8p2_pool2_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0119 : BasePool := (.leaf ⟨((-9101, 2768, 3100), (-3440,
    -9205, -1880), (2332, -2776, 9325)), 3, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0120 : BasePool := (.leaf ⟨((-6955, -7160, 680), (7192,
    -6931,
    580), (56, 892, 9965)), 3, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0121 : BasePool := (.node gPool8p2_pool2_part_0119
    gPool8p2_pool2_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0122 : BasePool := (.node gPool8p2_pool2_part_0118
    gPool8p2_pool2_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0123 : BasePool := (.node gPool8p2_pool2_part_0115
    gPool8p2_pool2_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0124 : BasePool := (.node gPool8p2_pool2_part_0108
    gPool8p2_pool2_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0125 : BasePool := (.node gPool8p2_pool2_part_0093
    gPool8p2_pool2_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0126 : BasePool := (.node gPool8p2_pool2_part_0062
    gPool8p2_pool2_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0127 : BasePool := (.leaf ⟨((3643, 6476, 6700), (4676,
    -7493,
    4700), (8060, 1420, -5755)), 3, 4, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0128 : BasePool := (.leaf ⟨((-3947, -8704, -2960), (-8896,
    2803, 3620), (-2320, 4060, -8845)), 3, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0129 : BasePool := (.node gPool8p2_pool2_part_0127
    gPool8p2_pool2_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0130 : BasePool := (.leaf ⟨((2699, 5368, 8000), (-200,
    -8275,
    5620), (9632, -1676, -2125)), 3, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0131 : BasePool := (.leaf ⟨((-3259, -4388, -8380), (3500,
    7675, -5380), (8788, -4684, -965)), 3, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0132 : BasePool := (.node gPool8p2_pool2_part_0130
    gPool8p2_pool2_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0133 : BasePool := (.node gPool8p2_pool2_part_0129
    gPool8p2_pool2_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0134 : BasePool := (.leaf ⟨((-8909, 2912, -3500), (4480,
    4235,
    -7880), (-812, -8584, -5075)), 3, 4, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0135 : BasePool := (.leaf ⟨((-4915, -1280, -8620), (2848,
    -9589, -200), (-8236, -2552, 5075)), 3, 4, 15,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0136 : BasePool := (.node gPool8p2_pool2_part_0134
    gPool8p2_pool2_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0137 : BasePool := (.leaf ⟨((7571, 3172, 5720), (-6500,
    2675,
    7120), (728, -9104, 4085)), 3, 4, 15,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0138 : BasePool := (.leaf ⟨((-9965, -580, -680), (-892,
    6931,
    7160), (56, 7192, -6955)), 3, 4, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0139 : BasePool := (.node gPool8p2_pool2_part_0137
    gPool8p2_pool2_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0140 : BasePool := (.node gPool8p2_pool2_part_0136
    gPool8p2_pool2_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0141 : BasePool := (.node gPool8p2_pool2_part_0133
    gPool8p2_pool2_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0142 : BasePool := (.leaf ⟨((6587, 5884, 4700), (1684,
    -7237,
    6700), (7340, -3620, -5755)),
    3, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0143 : BasePool := (.leaf ⟨((-4997, -7204, -4820), (-6796,
    -197, 7340), (-5380, 6940, -4795)), 3,
    4, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0144 : BasePool := (.node gPool8p2_pool2_part_0142
    gPool8p2_pool2_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0145 : BasePool := (.leaf ⟨((9325, 200, -3620), (1352,
    -9461,
    2960), (-3364, -3248, -8845)),
    3, 4, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0146 : BasePool := (.leaf ⟨((-1613, -8716, -4640), (-9716,
    563, 2320), (-1760, 4880, -8555)), 3,
    4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0147 : BasePool := (.node gPool8p2_pool2_part_0145
    gPool8p2_pool2_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0148 : BasePool := (.node gPool8p2_pool2_part_0144
    gPool8p2_pool2_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0149 : BasePool := (.leaf ⟨((5491, 6212, -5600), (6460,
    -7405,
    -1880), (-5312, -2584,
    -8075)), 3, 4, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0150 : BasePool := (.leaf ⟨((8075, 5800, -1120), (3352,
    -6061,
    -7220), (-4864, 5452,
    -6835)), 3, 4, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0151 : BasePool := (.node gPool8p2_pool2_part_0149
    gPool8p2_pool2_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0152 : BasePool := (.leaf ⟨((6667, 5744, -4760), (-944,
    -5683,
    -8180), (-7400,
    5900, -3245)), 3, 4, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0153 : BasePool := (.leaf ⟨((9395, 2740, -2080), (-332,
    -5299,
    -8480), (-3424,
    8032, -4885)), 3, 4, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0154 : BasePool := (.node gPool8p2_pool2_part_0152
    gPool8p2_pool2_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0155 : BasePool := (.node gPool8p2_pool2_part_0151
    gPool8p2_pool2_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0156 : BasePool := (.node gPool8p2_pool2_part_0148
    gPool8p2_pool2_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0157 : BasePool := (.node gPool8p2_pool2_part_0141
    gPool8p2_pool2_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0158 : BasePool := (.leaf ⟨((-6707, 3476, -6560),
    (5524, 8243, -1280), (4960, -4480, -7445)), 3, 4, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0159 : BasePool := (.leaf ⟨((7795, -4708, 4144), (3940,
    8819, 2608), (-4880, -400, 8725)), 3, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0160 : BasePool := (.node gPool8p2_pool2_part_0158
    gPool8p2_pool2_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0161 : BasePool := (.leaf ⟨((-3245, -9400, -1100),
    (-9160, 2827, 2864), (-2380, 1936, -9523)), 3, 6, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0162 : BasePool := (.leaf ⟨((9395, 2080, -2740), (-640,
    -6773, -7336), (-3380, 7064, -6227)), 3, 6, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0163 : BasePool := (.node gPool8p2_pool2_part_0161
    gPool8p2_pool2_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0164 : BasePool := (.node gPool8p2_pool2_part_0160
    gPool8p2_pool2_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0165 : BasePool := (.leaf ⟨((-9395, 3440,
    -20), (-2320, -6293, 7424), (2540, 6976, 6707)), 3, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0166 : BasePool := (.leaf ⟨((-3595, 6040, -7120),
    (8680, 4973, -164), (3440, -6236, -7027)), 3, 6, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0167 : BasePool := (.node gPool8p2_pool2_part_0165
    gPool8p2_pool2_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0168 : BasePool := (.leaf ⟨((8725, -3664, -3248),
    (-4880, -5965, -6380), (400, 7148, -6989)), 3, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0169 : BasePool := (.leaf ⟨((8845, -2320, 4060), (3760,
    8693, -3224), (-2780, 4376, 8557)), 3, 6, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0170 : BasePool := (.node gPool8p2_pool2_part_0168
    gPool8p2_pool2_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0171 : BasePool := (.node gPool8p2_pool2_part_0167
    gPool8p2_pool2_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0172 : BasePool := (.node gPool8p2_pool2_part_0164
    gPool8p2_pool2_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0173 : BasePool := (.leaf ⟨((5965,
    -1516, 7888), (-6380, 5075, 5800), (-4880, -8488, 2059)), 3, 6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0174 : BasePool := (.leaf ⟨((5845, 7880,
    1960), (40, 2387, -9716), (-8120, 5684, 1363)), 3, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0175 : BasePool := (.node gPool8p2_pool2_part_0173
    gPool8p2_pool2_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0176 : BasePool := (.leaf ⟨((-5845, 3160,
    -7480), (6520, -3667, -6644), (-4840, -8756, 83)), 3, 6, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0177 : BasePool := (.leaf ⟨((-4205, -4060,
    -8120), (-8540, -1267, 5056), (-3080, 9056, -2933)), 3, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0178 : BasePool := (.node gPool8p2_pool2_part_0176
    gPool8p2_pool2_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0179 : BasePool := (.node gPool8p2_pool2_part_0175
    gPool8p2_pool2_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0180 : BasePool := (.leaf ⟨((-3955, -9020, 1760), (9020,
    -3443, 2624), (-1760, 2624, 9493)), 3, 6, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0181 : BasePool := (.leaf ⟨((8725, -2608, 4144), (-400,
    -8819,
    -4708), (4880, 3940, -7795)), 3, 6, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0182 : BasePool := (.node gPool8p2_pool2_part_0180
    gPool8p2_pool2_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0183 : BasePool := (.leaf ⟨((-5075, -8404, -1928), (6380,
    -5165, 5720), (-5800, 1672, 7979)), 3, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0184 : BasePool := (.leaf ⟨((-9205, 3568, -1624), (-560,
    -5299, -8468), (-3880, -7700, 5075)), 3, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0185 : BasePool := (.node gPool8p2_pool2_part_0183
    gPool8p2_pool2_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0186 : BasePool := (.node gPool8p2_pool2_part_0182
    gPool8p2_pool2_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0187 : BasePool := (.node gPool8p2_pool2_part_0179
    gPool8p2_pool2_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0188 : BasePool := (.node gPool8p2_pool2_part_0172
    gPool8p2_pool2_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0189 : BasePool := (.node gPool8p2_pool2_part_0157
    gPool8p2_pool2_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0190 : BasePool := (.leaf ⟨((-9845, -280, -1760), (1240,
    -8173, -5636),
    (-1280, -5764, 8077)), 3, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0191 : BasePool := (.leaf ⟨((-205, -8624, -5068), (7280,
    -3605, 5840),
    (-6860, -3568, 6349)), 3, 6, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0192 : BasePool := (.node gPool8p2_pool2_part_0190
    gPool8p2_pool2_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0193 : BasePool := (.leaf ⟨((7675, -4684, -4388), (5380,
    965,
    8380), (-3500, -8788, 3259)), 3, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0194 : BasePool := (.leaf ⟨((8275, -5368, -1676), (-200,
    2699,
    -9632), (5620, 8000, 2125)), 3, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0195 : BasePool := (.node gPool8p2_pool2_part_0193
    gPool8p2_pool2_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0196 : BasePool := (.node gPool8p2_pool2_part_0192
    gPool8p2_pool2_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0197 : BasePool := (.leaf ⟨((-1595, -7540, -6380),
    (580, -6523, 7564), (-9860, 836, 1477)), 3, 6, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0198 : BasePool := (.leaf ⟨((4595, 7216, -5188), (-3280,
    6805, 6560), (8260, -1312, 5491)), 3, 6, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0199 : BasePool := (.node gPool8p2_pool2_part_0197
    gPool8p2_pool2_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0200 : BasePool := (.leaf ⟨((7885, -5452, -2864),
    (2380, 6989, -6752), (5680, 4640, 6805)), 3, 6, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0201 : BasePool := (.leaf ⟨((-6955, 2584, -6712), (-5320,
    4435, 7220), (4840, 8588, -1709)), 3, 6, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0202 : BasePool := (.node gPool8p2_pool2_part_0200
    gPool8p2_pool2_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0203 : BasePool := (.node gPool8p2_pool2_part_0199
    gPool8p2_pool2_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0204 : BasePool := (.node gPool8p2_pool2_part_0196
    gPool8p2_pool2_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0205 : BasePool := (.leaf ⟨((2605,
    5048, 8236), (-9640, 811, 2552), (620, -8600, 5075)), 3, 6, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0206 : BasePool := (.leaf ⟨((-7795, 6160,
    -1180), (-3760, -3083, 8744), (5020, 7256, 4717)), 3, 6, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0207 : BasePool := (.node gPool8p2_pool2_part_0205
    gPool8p2_pool2_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0208 : BasePool := (.leaf ⟨((5125,
    4292, 7444), (1900, -9019, 3892), (8380, -580, -5435)), 3, 6, 23, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0209 : BasePool := (.leaf ⟨((2555, 1396,
    9572), (-2020, -9605, 1940), (9460, -2428, -2171)), 3, 6, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0210 : BasePool := (.node gPool8p2_pool2_part_0208
    gPool8p2_pool2_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0211 : BasePool := (.node gPool8p2_pool2_part_0207
    gPool8p2_pool2_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0212 : BasePool := (.leaf ⟨((-9005, -4360, -20), (2600,
    -5333,
    -8056), (3500, -7256, 5933)), 3, 6, 24, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0213 : BasePool := (.leaf ⟨((10005, 0, 0), (0, 10005, 0),
    (0,
    0, 10005)), 0, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0214 : BasePool := (.node gPool8p2_pool2_part_0212
    gPool8p2_pool2_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0215 : BasePool := (.leaf ⟨((-1305, 9570,
    2610), (6090, -1305, 7830), (7830, 2610, -5655)), 0, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0216 : BasePool := (.leaf ⟨((-7337, 6670, 1334),
    (-1334, -3335, 9338), (6670, 6670, 3335)), 2, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0217 : BasePool := (.node gPool8p2_pool2_part_0215
    gPool8p2_pool2_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0218 : BasePool := (.node gPool8p2_pool2_part_0214
    gPool8p2_pool2_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0219 : BasePool := (.node gPool8p2_pool2_part_0211
    gPool8p2_pool2_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0220 : BasePool := (.node gPool8p2_pool2_part_0204
    gPool8p2_pool2_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0221 : BasePool := (.leaf ⟨((7245, 0, 6900), (0, -10005,
    0),
    (6900, 0, -7245)), 0, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0222 : BasePool := (.leaf ⟨((1035, -5520,
    -8280), (-5520, -7245, 4140), (-8280, 4140, -3795)), 0, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0223 : BasePool := (.node gPool8p2_pool2_part_0221
    gPool8p2_pool2_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0224 : BasePool := (.leaf ⟨((8555,
    4640, -2320), (-4640, 8845, 580), (2320, 580, 9715)), 1, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0225 : BasePool := (.leaf ⟨((8555, 2320,
    4640), (-2320, 9715, -580), (-4640, -580, 8845)), 3, 0, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0226 : BasePool := (.node gPool8p2_pool2_part_0224
    gPool8p2_pool2_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0227 : BasePool := (.node gPool8p2_pool2_part_0223
    gPool8p2_pool2_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0228 : BasePool := (.leaf ⟨((-7685, 6380, 580), (-580,
    -1595,
    9860), (6380, 7540, 1595)), 3, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0229 : BasePool := (.leaf ⟨((-5075,
    8120, -2900), (-5800, -725, 8120), (6380, 5800, 5075)), 3, 0, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0230 : BasePool := (.node gPool8p2_pool2_part_0228
    gPool8p2_pool2_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0231 : BasePool := (.leaf ⟨((-5075,
    2900, 8120), (-6380, 5075, -5800), (-5800, -8120, -725)), 4, 0, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0232 : BasePool := (.leaf ⟨((-7685, -580,
    6380), (-6380, 1595, -7540), (-580, -9860, -1595)), 4, 0, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0233 : BasePool := (.node gPool8p2_pool2_part_0231
    gPool8p2_pool2_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0234 : BasePool := (.node gPool8p2_pool2_part_0230
    gPool8p2_pool2_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0235 : BasePool := (.node gPool8p2_pool2_part_0227
    gPool8p2_pool2_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0236 : BasePool := (.leaf ⟨((8855, 4370, 1610), (-3910,
    8855,
    -2530), (-2530, 1610, 9545)), 1, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0237 : BasePool := (.leaf ⟨((3335, -6670, -6670), (230,
    -7015,
    7130), (-9430, -2530, -2185)), 1, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0238 : BasePool := (.node gPool8p2_pool2_part_0236
    gPool8p2_pool2_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0239 : BasePool := (.leaf ⟨((9545, -2530, -1610), (1610,
    8855,
    -4370), (2530, 3910, 8855)), 2, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0240 : BasePool := (.leaf ⟨((8855, 4370, -1610), (-3910,
    8855,
    2530), (2530, -1610, 9545)), 2, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0241 : BasePool := (.node gPool8p2_pool2_part_0239
    gPool8p2_pool2_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0242 : BasePool := (.node gPool8p2_pool2_part_0238
    gPool8p2_pool2_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0243 : BasePool := (.leaf ⟨((4025, -8050, -4370), (-5750,
    1495, -8050), (7130, 5750, -4025)), 2, 0, 0,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0244 : BasePool := (.leaf ⟨((1495, -8050, -5750), (5750,
    -4025, 7130), (-8050, -4370, 4025)), 3, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0245 : BasePool := (.node gPool8p2_pool2_part_0243
    gPool8p2_pool2_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0246 : BasePool := (.leaf ⟨((8855, 3910, -2530), (-4370,
    8855,
    -1610), (1610, 2530, 9545)), 3, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0247 : BasePool := (.leaf ⟨((8855, 2530, -3910), (-1610,
    9545,
    2530), (4370, -1610, 8855)), 3, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0248 : BasePool := (.node gPool8p2_pool2_part_0246
    gPool8p2_pool2_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0249 : BasePool := (.node gPool8p2_pool2_part_0245
    gPool8p2_pool2_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0250 : BasePool := (.node gPool8p2_pool2_part_0242
    gPool8p2_pool2_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0251 : BasePool := (.node gPool8p2_pool2_part_0235
    gPool8p2_pool2_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0252 : BasePool := (.node gPool8p2_pool2_part_0220
    gPool8p2_pool2_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0253 : BasePool := (.node gPool8p2_pool2_part_0189
    gPool8p2_pool2_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0254 : BasePool := (.node gPool8p2_pool2_part_0126
    gPool8p2_pool2_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0255 : BasePool := (.leaf ⟨((-9657, 174, -2610), (-2610,
    -1305,
    9570), (-174, 9918, 1305)), 0, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0256 : BasePool := (.leaf ⟨((-8439, -4698, 2610), (4698,
    -4089, 7830),
    (-2610, 7830, 5655)), 0, 4, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0257 : BasePool := (.node gPool8p2_pool2_part_0255
    gPool8p2_pool2_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0258 : BasePool := (.leaf ⟨((5481, 5742, -6090), (2958,
    5481,
    7830),
    (7830, -6090, 1305)), 0, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0259 : BasePool := (.leaf ⟨((-6003, 5520, -5796), (0, 7245,
    6900), (8004,
    4140, -4347)), 0, 3, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0260 : BasePool := (.node gPool8p2_pool2_part_0258
    gPool8p2_pool2_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0261 : BasePool := (.node gPool8p2_pool2_part_0257
    gPool8p2_pool2_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0262 : BasePool := (.leaf ⟨((3795, -1656, -9108), (8280,
    -3795,
    4140), (-4140, -9108, -69)), 0, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0263 : BasePool := (.leaf ⟨((-7245, -4140, -5520), (6900,
    -4347,
    -5796), (0, -8004, 6003)), 0, 5, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0264 : BasePool := (.node gPool8p2_pool2_part_0262
    gPool8p2_pool2_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0265 : BasePool := (.leaf ⟨((-1035, -552, 9936), (8280,
    -5589,
    552), (5520, 8280, 1035)), 0, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0266 : BasePool := (.leaf ⟨((4347, 5796, -6900), (-8004,
    6003,
    0),
    (4140, 5520, 7245)), 0, 1, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0267 : BasePool := (.node gPool8p2_pool2_part_0265
    gPool8p2_pool2_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0268 : BasePool := (.node gPool8p2_pool2_part_0264
    gPool8p2_pool2_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0269 : BasePool := (.node gPool8p2_pool2_part_0261
    gPool8p2_pool2_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0270 : BasePool := (.leaf ⟨((-6003, 5796, 5520),
    (-8004, -4347, -4140), (0, -6900, 7245)), 0, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0271 : BasePool := (.leaf ⟨((-2871, 9570, 522), (2610,
    1305, -9570), (-9222, -2610, -2871)), 0, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0272 : BasePool := (.node gPool8p2_pool2_part_0270
    gPool8p2_pool2_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0273 : BasePool := (.leaf ⟨((1305, -6090, -7830),
    (-7830, -5481, 2958), (-6090, 5742, -5481)), 0, 6, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0274 : BasePool := (.leaf ⟨((-3795, -4140, 8280),
    (9108, -69, 4140), (-1656, 9108, 3795)), 0, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0275 : BasePool := (.node gPool8p2_pool2_part_0273
    gPool8p2_pool2_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0276 : BasePool := (.node gPool8p2_pool2_part_0272
    gPool8p2_pool2_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0277 : BasePool := (.leaf ⟨((7245, 1932,
    -6624), (4140, -8901, 1932), (-5520, -4140, -7245)), 0, 5, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0278 : BasePool := (.leaf ⟨((-1035, 552, 9936),
    (-8280, -5589, -552), (5520, -8280, 1035)), 0, 5, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0279 : BasePool := (.node gPool8p2_pool2_part_0277
    gPool8p2_pool2_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0280 : BasePool := (.leaf ⟨((-8763, 2484,
    -4140), (2484, -5037, -8280), (-4140, -8280, 3795)), 0, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0281 : BasePool := (.leaf ⟨((6873, 2610,
    -6786), (-6786, 5655, -4698), (2610, 7830, 5655)), 0, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0282 : BasePool := (.node gPool8p2_pool2_part_0280
    gPool8p2_pool2_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0283 : BasePool := (.node gPool8p2_pool2_part_0279
    gPool8p2_pool2_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0284 : BasePool := (.node gPool8p2_pool2_part_0276
    gPool8p2_pool2_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0285 : BasePool := (.node gPool8p2_pool2_part_0269
    gPool8p2_pool2_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0286 : BasePool := (.leaf ⟨((-5075, 6380, -5800), (-8236,
    -1595, 5452), (2552, 7540, 6061)), 4, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0287 : BasePool := (.leaf ⟨((-9541, -2900, -812), (812,
    -5075,
    8584), (-2900, 8120, 5075)), 4, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0288 : BasePool := (.node gPool8p2_pool2_part_0286
    gPool8p2_pool2_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0289 : BasePool := (.leaf ⟨((6293, 2320, -7424), (-2320,
    -8555, -4640), (-7424, 4640, -4843)), 4, 3, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0290 : BasePool := (.leaf ⟨((-8555, 4640, -2320), (-4640,
    -4843, 7424), (2320, 7424, 6293)), 4, 6, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0291 : BasePool := (.node gPool8p2_pool2_part_0289
    gPool8p2_pool2_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0292 : BasePool := (.node gPool8p2_pool2_part_0288
    gPool8p2_pool2_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0293 : BasePool := (.leaf ⟨((-1595, 9860, -580), (580,
    -493,
    -9976), (-9860, -1624, -493)), 4, 6,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0294 : BasePool := (.leaf ⟨((-5075, 8468, -1624), (-2900,
    -3451, -8932), (-8120, -4060, 4205)), 4, 6, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0295 : BasePool := (.node gPool8p2_pool2_part_0293
    gPool8p2_pool2_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0296 : BasePool := (.leaf ⟨((-9715, -580, -2320), (-2204,
    -1595, 9628), (-928, 9860, 1421)), 1, 2, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0297 : BasePool := (.leaf ⟨((3973, -8236, -4060), (-9164,
    -3277, -2320), (580, 4640, -8845)), 4, 1, 23,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0298 : BasePool := (.node gPool8p2_pool2_part_0296
    gPool8p2_pool2_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0299 : BasePool := (.node gPool8p2_pool2_part_0295
    gPool8p2_pool2_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0300 : BasePool := (.node gPool8p2_pool2_part_0292
    gPool8p2_pool2_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0301 : BasePool := (.leaf ⟨((-8845, -4640, 580), (-3248,
    6989,
    6380), (-3364, 5452,
    -7685)), 4, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0302 : BasePool := (.leaf ⟨((-5075, -5800, 6380), (-7192,
    6931, 580), (-4756, -4292,
    -7685)), 4, 4, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0303 : BasePool := (.node gPool8p2_pool2_part_0301
    gPool8p2_pool2_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0304 : BasePool := (.leaf ⟨((-5075, 8584, -812), (8120,
    5075,
    2900), (2900, 812,
    -9541)), 1, 6, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0305 : BasePool := (.leaf ⟨((-3277, 2320, 9164), (4640,
    8845,
    -580), (-8236, 4060, -3973)),
    3, 2, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0306 : BasePool := (.node gPool8p2_pool2_part_0304
    gPool8p2_pool2_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0307 : BasePool := (.node gPool8p2_pool2_part_0303
    gPool8p2_pool2_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0308 : BasePool := (.leaf ⟨((-5365, 8120, 2320), (-3016,
    725,
    -9512), (-7888,
    -5800, 2059)), 2, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0309 : BasePool := (.leaf ⟨((3973, -580, -9164), (-4060,
    8845,
    -2320), (8236, 4640,
    3277)), 3, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0310 : BasePool := (.node gPool8p2_pool2_part_0308
    gPool8p2_pool2_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0311 : BasePool := (.leaf ⟨((-1421, 9860, 928), (9628,
    1595,
    -2204), (-2320, 580,
    -9715)), 3, 3, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0312 : BasePool := (.leaf ⟨((7685, 4756, 4292), (6380,
    -5075,
    -5800), (-580, 7192,
    -6931)), 3, 6, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0313 : BasePool := (.node gPool8p2_pool2_part_0311
    gPool8p2_pool2_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0314 : BasePool := (.node gPool8p2_pool2_part_0310
    gPool8p2_pool2_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0315 : BasePool := (.node gPool8p2_pool2_part_0307
    gPool8p2_pool2_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0316 : BasePool := (.node gPool8p2_pool2_part_0300
    gPool8p2_pool2_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0317 : BasePool := (.node gPool8p2_pool2_part_0285
    gPool8p2_pool2_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0318 : BasePool := (.leaf ⟨((725, 232, -9976),
    (-5800, 8149, -232), (8120, 5800, 725)), 3, 6, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0319 : BasePool := (.leaf ⟨((-9715, -1856, 1508), (-2320,
    8845, -4060), (-580, -4292, -9019)), 3, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0320 : BasePool := (.node gPool8p2_pool2_part_0318
    gPool8p2_pool2_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0321 : BasePool := (.leaf ⟨((-8555, -928, -5104),
    (-4640, 5771, 6728), (2320, 8120, -5365)), 4, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0322 : BasePool := (.leaf ⟨((-9715, -1856, -1508),
    (-2320, 8845, 4060), (580, 4292, -9019)), 4, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0323 : BasePool := (.node gPool8p2_pool2_part_0321
    gPool8p2_pool2_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0324 : BasePool := (.node gPool8p2_pool2_part_0320
    gPool8p2_pool2_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0325 : BasePool := (.leaf ⟨((-5075,
    -1624, 8468), (-8120, 4205, -4060), (-2900, -8932, -3451)), 4, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0326 : BasePool := (.leaf ⟨((1595,
    -5452, -8236), (7540, 6061, -2552), (6380, -5800, 5075)), 1, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0327 : BasePool := (.node gPool8p2_pool2_part_0325
    gPool8p2_pool2_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0328 : BasePool := (.leaf ⟨((5771,
    6728, -4640), (-8120, 5365, -2320), (928, 5104, 8555)), 2, 1, 21, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0329 : BasePool := (.leaf ⟨((-5075, -2900,
    8120), (812, -9541, -2900), (8584, -812, 5075)), 2, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0330 : BasePool := (.node gPool8p2_pool2_part_0328
    gPool8p2_pool2_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0331 : BasePool := (.node gPool8p2_pool2_part_0327
    gPool8p2_pool2_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0332 : BasePool := (.node gPool8p2_pool2_part_0324
    gPool8p2_pool2_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0333 : BasePool := (.leaf ⟨((6061, -5452, 5800), (-7540,
    -1595, 6380), (-2552, -8236, -5075)), 3, 1, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0334 : BasePool := (.leaf ⟨((-6931, -4292, -5800), (580,
    7685,
    -6380), (7192, -4756, -5075)), 3, 4, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0335 : BasePool := (.node gPool8p2_pool2_part_0333
    gPool8p2_pool2_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0336 : BasePool := (.leaf ⟨((-9541, -812, 2900), (2900,
    -5075,
    8120), (812, 8584, 5075)), 3, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0337 : BasePool := (.leaf ⟨((8775, -3870, 2850), (3630,
    9225,
    1350), (-3150, -150, 9495)), 0, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0338 : BasePool := (.node gPool8p2_pool2_part_0336
    gPool8p2_pool2_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0339 : BasePool := (.node gPool8p2_pool2_part_0335
    gPool8p2_pool2_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0340 : BasePool := (.leaf ⟨((4455, 2010, -8730), (6570,
    5895,
    4710), (6090, -7830, 1305)), 0, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0341 : BasePool := (.leaf ⟨((-8855, -1334, -4462), (3910,
    -7337, -5566), (-2530, -6670, 7015)), 2, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0342 : BasePool := (.node gPool8p2_pool2_part_0340
    gPool8p2_pool2_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0343 : BasePool := (.leaf ⟨((7015, 1978, 6854), (-230,
    -9545,
    2990), (7130, -2254, -6647)), 2, 5, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0344 : BasePool := (.leaf ⟨((-9715, -1508, 1856), (580,
    -9019,
    -4292), (2320, -4060, 8845)), 3, 5, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0345 : BasePool := (.node gPool8p2_pool2_part_0343
    gPool8p2_pool2_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0346 : BasePool := (.node gPool8p2_pool2_part_0342
    gPool8p2_pool2_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0347 : BasePool := (.node gPool8p2_pool2_part_0339
    gPool8p2_pool2_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0348 : BasePool := (.node gPool8p2_pool2_part_0332
    gPool8p2_pool2_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0349 : BasePool := (.leaf ⟨((-1595, 9860, 580), (580, -493,
    9976), (9860, 1624, -493)), 3,
    5, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0350 : BasePool := (.leaf ⟨((-9495, -1470, 2790), (2610,
    1305,
    9570), (-1770, 9810, -855)), 0, 0, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0351 : BasePool := (.node gPool8p2_pool2_part_0349
    gPool8p2_pool2_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0352 : BasePool := (.leaf ⟨((1305, -9870, 990), (2610,
    1305,
    9570), (-9570, -990, 2745)), 0, 0, 14,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0353 : BasePool := (.leaf ⟨((855, 9570, 2790), (9810,
    -1305,
    1470), (1770, 2610, -9495)), 0, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0354 : BasePool := (.node gPool8p2_pool2_part_0352
    gPool8p2_pool2_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0355 : BasePool := (.node gPool8p2_pool2_part_0351
    gPool8p2_pool2_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0356 : BasePool := (.leaf ⟨((-8505, -5250, -450), (450,
    -1575,
    9870), (-5250, 8370, 1575)), 0, 0,
    23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0357 : BasePool := (.leaf ⟨((9705, 2430, 90), (-1890, 7305,
    6570), (1530, -6390, 7545)), 0, 0, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0358 : BasePool := (.node gPool8p2_pool2_part_0356
    gPool8p2_pool2_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0359 : BasePool := (.leaf ⟨((9545, 230, 2990), (-1978,
    -7015,
    6854), (2254, -7130, -6647)), 1, 3, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0360 : BasePool := (.leaf ⟨((7305, -2430, 6390), (1890,
    9705,
    1530), (-6570, 90, 7545)), 0, 0, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0361 : BasePool := (.node gPool8p2_pool2_part_0359
    gPool8p2_pool2_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0362 : BasePool := (.node gPool8p2_pool2_part_0358
    gPool8p2_pool2_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0363 : BasePool := (.node gPool8p2_pool2_part_0355
    gPool8p2_pool2_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0364 : BasePool := (.leaf ⟨((-3465, 6930, 6330), (-1470,
    -7065, 6930), (9270, 1470, 3465)), 0, 0,
    4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0365 : BasePool := (.leaf ⟨((-5895, 7830, 2010), (-4710,
    -1305, -8730), (-6570, -6090, 4455)), 0, 0, 8,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0366 : BasePool := (.node gPool8p2_pool2_part_0364
    gPool8p2_pool2_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0367 : BasePool := (.leaf ⟨((-3335, 6670, 6670), (5474,
    -4393,
    7130), (7682, 6026, -2185)), 1, 1, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0368 : BasePool := (.leaf ⟨((-8119, -5842, 230), (-1058,
    1081,
    -9890), (5750, -8050, -1495)), 1, 1, 0,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0369 : BasePool := (.node gPool8p2_pool2_part_0367
    gPool8p2_pool2_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0370 : BasePool := (.node gPool8p2_pool2_part_0366
    gPool8p2_pool2_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0371 : BasePool := (.leaf ⟨((9545, 2990, -230), (2254,
    -6647,
    7130), (1978, -6854, -7015)),
    2, 4, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0372 : BasePool := (.leaf ⟨((-8555, 5104, -928), (-2320,
    -5365, -8120), (-4640, -6728, 5771)), 2, 5,
    4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0373 : BasePool := (.node gPool8p2_pool2_part_0371
    gPool8p2_pool2_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0374 : BasePool := (.leaf ⟨((4205, -8932, 1624), (4060,
    3451,
    8468), (-8120, -2900, 5075)), 2, 5,
    5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0375 : BasePool := (.leaf ⟨((7545, -90, 6570), (-1530,
    9705,
    1890), (-6390, -2430, 7305)), 0, 0, 19,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0376 : BasePool := (.node gPool8p2_pool2_part_0374
    gPool8p2_pool2_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0377 : BasePool := (.node gPool8p2_pool2_part_0373
    gPool8p2_pool2_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0378 : BasePool := (.node gPool8p2_pool2_part_0370
    gPool8p2_pool2_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0379 : BasePool := (.node gPool8p2_pool2_part_0363
    gPool8p2_pool2_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0380 : BasePool := (.node gPool8p2_pool2_part_0348
    gPool8p2_pool2_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0381 : BasePool := (.node gPool8p2_pool2_part_0317
    gPool8p2_pool2_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0382 : BasePool := (.leaf ⟨((-7015, 7130, 230), (6854,
    6647,
    2990), (1978, 2254, -9545)), 1, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0383 : BasePool := (.leaf ⟨((9545, 2990, 230), (2254,
    -6647,
    -7130),
    (-1978, 6854, -7015)), 1, 4, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0384 : BasePool := (.node gPool8p2_pool2_part_0382
    gPool8p2_pool2_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0385 : BasePool := (.leaf ⟨((-1081, -5842, -8050), (1058,
    -8119,
    5750), (-9890, -230, 1495)), 1, 4, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0386 : BasePool := (.leaf ⟨((-9545, 2806, -1058), (-1610,
    -1817,
    9706), (2530, 9430, 2185)), 1, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0387 : BasePool := (.node gPool8p2_pool2_part_0385
    gPool8p2_pool2_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0388 : BasePool := (.node gPool8p2_pool2_part_0384
    gPool8p2_pool2_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0389 : BasePool := (.leaf ⟨((7015, -3818, -6026),
    (-7130, -4025, -5750), (-230, 8326, -5543)), 1, 6, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0390 : BasePool := (.leaf ⟨((-3335, 9430, 230), (1334,
    713, -9890), (-9338, -3266, -1495)), 2, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0391 : BasePool := (.node gPool8p2_pool2_part_0389
    gPool8p2_pool2_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0392 : BasePool := (.leaf ⟨((7015, -2530, -6670),
    (-4462, -8855, -1334), (-5566, 3910, -7337)), 4, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0393 : BasePool := (.leaf ⟨((5911, -8050, -598),
    (-2990, -1495, -9430), (7498, 5750, -3289)), 4, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0394 : BasePool := (.node gPool8p2_pool2_part_0392
    gPool8p2_pool2_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0395 : BasePool := (.node gPool8p2_pool2_part_0391
    gPool8p2_pool2_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0396 : BasePool := (.node gPool8p2_pool2_part_0388
    gPool8p2_pool2_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0397 : BasePool := (.leaf ⟨((8809, 1610, -4462), (230,
    -9545,
    -2990), (-4738, 2530, -8441)), 4, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0398 : BasePool := (.leaf ⟨((9495, 2010, -2430), (630,
    6345,
    7710), (3090, -7470, 5895)), 0, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0399 : BasePool := (.node gPool8p2_pool2_part_0397
    gPool8p2_pool2_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0400 : BasePool := (.leaf ⟨((-9975, -630, 450), (-630,
    3225,
    -9450), (450, -9450, -3255)), 0, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0401 : BasePool := (.leaf ⟨((-9545, 230, 2990), (1610,
    8809,
    4462), (-2530, 4738, -8441)), 4, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0402 : BasePool := (.node gPool8p2_pool2_part_0400
    gPool8p2_pool2_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0403 : BasePool := (.node gPool8p2_pool2_part_0399
    gPool8p2_pool2_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0404 : BasePool := (.leaf ⟨((-1495, -2990, 9430), (-8050,
    5911, 598), (-5750, -7498, -3289)), 4, 5, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0405 : BasePool := (.leaf ⟨((-8845, -4060, 2320), (-580,
    -3973, -9164), (4640, -8236, 3277)), 2, 5, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0406 : BasePool := (.node gPool8p2_pool2_part_0404
    gPool8p2_pool2_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0407 : BasePool := (.leaf ⟨((-8505, -3510, 3930), (4470,
    -855,
    8910), (-2790, 9330, 2295)), 0, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0408 : BasePool := (.leaf ⟨((-3255, 5310, 7830), (6030,
    7545,
    -2610), (-7290, 3870, -5655)), 0, 0, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0409 : BasePool := (.node gPool8p2_pool2_part_0407
    gPool8p2_pool2_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0410 : BasePool := (.node gPool8p2_pool2_part_0406
    gPool8p2_pool2_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0411 : BasePool := (.node gPool8p2_pool2_part_0403
    gPool8p2_pool2_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0412 : BasePool := (.node gPool8p2_pool2_part_0396
    gPool8p2_pool2_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0413 : BasePool := (.leaf ⟨((9225, 3630, 1350), (-3870,
    8775,
    2850), (-150, -3150,
    9495)), 0, 0, 22, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0414 : BasePool := (.leaf ⟨((-3335, 6670, 6670), (5842,
    7015,
    -4094), (-7406, 2530,
    -6233)), 1, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0415 : BasePool := (.node gPool8p2_pool2_part_0413
    gPool8p2_pool2_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0416 : BasePool := (.leaf ⟨((4025, -8050, 4370), (9154,
    3703,
    -1610), (-322, 4646,
    8855)), 1, 4, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0417 : BasePool := (.leaf ⟨((8855, -1610, 4370), (-4646,
    -3703, 8050), (322, -9154,
    -4025)), 3, 1, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0418 : BasePool := (.node gPool8p2_pool2_part_0416
    gPool8p2_pool2_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0419 : BasePool := (.node gPool8p2_pool2_part_0415
    gPool8p2_pool2_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0420 : BasePool := (.leaf ⟨((1817, -1610, -9706), (2806,
    9545,
    -1058),
    (9430, -2530, 2185)), 3, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0421 : BasePool := (.leaf ⟨((-3335, 9338, 1334), (9430,
    3335,
    230), (-230,
    1334, -9913)), 4, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0422 : BasePool := (.node gPool8p2_pool2_part_0420
    gPool8p2_pool2_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0423 : BasePool := (.leaf ⟨((-3335, 1334, 9338), (9430,
    713,
    3266), (-230,
    9890, -1495)), 4, 6, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0424 : BasePool := (.leaf ⟨((7015, 3818, 6026), (7130,
    -4025,
    -5750), (230, 8326,
    -5543)), 4, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0425 : BasePool := (.node gPool8p2_pool2_part_0423
    gPool8p2_pool2_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0426 : BasePool := (.node gPool8p2_pool2_part_0422
    gPool8p2_pool2_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0427 : BasePool := (.node gPool8p2_pool2_part_0419
    gPool8p2_pool2_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0428 : BasePool := (.leaf ⟨((9545, 2254, 1978), (2990,
    -6647,
    -6854), (-230, 7130, -7015)), 4, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0429 : BasePool := (.leaf ⟨((-9495, -3090, -630), (-2430,
    5895,
    7710), (-2010, 7470, -6345)), 0, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0430 : BasePool := (.node gPool8p2_pool2_part_0428
    gPool8p2_pool2_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0431 : BasePool := (.leaf ⟨((-5415, 4770, 6930), (-7470,
    1065, -6570), (-3870, -8730, 2985)), 0, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0432 : BasePool := (.leaf ⟨((2295, -8910, -3930), (-9330,
    -855, -3510), (2790, 4470, -8505)), 0, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0433 : BasePool := (.node gPool8p2_pool2_part_0431
    gPool8p2_pool2_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0434 : BasePool := (.node gPool8p2_pool2_part_0430
    gPool8p2_pool2_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0435 : BasePool := (.leaf ⟨((-7015, 2530,
    -6670), (4094, -6233, -6670), (-5842, -7406, 3335)), 3, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0436 : BasePool := (.leaf ⟨((8809, 1610, 4462),
    (230, -9545, 2990), (4738, -2530, -8441)), 3, 2, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0437 : BasePool := (.node gPool8p2_pool2_part_0435
    gPool8p2_pool2_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0438 : BasePool := (.leaf ⟨((-5543, 2990, 7774),
    (-7774, 1495, -6118), (-2990, -9430, 1495)), 3, 3, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0439 : BasePool := (.leaf ⟨((4439, 2530, -8602),
    (2530, 8855, 3910), (8602, -3910, 3289)), 3, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0440 : BasePool := (.node gPool8p2_pool2_part_0438
    gPool8p2_pool2_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0441 : BasePool := (.node gPool8p2_pool2_part_0437
    gPool8p2_pool2_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0442 : BasePool := (.node gPool8p2_pool2_part_0434
    gPool8p2_pool2_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0443 : BasePool := (.node gPool8p2_pool2_part_0427
    gPool8p2_pool2_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0444 : BasePool := (.node gPool8p2_pool2_part_0412
    gPool8p2_pool2_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0445 : BasePool := (.leaf ⟨((-4025, 9062, -1334), (-7130,
    -2185, 6670), (5750, 3634, 7337)), 3, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0446 : BasePool := (.leaf ⟨((9545, 2530, 1610), (2990,
    -8441,
    -4462), (230, 4738, -8809)), 3, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0447 : BasePool := (.node gPool8p2_pool2_part_0445
    gPool8p2_pool2_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0448 : BasePool := (.leaf ⟨((-3335, 7406, 5842), (-6670,
    -6233, 4094), (6670, -2530, 7015)), 3, 6, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0449 : BasePool := (.leaf ⟨((9705, 1530, -1890), (90, 7545,
    6570), (2430, -6390, 7305)), 0, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0450 : BasePool := (.node gPool8p2_pool2_part_0448
    gPool8p2_pool2_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0451 : BasePool := (.node gPool8p2_pool2_part_0447
    gPool8p2_pool2_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0452 : BasePool := (.leaf ⟨((6601, -4370, 6118), (-4370,
    -8855, -1610), (6118, -1610, -7751)), 1, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0453 : BasePool := (.leaf ⟨((6647, -6854, 2990), (-7130,
    -7015, -230), (2254, -1978, -9545)), 3, 1, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0454 : BasePool := (.node gPool8p2_pool2_part_0452
    gPool8p2_pool2_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0455 : BasePool := (.leaf ⟨((-8119, -5750, 1058), (-230,
    -1495, -9890), (5842, -8050, 1081)), 3, 2, 0,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0456 : BasePool := (.leaf ⟨((-7015, -230, 7130), (1978,
    9545,
    2254), (-6854, 2990, -6647)), 3, 2, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0457 : BasePool := (.node gPool8p2_pool2_part_0455
    gPool8p2_pool2_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0458 : BasePool := (.node gPool8p2_pool2_part_0454
    gPool8p2_pool2_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0459 : BasePool := (.node gPool8p2_pool2_part_0451
    gPool8p2_pool2_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0460 : BasePool := (.leaf ⟨((-3703, 8050, 4646), (9154,
    4025,
    322), (-1610, 4370, -8855)),
    3, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0461 : BasePool := (.leaf ⟨((1495, 230, -9890), (9338,
    -3335,
    1334), (-3266, -9430, -713)), 3, 2,
    0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0462 : BasePool := (.node gPool8p2_pool2_part_0460
    gPool8p2_pool2_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0463 : BasePool := (.leaf ⟨((-9545, 230, -2990), (1610,
    8809,
    -4462), (2530, -4738, -8441)), 3,
    6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0464 : BasePool := (.leaf ⟨((-8855, 4646, -322), (1610,
    3703,
    9154), (4370, 8050, -4025)), 4, 5, 0,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0465 : BasePool := (.node gPool8p2_pool2_part_0463
    gPool8p2_pool2_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0466 : BasePool := (.node gPool8p2_pool2_part_0462
    gPool8p2_pool2_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0467 : BasePool := (.leaf ⟨((-1305, 1470, 9810), (2610,
    -9495,
    1770), (9570, 2790, 855)), 0,
    0, 8, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0468 : BasePool := (.leaf ⟨((-5415, -3870, 7470), (6930,
    2985,
    6570), (-4770, 8730, 1065)), 0, 0, 10,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0469 : BasePool := (.node gPool8p2_pool2_part_0467
    gPool8p2_pool2_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0470 : BasePool := (.leaf ⟨((-585, 6630, 7470), (-1530,
    7335,
    -6630), (-9870, -1530, 585)), 0, 0,
    13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0471 : BasePool := (.leaf ⟨((1065, -6570, -7470), (-8730,
    2985, -3870), (4770, 6930, -5415)), 0, 0, 15,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0472 : BasePool := (.node gPool8p2_pool2_part_0470
    gPool8p2_pool2_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0473 : BasePool := (.node gPool8p2_pool2_part_0469
    gPool8p2_pool2_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0474 : BasePool := (.node gPool8p2_pool2_part_0466
    gPool8p2_pool2_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0475 : BasePool := (.node gPool8p2_pool2_part_0459
    gPool8p2_pool2_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0476 : BasePool := (.leaf ⟨((-7545, 3870, -5310), (-2610,
    5655, 7830),
    (6030, 7290, -3255)), 0, 0, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0477 : BasePool := (.leaf ⟨((-4455, -3630, 8190), (8910,
    -2745, 3630), (930,
    8910, 4455)), 0, 0, 21, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0478 : BasePool := (.node gPool8p2_pool2_part_0476
    gPool8p2_pool2_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0479 : BasePool := (.leaf ⟨((-9975, -450, -630), (-450,
    -3255,
    9450), (-630,
    9450, 3225)), 0, 0, 23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0480 : BasePool := (.leaf ⟨((-8505, -4470, -2790), (3510,
    -855, -9330), (3930, -8910,
    2295)), 0, 0, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0481 : BasePool := (.node gPool8p2_pool2_part_0479
    gPool8p2_pool2_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0482 : BasePool := (.node gPool8p2_pool2_part_0478
    gPool8p2_pool2_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0483 : BasePool := (.leaf ⟨((7015, -6670, 2530), (5566,
    7337,
    3910),
    (-4462, -1334, 8855)), 3, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0484 : BasePool := (.leaf ⟨((5145, -8370, 1890), (-1890,
    -3255, -9270),
    (8370, 4410, -3255)), 0, 0, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0485 : BasePool := (.node gPool8p2_pool2_part_0483
    gPool8p2_pool2_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0486 : BasePool := (.leaf ⟨((8775, 3150, 3630), (-2850,
    9495,
    -1350),
    (-3870, 150, 9225)), 0, 0, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0487 : BasePool := (.leaf ⟨((9495, 2010, 2430), (630, 6345,
    -7710), (-3090,
    7470, 5895)), 0, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0488 : BasePool := (.node gPool8p2_pool2_part_0486
    gPool8p2_pool2_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0489 : BasePool := (.node gPool8p2_pool2_part_0485
    gPool8p2_pool2_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0490 : BasePool := (.node gPool8p2_pool2_part_0482
    gPool8p2_pool2_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0491 : BasePool := (.leaf ⟨((825, 8550, 5130), (8550,
    -3255,
    4050), (5130, 4050, -7575)), 0, 0, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0492 : BasePool := (.leaf ⟨((-5415, -6930, 4770), (3870,
    2985,
    8730),
    (-7470, 6570, 1065)), 0, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0493 : BasePool := (.node gPool8p2_pool2_part_0491
    gPool8p2_pool2_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0494 : BasePool := (.leaf ⟨((9225, -150, 3870), (1350,
    9495,
    -2850),
    (-3630, 3150, 8775)), 0, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0495 : BasePool := (.leaf ⟨((-6345, -7470, 2010), (-7710,
    5895, -2430), (630,
    -3090, -9495)), 0, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0496 : BasePool := (.node gPool8p2_pool2_part_0494
    gPool8p2_pool2_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0497 : BasePool := (.node gPool8p2_pool2_part_0493
    gPool8p2_pool2_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0498 : BasePool := (.leaf ⟨((855, -1770, -9810), (2790,
    9495,
    -1470), (9570, -2610, 1305)), 0, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0499 : BasePool := (.leaf ⟨((-3255, 9450, 450), (9450,
    3225,
    630),
    (450, 630, -9975)), 0, 0, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0500 : BasePool := (.node gPool8p2_pool2_part_0498
    gPool8p2_pool2_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0501 : BasePool := (.leaf ⟨((3465, -9270, -1470), (-6330,
    -3465, 6930),
    (-6930, -1470, -7065)), 0, 0, 24, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0502 : BasePool := (.leaf ⟨((-6615, 6030, 4470), (-3630,
    -7785, 5130),
    (6570, 1770, 7335)), 0, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0503 : BasePool := (.node gPool8p2_pool2_part_0501
    gPool8p2_pool2_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0504 : BasePool := (.node gPool8p2_pool2_part_0500
    gPool8p2_pool2_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0505 : BasePool := (.node gPool8p2_pool2_part_0497
    gPool8p2_pool2_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0506 : BasePool := (.node gPool8p2_pool2_part_0490
    gPool8p2_pool2_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0507 : BasePool := (.node gPool8p2_pool2_part_0475
    gPool8p2_pool2_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0508 : BasePool := (.node gPool8p2_pool2_part_0444
    gPool8p2_pool2_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0509 : BasePool := (.node gPool8p2_pool2_part_0381
    gPool8p2_pool2_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p2_pool2_part_0510 : BasePool := (.node gPool8p2_pool2_part_0254
    gPool8p2_pool2_part_0509)

/-- Generated certificate root. -/
noncomputable def pool2 : BasePool := gPool8p2_pool2_part_0510

theorem pool2_ok : poolValid 23 29 dirs23 dirs29 pool2 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
