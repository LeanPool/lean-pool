/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p28 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool28` for the quad geo pool8p28 case. -/
noncomputable abbrev gPool8p28_pool28_part_0000 : BasePool := (.leaf ⟨((-3205, 9244, -2092), (-8620,
    -1925, 4700), (3940, 3308, 8581)), 3, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0001 : BasePool := (.leaf ⟨((-5645, -4480, 6940), (-6560,
    -2677,
    -7064), (5020, -8536, -1427)), 3, 6, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0002 : BasePool := (.node gPool8p28_pool28_part_0000
    gPool8p28_pool28_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0003 : BasePool := (.leaf ⟨((-3835, -5036, 7748), (2180,
    -8645, -4540), (8980, -52, 4411)), 3, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0004 : BasePool := (.leaf ⟨((-9325, 3016, 2012), (1880,
    -725,
    9800), (3100, 9512, 109)), 3, 6, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0005 : BasePool := (.node gPool8p28_pool28_part_0003
    gPool8p28_pool28_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0006 : BasePool := (.node gPool8p28_pool28_part_0002
    gPool8p28_pool28_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0007 : BasePool := (.leaf ⟨((3605, 9328, -304), (-9040,
    3571, 2372), (2320, -580, 9715)), 3, 6, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0008 : BasePool := (.leaf ⟨((1555, 5240, 8380), (9640,
    1067,
    -2456), (-2180, 8456, -4883)), 3, 6, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0009 : BasePool := (.node gPool8p28_pool28_part_0007
    gPool8p28_pool28_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0010 : BasePool := (.leaf ⟨((2995, -9484, -1088), (1420,
    -685, 9880), (-9440, -3112, 1141)), 3, 6, 24, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0011 : BasePool := (.leaf ⟨((3335, 6670, -6670), (-9338,
    3335,
    -1334), (1334, 6670, 7337)), 3, 2, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0012 : BasePool := (.node gPool8p28_pool28_part_0010
    gPool8p28_pool28_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0013 : BasePool := (.node gPool8p28_pool28_part_0009
    gPool8p28_pool28_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0014 : BasePool := (.node gPool8p28_pool28_part_0006
    gPool8p28_pool28_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0015 : BasePool := (.leaf ⟨((-713, 9430,
    -3266), (1334, 3335, 9338), (9890, 230, -1495)), 1, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0016 : BasePool := (.leaf ⟨((-1305, -6090, 7830),
    (3654, 7047, 6090), (-9222, 3654, 1305)), 0, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0017 : BasePool := (.node gPool8p28_pool28_part_0015
    gPool8p28_pool28_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0018 : BasePool := (.leaf ⟨((-8555, -4640, 2320),
    (928, -5771, -8120), (5104, -6728, 5365)), 1, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0019 : BasePool := (.leaf ⟨((-1081, -8050, -5842),
    (-9890, 1495, -230), (1058, 5750, -8119)), 1, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0020 : BasePool := (.node gPool8p28_pool28_part_0018
    gPool8p28_pool28_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0021 : BasePool := (.node gPool8p28_pool28_part_0017
    gPool8p28_pool28_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0022 : BasePool := (.leaf ⟨((8855, 3910,
    -2530), (-1334, 7337, 6670), (4462, -5566, 7015)), 3, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0023 : BasePool := (.leaf ⟨((3289, 7498, -5750),
    (598, 5911, 8050), (9430, -2990, 1495)), 1, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0024 : BasePool := (.node gPool8p28_pool28_part_0022
    gPool8p28_pool28_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0025 : BasePool := (.leaf ⟨((4439, -8602, -2530),
    (8602, 3289, 3910), (-2530, -3910, 8855)), 1, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0026 : BasePool := (.leaf ⟨((-2675, 5380, -8000), (6500,
    -5125, -5620), (-7120, -6700, -2125)), 1, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0027 : BasePool := (.node gPool8p28_pool28_part_0025
    gPool8p28_pool28_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0028 : BasePool := (.node gPool8p28_pool28_part_0024
    gPool8p28_pool28_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0029 : BasePool := (.node gPool8p28_pool28_part_0021
    gPool8p28_pool28_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0030 : BasePool := (.node gPool8p28_pool28_part_0014
    gPool8p28_pool28_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0031 : BasePool := (.leaf ⟨((6989, 6380, 3248), (5452,
    -7685, 3364), (4640, -580, -8845)), 1, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0032 : BasePool := (.leaf ⟨((-3245, -3380, 8840), (-3380,
    -8315, -4420), (8840, -4420, 1555)), 2, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0033 : BasePool := (.node gPool8p28_pool28_part_0031
    gPool8p28_pool28_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0034 : BasePool := (.leaf ⟨((725, 1880, -9800), (5800,
    -8075, -1120), (-8120, -5600, -1675)), 2, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0035 : BasePool := (.leaf ⟨((1675, -9800, -1120), (8120,
    725, 5800), (-5600, -1880, 8075)), 2, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0036 : BasePool := (.node gPool8p28_pool28_part_0034
    gPool8p28_pool28_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0037 : BasePool := (.node gPool8p28_pool28_part_0033
    gPool8p28_pool28_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0038 : BasePool := (.leaf ⟨((1555, -9880, -260), (5720,
    685,
    8180), (-8060, -1420, 5755)), 3, 0,
    11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0039 : BasePool := (.leaf ⟨((-4805, 6740, 5620), (8660,
    2605, 4280), (1420, 6920, -7085)), 3, 0, 12,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0040 : BasePool := (.node gPool8p28_pool28_part_0038
    gPool8p28_pool28_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0041 : BasePool := (.leaf ⟨((-2631, 9342, 2430), (-9558,
    -2169, -2010), (-1350, -2850, 9495)), 0, 1,
    17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0042 : BasePool := (.leaf ⟨((855, -8910, -4470), (-8406,
    1767, -5130), (5358, 4194, -7335)), 0, 1, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0043 : BasePool := (.node gPool8p28_pool28_part_0041
    gPool8p28_pool28_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0044 : BasePool := (.node gPool8p28_pool28_part_0040
    gPool8p28_pool28_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0045 : BasePool := (.node gPool8p28_pool28_part_0037
    gPool8p28_pool28_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0046 : BasePool := (.leaf ⟨((3255, 9270, 1890), (-9342,
    3465, -906), (-1494, -1470,
    9783)), 0, 2, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0047 : BasePool := (.leaf ⟨((-2199, 7470, 6282), (-6570,
    -5895, 4710), (7218, -3090,
    6201)), 0, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0048 : BasePool := (.node gPool8p28_pool28_part_0046
    gPool8p28_pool28_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0049 : BasePool := (.leaf ⟨((6009, -7830, 1638), (-990,
    1305, 9870), (-7938, -6090,
    9)), 0, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0050 : BasePool := (.leaf ⟨((8361, 2850, -4698), (1770,
    -9495, -2610), (-5202, 1350, -8439)),
    0, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0051 : BasePool := (.node gPool8p28_pool28_part_0049
    gPool8p28_pool28_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0052 : BasePool := (.node gPool8p28_pool28_part_0048
    gPool8p28_pool28_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0053 : BasePool := (.leaf ⟨((-9, -1638, 9870), (-7938,
    6009,
    990), (-6090, -7830,
    -1305)), 0, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0054 : BasePool := (.leaf ⟨((-5193, 7974, 3090), (3870,
    5415, -7470), (-7626, -2682,
    -5895)), 0, 4, 21, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0055 : BasePool := (.node gPool8p28_pool28_part_0053
    gPool8p28_pool28_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0056 : BasePool := (.leaf ⟨((-5895, -4122, -6954), (2430,
    7305, -6390), (7710,
    -5454, -3303)), 0, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0057 : BasePool := (.leaf ⟨((-3083, 6160, -7256), (-3760,
    -7795, -5020), (-8744,
    1180, 4717)), 1, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0058 : BasePool := (.node gPool8p28_pool28_part_0056
    gPool8p28_pool28_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0059 : BasePool := (.node gPool8p28_pool28_part_0055
    gPool8p28_pool28_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0060 : BasePool := (.node gPool8p28_pool28_part_0052
    gPool8p28_pool28_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0061 : BasePool := (.node gPool8p28_pool28_part_0045
    gPool8p28_pool28_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0062 : BasePool := (.node gPool8p28_pool28_part_0030
    gPool8p28_pool28_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0063 : BasePool := (.leaf ⟨((5755, -3620,
    -7340), (2636, -7675, 5852), (-7748, -5300, -3461)), 1, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0064 : BasePool := (.leaf ⟨((5459, 3788,
    -7480), (1100, 8525, 5120), (8312, -3616, 4235)), 1, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0065 : BasePool := (.node gPool8p28_pool28_part_0063
    gPool8p28_pool28_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0066 : BasePool := (.leaf ⟨((571, 7372,
    -6740), (2660, 6395, 7220), (9628, -2204, -1595)), 1, 4, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0067 : BasePool := (.leaf ⟨((-3955, -6160,
    -6820), (-6160, -3733, 6944), (-6820, 6944, -2317)), 1, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0068 : BasePool := (.node gPool8p28_pool28_part_0066
    gPool8p28_pool28_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0069 : BasePool := (.node gPool8p28_pool28_part_0065
    gPool8p28_pool28_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0070 : BasePool := (.leaf ⟨((8315, 3452, 4364), (-4820,
    8389, 2548), (-2780, -4220, 8635)), 1, 6, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0071 : BasePool := (.leaf ⟨((-5845, -7480, 3160), (-4904,
    6355, 5972), (-6472, 1940, -7379)), 2, 3, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0072 : BasePool := (.node gPool8p28_pool28_part_0070
    gPool8p28_pool28_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0073 : BasePool := (.leaf ⟨((1555, -9020, 4040), (-9220,
    -2797, -2696), (3560, -3304, -8747)), 2, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0074 : BasePool := (.leaf ⟨((-7085, -7064, -52), (6920,
    -6955, 1960), (-1420, 1352, 9811)), 2, 5, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0075 : BasePool := (.node gPool8p28_pool28_part_0073
    gPool8p28_pool28_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0076 : BasePool := (.node gPool8p28_pool28_part_0072
    gPool8p28_pool28_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0077 : BasePool := (.node gPool8p28_pool28_part_0069
    gPool8p28_pool28_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0078 : BasePool := (.leaf ⟨((-4091, -6412, -6500), (3100,
    -7675, 5620), (-8588, 284, 5125)),
    3, 4, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0079 : BasePool := (.leaf ⟨((-7885, -5312, 3116), (-6080,
    5909, -5312), (980, -6080, -7885)), 3, 6,
    6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0080 : BasePool := (.node gPool8p28_pool28_part_0078
    gPool8p28_pool28_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0081 : BasePool := (.leaf ⟨((-7015, 2530, 6670), (-7130,
    -2185, -6670), (-230, -9430, 3335)), 4,
    0, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0082 : BasePool := (.leaf ⟨((5481, -6090, 5742), (7830,
    1305, -6090), (2958, 7830, 5481)), 0, 3, 13,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0083 : BasePool := (.node gPool8p28_pool28_part_0081
    gPool8p28_pool28_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0084 : BasePool := (.node gPool8p28_pool28_part_0080
    gPool8p28_pool28_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0085 : BasePool := (.leaf ⟨((-1305, -7830, 6090), (9222,
    1305, 3654), (-3654, 6090, 7047)),
    0, 3, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0086 : BasePool := (.leaf ⟨((-5589, 8280, 552), (-552,
    -1035, 9936), (8280, 5520, 1035)), 0, 3, 0,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0087 : BasePool := (.node gPool8p28_pool28_part_0085
    gPool8p28_pool28_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0088 : BasePool := (.leaf ⟨((6061, -5800, 5452), (2552,
    -5075, -8236), (7540, 6380, -1595)), 3, 3,
    8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0089 : BasePool := (.leaf ⟨((-5771, 8120, 928), (6728,
    5365,
    -5104), (-4640, -2320, -8555)), 3, 3, 12,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0090 : BasePool := (.node gPool8p28_pool28_part_0088
    gPool8p28_pool28_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0091 : BasePool := (.node gPool8p28_pool28_part_0087
    gPool8p28_pool28_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0092 : BasePool := (.node gPool8p28_pool28_part_0084
    gPool8p28_pool28_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0093 : BasePool := (.node gPool8p28_pool28_part_0077
    gPool8p28_pool28_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0094 : BasePool := (.leaf ⟨((3973, -4060, 8236), (580,
    -8845, -4640), (9164,
    2320, -3277)), 3, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0095 : BasePool := (.leaf ⟨((6989, -4640, -5452), (3248,
    8845, -3364), (6380, 580,
    7685)), 3, 3, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0096 : BasePool := (.node gPool8p28_pool28_part_0094
    gPool8p28_pool28_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0097 : BasePool := (.leaf ⟨((-8845, -3364, 3248), (-580,
    7685, 6380), (-4640, 5452,
    -6989)), 1, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0098 : BasePool := (.leaf ⟨((5075, -8236, 2552), (-6380,
    -1595, 7540), (-5800, -5452,
    -6061)), 1, 5, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0099 : BasePool := (.node gPool8p28_pool28_part_0097
    gPool8p28_pool28_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0100 : BasePool := (.node gPool8p28_pool28_part_0096
    gPool8p28_pool28_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0101 : BasePool := (.leaf ⟨((-9715, -928, 2204), (2320,
    -1421, 9628),
    (-580, 9860, 1595)), 1, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0102 : BasePool := (.leaf ⟨((8845, 2320, -4060), (1856,
    -9715, -1508), (-4292,
    580, -9019)), 2, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0103 : BasePool := (.node gPool8p28_pool28_part_0101
    gPool8p28_pool28_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0104 : BasePool := (.leaf ⟨((6989, 5452, 4640), (-6380,
    7685, 580), (-3248,
    -3364, 8845)), 3, 1, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0105 : BasePool := (.leaf ⟨((4205, -4060, 8120), (8932,
    3451, -2900), (-1624, 8468,
    5075)), 1, 1, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0106 : BasePool := (.node gPool8p28_pool28_part_0104
    gPool8p28_pool28_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0107 : BasePool := (.node gPool8p28_pool28_part_0103
    gPool8p28_pool28_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0108 : BasePool := (.node gPool8p28_pool28_part_0100
    gPool8p28_pool28_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0109 : BasePool := (.leaf ⟨((-1595, 6380, -7540), (8236,
    5075,
    2552), (5452, -5800, -6061)), 4, 3, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0110 : BasePool := (.leaf ⟨((7685, -6380, 580), (-4756,
    -5075, 7192),
    (-4292, -5800, -6931)), 4, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0111 : BasePool := (.node gPool8p28_pool28_part_0109
    gPool8p28_pool28_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0112 : BasePool := (.leaf ⟨((-3451, 4060, -8468), (-8932,
    -4205,
    1624), (-2900, 8120, 5075)), 4, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0113 : BasePool := (.leaf ⟨((-8855, -2530, 3910), (-2530,
    -4439,
    -8602), (3910, -8602, 3289)), 3, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0114 : BasePool := (.node gPool8p28_pool28_part_0112
    gPool8p28_pool28_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0115 : BasePool := (.node gPool8p28_pool28_part_0111
    gPool8p28_pool28_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0116 : BasePool := (.leaf ⟨((-8855, -322, -4646),
    (4370, -4025, -8050), (-1610, -9154, 3703)), 3, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0117 : BasePool := (.leaf ⟨((-1081, 5842, -8050),
    (-1058, -8119, -5750), (-9890, 230, 1495)), 3, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0118 : BasePool := (.node gPool8p28_pool28_part_0116
    gPool8p28_pool28_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0119 : BasePool := (.leaf ⟨((-7015, 6670,
    2530), (5842, 3335, 7406), (4094, 6670, -6233)), 4, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0120 : BasePool := (.leaf ⟨((6601, 6118, 4370),
    (-6118, 7751, -1610), (-4370, -1610, 8855)), 2, 1, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0121 : BasePool := (.node gPool8p28_pool28_part_0119
    gPool8p28_pool28_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0122 : BasePool := (.node gPool8p28_pool28_part_0118
    gPool8p28_pool28_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0123 : BasePool := (.node gPool8p28_pool28_part_0115
    gPool8p28_pool28_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0124 : BasePool := (.node gPool8p28_pool28_part_0108
    gPool8p28_pool28_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0125 : BasePool := (.node gPool8p28_pool28_part_0093
    gPool8p28_pool28_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0126 : BasePool := (.node gPool8p28_pool28_part_0062
    gPool8p28_pool28_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0127 : BasePool := (.leaf ⟨((1305, -9570, 2610), (9810,
    855,
    -1770), (1470, 2790, 9495)), 0, 0, 23,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0128 : BasePool := (.leaf ⟨((7015, 6670, 2530), (-5566,
    7337, -3910), (-4462, 1334, 8855)), 1, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0129 : BasePool := (.node gPool8p28_pool28_part_0127
    gPool8p28_pool28_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0130 : BasePool := (.leaf ⟨((-7575, 4050, -5130), (4050,
    -3255, -8550), (-5130, -8550, 825)), 0, 0, 3,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0131 : BasePool := (.leaf ⟨((9495, -2850, -1350), (3150,
    8775, 3630), (150, -3870, 9225)), 0, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0132 : BasePool := (.node gPool8p28_pool28_part_0130
    gPool8p28_pool28_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0133 : BasePool := (.node gPool8p28_pool28_part_0129
    gPool8p28_pool28_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0134 : BasePool := (.leaf ⟨((6345, -7710, -630), (7470,
    5895, 3090), (-2010, -2430, 9495)), 0, 0,
    3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0135 : BasePool := (.leaf ⟨((-8119, 230, -5842), (-5750,
    1495, 8050), (1058, 9890, -1081)), 1, 2, 0,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0136 : BasePool := (.node gPool8p28_pool28_part_0134
    gPool8p28_pool28_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0137 : BasePool := (.leaf ⟨((9225, -3870, 150), (3630,
    8775,
    3150), (-1350, -2850, 9495)), 0, 0, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0138 : BasePool := (.leaf ⟨((-1575, 9870, 450), (8370,
    1575,
    -5250), (-5250, -450, -8505)), 0, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0139 : BasePool := (.node gPool8p28_pool28_part_0137
    gPool8p28_pool28_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0140 : BasePool := (.node gPool8p28_pool28_part_0136
    gPool8p28_pool28_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0141 : BasePool := (.node gPool8p28_pool28_part_0133
    gPool8p28_pool28_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0142 : BasePool := (.leaf ⟨((-1495, -8050, 5750), (2990,
    -5911, -7498), (9430, 598, 3289)),
    1, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0143 : BasePool := (.leaf ⟨((2745, 4950, 8250), (8250,
    -5625, 630), (4950, 6630, -5625)), 0, 0, 8,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0144 : BasePool := (.node gPool8p28_pool28_part_0142
    gPool8p28_pool28_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0145 : BasePool := (.leaf ⟨((-2745, 3630, -8910), (8910,
    4455, -930), (3630, -8190, -4455)), 0, 0,
    12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0146 : BasePool := (.leaf ⟨((-6647, -7130, -2254),
    (-6854,
    7015, -1978), (2990, 230, -9545)), 2, 3, 0,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0147 : BasePool := (.node gPool8p28_pool28_part_0145
    gPool8p28_pool28_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0148 : BasePool := (.node gPool8p28_pool28_part_0144
    gPool8p28_pool28_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0149 : BasePool := (.leaf ⟨((3255, -6030, 7290), (5310,
    7545, 3870), (-7830, 2610, 5655)),
    0, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0150 : BasePool := (.leaf ⟨((9225, -3870, -150), (3630,
    8775, -3150), (1350, 2850, 9495)), 0, 0,
    7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0151 : BasePool := (.node gPool8p28_pool28_part_0149
    gPool8p28_pool28_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0152 : BasePool := (.leaf ⟨((7545, -6030, 2610), (-5310,
    -3255, 7830), (-3870, -7290, -5655)), 0,
    0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0153 : BasePool := (.leaf ⟨((9845, -1240, -1280), (1240,
    -395, 9920), (-1280, -9920, -235)), 2, 0, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0154 : BasePool := (.node gPool8p28_pool28_part_0152
    gPool8p28_pool28_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0155 : BasePool := (.node gPool8p28_pool28_part_0151
    gPool8p28_pool28_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0156 : BasePool := (.node gPool8p28_pool28_part_0148
    gPool8p28_pool28_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0157 : BasePool := (.node gPool8p28_pool28_part_0141
    gPool8p28_pool28_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0158 : BasePool := (.leaf ⟨((9605, -2020, -1940), (-2780,
    -6035, -7480),
    (340, 7720, -6355)), 2, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0159 : BasePool := (.leaf ⟨((325, 6380, -7700), (7700,
    -5075, -3880), (-6380,
    -5800, -5075)), 3, 0, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0160 : BasePool := (.node gPool8p28_pool28_part_0158
    gPool8p28_pool28_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0161 : BasePool := (.leaf ⟨((-3245, 8840, 3380), (8840,
    1555, 4420), (3380,
    4420, -8315)), 4, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0162 : BasePool := (.leaf ⟨((-5755, 3700, 7300), (6700,
    -2995, 6800), (4700, 8800,
    -755)), 4, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0163 : BasePool := (.node gPool8p28_pool28_part_0161
    gPool8p28_pool28_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0164 : BasePool := (.node gPool8p28_pool28_part_0160
    gPool8p28_pool28_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0165 : BasePool := (.leaf ⟨((-9715, 1280, -2020), (2320,
    2995, -9260),
    (-580, -9460, -3205)), 1, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0166 : BasePool := (.leaf ⟨((7955, -6040, -580), (-4360,
    -6355, 6380),
    (-4220, -4820, -7685)), 1, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0167 : BasePool := (.node gPool8p28_pool28_part_0165
    gPool8p28_pool28_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0168 : BasePool := (.leaf ⟨((-8845, 2960, 3620), (4640,
    4595, 7580),
    (580, 8380, -5435)), 1, 0, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0169 : BasePool := (.leaf ⟨((4595, 4640, 7580), (2960,
    -8845, 3620), (8380,
    580, -5435)), 1, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0170 : BasePool := (.node gPool8p28_pool28_part_0168
    gPool8p28_pool28_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0171 : BasePool := (.node gPool8p28_pool28_part_0167
    gPool8p28_pool28_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0172 : BasePool := (.node gPool8p28_pool28_part_0164
    gPool8p28_pool28_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0173 : BasePool := (.leaf ⟨((3835, -620, 9220), (-8980,
    -2605,
    3560), (2180, -9640, -1555)), 1, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0174 : BasePool := (.leaf ⟨((-4805, 5620, -6740), (1420,
    -7085,
    -6920), (-8660, -4280, 2605)), 1, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0175 : BasePool := (.node gPool8p28_pool28_part_0173
    gPool8p28_pool28_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0176 : BasePool := (.leaf ⟨((7795, 5020, 3760), (4220,
    -8635, 2780), (4640, -580, -8845)), 1, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0177 : BasePool := (.leaf ⟨((-8005, -5380, 2660), (4420,
    -2285, 8680), (-4060, 8120, 4205)), 1, 0, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0178 : BasePool := (.node gPool8p28_pool28_part_0176
    gPool8p28_pool28_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0179 : BasePool := (.node gPool8p28_pool28_part_0175
    gPool8p28_pool28_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0180 : BasePool := (.leaf ⟨((-965, 5380,
    -8380), (4220, -7405, -5240), (-9020, -4040, -1555)), 2, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0181 : BasePool := (.leaf ⟨((-9995, -440,
    80), (440, -9355, 3520), (-80, 3520, 9365)), 2, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0182 : BasePool := (.node gPool8p28_pool28_part_0180
    gPool8p28_pool28_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0183 : BasePool := (.leaf ⟨((-5755, -6700,
    -4700), (3700, 2995, -8800), (7300, -6800, 755)), 2, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0184 : BasePool := (.leaf ⟨((3955, -9020, 1760),
    (6820, 4165, 6020), (-6160, -1180, 7795)), 2, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0185 : BasePool := (.node gPool8p28_pool28_part_0183
    gPool8p28_pool28_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0186 : BasePool := (.node gPool8p28_pool28_part_0182
    gPool8p28_pool28_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0187 : BasePool := (.node gPool8p28_pool28_part_0179
    gPool8p28_pool28_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0188 : BasePool := (.node gPool8p28_pool28_part_0172
    gPool8p28_pool28_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0189 : BasePool := (.node gPool8p28_pool28_part_0157
    gPool8p28_pool28_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0190 : BasePool := (.leaf ⟨((-8005, 1100, -5900), (-5900,
    -3245, 7400), (-1100, 9400, 3245)), 2, 0, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0191 : BasePool := (.leaf ⟨((3475, -200, 9380), (8120,
    5075,
    -2900), (-4700, 8620, 1925)), 2, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0192 : BasePool := (.node gPool8p28_pool28_part_0190
    gPool8p28_pool28_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0193 : BasePool := (.leaf ⟨((245, 5840, -8120), (9040,
    -3605, -2320), (-4280, -7280, -5365)), 2, 0, 20,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0194 : BasePool := (.leaf ⟨((9365, -3280, -1280), (-3280,
    -6805, -6560), (1280, 6560, -7445)), 2, 0, 23,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0195 : BasePool := (.node gPool8p28_pool28_part_0193
    gPool8p28_pool28_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0196 : BasePool := (.node gPool8p28_pool28_part_0192
    gPool8p28_pool28_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0197 : BasePool := (.leaf ⟨((4805, -8660, -1420), (6740,
    2605, 6920), (-5620, -4280, 7085)),
    3, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0198 : BasePool := (.leaf ⟨((-9005, -1240, 4180), (-4360,
    2605, -8620), (-20, -9580, -2885)), 3, 0,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0199 : BasePool := (.node gPool8p28_pool28_part_0197
    gPool8p28_pool28_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0200 : BasePool := (.leaf ⟨((7795, 6080, 1540), (-5680,
    7885, -2380), (-2660, 980, 9595)), 3, 0,
    10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0201 : BasePool := (.leaf ⟨((5675, -8120, 1400), (1400,
    -725, -9880), (8120, 5800, 725)), 3, 0, 13,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0202 : BasePool := (.node gPool8p28_pool28_part_0200
    gPool8p28_pool28_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0203 : BasePool := (.node gPool8p28_pool28_part_0199
    gPool8p28_pool28_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0204 : BasePool := (.node gPool8p28_pool28_part_0196
    gPool8p28_pool28_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0205 : BasePool := (.leaf ⟨((9605, -2540, -1180), (-2740,
    -9395, -2080), (-580, 2320,
    -9715)), 3, 0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0206 : BasePool := (.leaf ⟨((3445, -9160, 2080), (-4040,
    -3445, -8480), (8480, 2080,
    -4885)), 3, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0207 : BasePool := (.node gPool8p28_pool28_part_0205
    gPool8p28_pool28_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0208 : BasePool := (.leaf ⟨((1595, -7220, 6740), (-6380,
    -5965, -4880), (7540,
    -3520, -5555)), 3, 0, 20, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0209 : BasePool := (.leaf ⟨((2005, -7960, 5720), (6040,
    -3595, -7120), (7720,
    4880, 4085)), 4, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0210 : BasePool := (.node gPool8p28_pool28_part_0208
    gPool8p28_pool28_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0211 : BasePool := (.node gPool8p28_pool28_part_0207
    gPool8p28_pool28_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0212 : BasePool := (.leaf ⟨((6955, -1960, 6920), (4840,
    -5845,
    -6520), (5320, 7880, -3115)), 4, 0, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0213 : BasePool := (.leaf ⟨((9365, 3520, -80), (3520,
    -9355,
    440),
    (80, -440, -9995)), 4, 0, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0214 : BasePool := (.node gPool8p28_pool28_part_0212
    gPool8p28_pool28_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0215 : BasePool := (.leaf ⟨((3445, 6080, 7160), (8320,
    -5515, 680),
    (4360, 5720, -6955)), 4, 0, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0216 : BasePool := (.leaf ⟨((-5193, 7626, 3870), (-3090,
    -5895, 7470),
    (7974, 2682, 5415)), 0, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0217 : BasePool := (.node gPool8p28_pool28_part_0215
    gPool8p28_pool28_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0218 : BasePool := (.node gPool8p28_pool28_part_0214
    gPool8p28_pool28_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0219 : BasePool := (.node gPool8p28_pool28_part_0211
    gPool8p28_pool28_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0220 : BasePool := (.node gPool8p28_pool28_part_0204
    gPool8p28_pool28_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0221 : BasePool := (.leaf ⟨((-6087, 2790,
    7434), (5166, 8505, 1038), (-6030, 4470, -6615)), 0, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0222 : BasePool := (.leaf ⟨((2985, -3870, 8730),
    (-1098, -9225, -3714), (9486, 150, -3177)), 0, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0223 : BasePool := (.node gPool8p28_pool28_part_0221
    gPool8p28_pool28_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0224 : BasePool := (.leaf ⟨((-1305, 5130,
    -8490), (-9918, -825, 1026), (-174, 8550, 5193)), 0, 2, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0225 : BasePool := (.leaf ⟨((-8775, -342, 4794),
    (3870, 5415, 7470), (-2850, 8406, -4617)), 0, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0226 : BasePool := (.node gPool8p28_pool28_part_0224
    gPool8p28_pool28_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0227 : BasePool := (.node gPool8p28_pool28_part_0223
    gPool8p28_pool28_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0228 : BasePool := (.leaf ⟨((-1305, 9222,
    -3654), (9870, 1575, 450), (990, -3546, -9303)), 0, 5, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0229 : BasePool := (.leaf ⟨((7575, 162, 6534),
    (5130, -6345, -5790), (4050, 7734, -4887)), 0, 6, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0230 : BasePool := (.node gPool8p28_pool28_part_0228
    gPool8p28_pool28_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0231 : BasePool := (.leaf ⟨((-9495, -630,
    3090), (-3150, 2361, -9198), (-150, -9702, -2439)), 0, 6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0232 : BasePool := (.leaf ⟨((-7305, -3654,
    -5778), (1890, 7047, -6846), (6570, -6090, -4455)), 0, 6, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0233 : BasePool := (.node gPool8p28_pool28_part_0231
    gPool8p28_pool28_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0234 : BasePool := (.node gPool8p28_pool28_part_0230
    gPool8p28_pool28_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0235 : BasePool := (.node gPool8p28_pool28_part_0227
    gPool8p28_pool28_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0236 : BasePool := (.leaf ⟨((7795, 3760, 5020), (4640,
    -8845, -580), (4220, 2780, -8635)), 1, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0237 : BasePool := (.leaf ⟨((-2605, 3560, -8980), (-9640,
    -1555, 2180), (-620, 9220, 3835)), 1, 0, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0238 : BasePool := (.node gPool8p28_pool28_part_0236
    gPool8p28_pool28_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0239 : BasePool := (.leaf ⟨((9395, -640, 3380), (-3440,
    -1805, 9220), (20, -9820, -1915)), 1, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0240 : BasePool := (.leaf ⟨((-5965, 6380, 4880), (7220,
    1595, 6740), (3520, 7540, -5555)), 1, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0241 : BasePool := (.node gPool8p28_pool28_part_0239
    gPool8p28_pool28_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0242 : BasePool := (.node gPool8p28_pool28_part_0238
    gPool8p28_pool28_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0243 : BasePool := (.leaf ⟨((-9395, -3440, -20), (-640,
    1805, -9820), (3380, -9220, -1915)), 1, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0244 : BasePool := (.leaf ⟨((5845, -7880, -1960), (6520,
    3115, 6920), (-4840, -5320, 6955)), 2, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0245 : BasePool := (.node gPool8p28_pool28_part_0243
    gPool8p28_pool28_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0246 : BasePool := (.leaf ⟨((-8845, 580, 4640), (-3620,
    5435, -7580), (-2960, -8380, -4595)), 3, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0247 : BasePool := (.leaf ⟨((7955, 6040, -580), (4360,
    -6355, -6380), (-4220, 4820, -7685)), 3, 0, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0248 : BasePool := (.node gPool8p28_pool28_part_0246
    gPool8p28_pool28_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0249 : BasePool := (.node gPool8p28_pool28_part_0245
    gPool8p28_pool28_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0250 : BasePool := (.node gPool8p28_pool28_part_0242
    gPool8p28_pool28_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0251 : BasePool := (.node gPool8p28_pool28_part_0235
    gPool8p28_pool28_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0252 : BasePool := (.node gPool8p28_pool28_part_0220
    gPool8p28_pool28_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0253 : BasePool := (.node gPool8p28_pool28_part_0189
    gPool8p28_pool28_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0254 : BasePool := (.node gPool8p28_pool28_part_0126
    gPool8p28_pool28_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0255 : BasePool := (.leaf ⟨((-6955, 4360, -5720), (7160,
    3445,
    -6080), (-680, -8320, -5515)), 4, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0256 : BasePool := (.leaf ⟨((-7795, -1280, -6140),
    (-4880,
    -4915,
    7220), (-3940, 8620, 3205)), 4, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0257 : BasePool := (.node gPool8p28_pool28_part_0255
    gPool8p28_pool28_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0258 : BasePool := (.leaf ⟨((-9715, 2080, 1180), (-2320,
    -9395, -2540), (580, -2740, 9605)), 4, 0, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0259 : BasePool := (.leaf ⟨((-6125, -5380, -5800), (700,
    -7675, 6380), (-7880, 3500, 5075)), 4, 0, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0260 : BasePool := (.node gPool8p28_pool28_part_0258
    gPool8p28_pool28_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0261 : BasePool := (.node gPool8p28_pool28_part_0257
    gPool8p28_pool28_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0262 : BasePool := (.leaf ⟨((7305, 6390, 2430),
    (5454, -3303, -7710), (-4122, 6954, -5895)), 0, 1, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0263 : BasePool := (.leaf ⟨((-1305, 2610, -9570),
    (-6714, 6873, 2790), (7302, 6786, 855)), 0, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0264 : BasePool := (.node gPool8p28_pool28_part_0262
    gPool8p28_pool28_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0265 : BasePool := (.leaf ⟨((-7641, 4662, -4470),
    (-3762, -8841, -2790), (-5250, -450, 8505)), 0, 1, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0266 : BasePool := (.leaf ⟨((-9975, 450, -630), (-774,
    -5607, 8250), (18, 8274, 5625)), 0, 1, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0267 : BasePool := (.node gPool8p28_pool28_part_0265
    gPool8p28_pool28_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0268 : BasePool := (.node gPool8p28_pool28_part_0264
    gPool8p28_pool28_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0269 : BasePool := (.node gPool8p28_pool28_part_0261
    gPool8p28_pool28_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0270 : BasePool := (.leaf ⟨((4521, -522,
    8910), (-8478, 2871, 4470), (-2790, -9570, 855)), 0, 1, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0271 : BasePool := (.leaf ⟨((-8247, -4446, 3510),
    (3510, 855, 9330), (-4446, 8922, 855)), 0, 1, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0272 : BasePool := (.node gPool8p28_pool28_part_0270
    gPool8p28_pool28_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0273 : BasePool := (.leaf ⟨((567, 6930, -7194),
    (9306, -2985, -2142), (-3630, -6570, -6615)), 0, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0274 : BasePool := (.leaf ⟨((5481, -7830, 2958),
    (8370, 5145, -1890), (-42, 3510, 9369)), 0, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0275 : BasePool := (.node gPool8p28_pool28_part_0273
    gPool8p28_pool28_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0276 : BasePool := (.node gPool8p28_pool28_part_0272
    gPool8p28_pool28_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0277 : BasePool := (.leaf ⟨((-6873, 2790,
    -6714), (-6786, 855, 7302), (2610, 9570, 1305)), 0, 2, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0278 : BasePool := (.leaf ⟨((-9351, 3510, 582),
    (-2610, -5655, -7830), (-2418, -7470, 6201)), 0, 2, 20, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0279 : BasePool := (.node gPool8p28_pool28_part_0277
    gPool8p28_pool28_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0280 : BasePool := (.leaf ⟨((-1767, 5130,
    -8406), (4194, -7335, -5358), (-8910, -4470, -855)), 0, 2, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0281 : BasePool := (.leaf ⟨((9657, 1770,
    1926), (-174, 7785, -6282), (-2610, 6030, 7545)), 0, 2, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0282 : BasePool := (.node gPool8p28_pool28_part_0280
    gPool8p28_pool28_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0283 : BasePool := (.node gPool8p28_pool28_part_0279
    gPool8p28_pool28_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0284 : BasePool := (.node gPool8p28_pool28_part_0276
    gPool8p28_pool28_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0285 : BasePool := (.node gPool8p28_pool28_part_0269
    gPool8p28_pool28_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0286 : BasePool := (.leaf ⟨((9369, 3510, -42), (1890,
    -5145,
    -8370), (-2958, 7830, -5481)), 0, 3, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0287 : BasePool := (.leaf ⟨((-3879, 6030, -6978), (90,
    -7545, -6570), (-9222, -2610, 2871)), 0, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0288 : BasePool := (.node gPool8p28_pool28_part_0286
    gPool8p28_pool28_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0289 : BasePool := (.leaf ⟨((7929, 6090, 378), (-1470,
    1305,
    9810), (5922, -7830, 1929)), 0, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0290 : BasePool := (.leaf ⟨((-6327, 6630, -4014), (-4386,
    -7335, -5202), (-6390, -1530, 7545)), 0, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0291 : BasePool := (.node gPool8p28_pool28_part_0289
    gPool8p28_pool28_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0292 : BasePool := (.node gPool8p28_pool28_part_0288
    gPool8p28_pool28_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0293 : BasePool := (.leaf ⟨((-7575, 5130, -4050), (-162,
    -6345, -7734), (-6534, -5790, 4887)), 0,
    3, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0294 : BasePool := (.leaf ⟨((-3255, 7830, -5310), (9198,
    1305, -3714), (-2214, -6090, -7623)), 0, 3,
    24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0295 : BasePool := (.node gPool8p28_pool28_part_0293
    gPool8p28_pool28_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0296 : BasePool := (.leaf ⟨((-7305, -3654, 5778), (1890,
    7047, 6846), (-6570, 6090, -4455)), 0,
    5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0297 : BasePool := (.leaf ⟨((-5145, 7830, -3510), (-8370,
    -5481, 42), (-1890, 2958, 9369)), 0, 5, 1,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0298 : BasePool := (.node gPool8p28_pool28_part_0296
    gPool8p28_pool28_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0299 : BasePool := (.node gPool8p28_pool28_part_0295
    gPool8p28_pool28_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0300 : BasePool := (.node gPool8p28_pool28_part_0292
    gPool8p28_pool28_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0301 : BasePool := (.leaf ⟨((-7305, 5778, 3654), (6570,
    4455, 6090), (1890, 6846,
    -7047)), 0, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0302 : BasePool := (.leaf ⟨((7785, -6282, 174), (-6030,
    -7545, -2610), (1770, 1926,
    -9657)), 0, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0303 : BasePool := (.node gPool8p28_pool28_part_0301
    gPool8p28_pool28_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0304 : BasePool := (.leaf ⟨((-9225, -1098, -3714),
    (-3870,
    2985, 8730), (150, 9486,
    -3177)), 0, 5, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0305 : BasePool := (.leaf ⟨((8505, 3930, -3510), (5250,
    -5751, 6282), (450, -7182,
    -6951)), 0, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0306 : BasePool := (.node gPool8p28_pool28_part_0304
    gPool8p28_pool28_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0307 : BasePool := (.node gPool8p28_pool28_part_0303
    gPool8p28_pool28_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0308 : BasePool := (.leaf ⟨((-8775, 1386, -4602), (-3150,
    5577, 7686),
    (3630, 8190, -4455)), 0, 5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0309 : BasePool := (.leaf ⟨((-855, -6786, 7302), (2790,
    6873, 6714), (-9570,
    2610, 1305)), 0, 5, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0310 : BasePool := (.node gPool8p28_pool28_part_0308
    gPool8p28_pool28_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0311 : BasePool := (.leaf ⟨((-6345, 7470, 2010), (5130,
    6009, -6138), (-5790,
    -2862, -7641)), 0, 5, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0312 : BasePool := (.leaf ⟨((8505, -450, 5250), (2790,
    8841,
    -3762), (-4470, 4662,
    7641)), 0, 5, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0313 : BasePool := (.node gPool8p28_pool28_part_0311
    gPool8p28_pool28_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0314 : BasePool := (.node gPool8p28_pool28_part_0310
    gPool8p28_pool28_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0315 : BasePool := (.node gPool8p28_pool28_part_0307
    gPool8p28_pool28_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0316 : BasePool := (.node gPool8p28_pool28_part_0300
    gPool8p28_pool28_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0317 : BasePool := (.node gPool8p28_pool28_part_0285
    gPool8p28_pool28_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0318 : BasePool := (.leaf ⟨((-4455, 8910, 930),
    (-8730, -4551, 1782), (2010, -18, 9801)), 0, 5, 22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0319 : BasePool := (.leaf ⟨((9495, -498, 3114), (-1770,
    7335, 6570), (-2610, -6786, 6873)), 0, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0320 : BasePool := (.node gPool8p28_pool28_part_0318
    gPool8p28_pool28_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0321 : BasePool := (.leaf ⟨((3255, -1494, 9342), (1890,
    9783, 906), (-9270, 1470, 3465)), 0, 6, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0322 : BasePool := (.leaf ⟨((6615, -7506, -42), (6570,
    5817,
    -4806), (3630, 3150, 8775)), 0, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0323 : BasePool := (.node gPool8p28_pool28_part_0321
    gPool8p28_pool28_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0324 : BasePool := (.node gPool8p28_pool28_part_0320
    gPool8p28_pool28_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0325 : BasePool := (.leaf ⟨((1305, -990, 9870),
    (-7830, 6009, 1638), (-6090, -7938, 9)), 0, 6, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0326 : BasePool := (.leaf ⟨((6345, 7182, 2874), (-630,
    -3225, 9450), (7710, -6174, -1593)), 0, 6, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0327 : BasePool := (.node gPool8p28_pool28_part_0325
    gPool8p28_pool28_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0328 : BasePool := (.leaf ⟨((-3255, -450, -9450),
    (7830, 5481, -2958), (5310, -8358, -1431)), 0, 6, 24, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0329 : BasePool := (.leaf ⟨((-9995, -80, -440), (80,
    9365, -3520), (440, -3520, -9355)), 1, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0330 : BasePool := (.node gPool8p28_pool28_part_0328
    gPool8p28_pool28_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0331 : BasePool := (.node gPool8p28_pool28_part_0327
    gPool8p28_pool28_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0332 : BasePool := (.node gPool8p28_pool28_part_0324
    gPool8p28_pool28_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0333 : BasePool := (.leaf ⟨((1165,
    -9920, 580), (1520, 755, 9860), (-9820, -1060, 1595)), 1, 0, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0334 : BasePool := (.leaf ⟨((-3605, 9040,
    -2320), (5840, 245, -8120), (-7280, -4280, -5365)), 2, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0335 : BasePool := (.node gPool8p28_pool28_part_0333
    gPool8p28_pool28_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0336 : BasePool := (.leaf ⟨((-9325,
    -3100, -1880), (-3620, 7675, 5300), (-200, 5620, -8275)), 2, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0337 : BasePool := (.leaf ⟨((-7675,
    -6380, -700), (-3500, 5075, -7880), (5380, -5800, -6125)), 3, 0, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0338 : BasePool := (.node gPool8p28_pool28_part_0336
    gPool8p28_pool28_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0339 : BasePool := (.node gPool8p28_pool28_part_0335
    gPool8p28_pool28_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0340 : BasePool := (.leaf ⟨((-2005, 7720, -6040), (5720,
    -4085, -7120), (-7960, -4880, -3595)), 3, 0, 19, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0341 : BasePool := (.leaf ⟨((2605, -9580, -1240), (-8620,
    -2885, 4180), (-4360, -20, -9005)), 4, 0, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0342 : BasePool := (.node gPool8p28_pool28_part_0340
    gPool8p28_pool28_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0343 : BasePool := (.leaf ⟨((-5751, 7182, 3930), (-6282,
    -6951, 3510), (5250, -450, 8505)), 0, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0344 : BasePool := (.leaf ⟨((-8247, -4446, -3510), (3510,
    855, -9330), (4446, -8922, 855)), 0, 1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0345 : BasePool := (.node gPool8p28_pool28_part_0343
    gPool8p28_pool28_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0346 : BasePool := (.node gPool8p28_pool28_part_0342
    gPool8p28_pool28_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0347 : BasePool := (.node gPool8p28_pool28_part_0339
    gPool8p28_pool28_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0348 : BasePool := (.node gPool8p28_pool28_part_0332
    gPool8p28_pool28_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0349 : BasePool := (.leaf ⟨((9783, -906, 1890), (-1470,
    3465, 9270), (-1494, -9342,
    3255)), 0, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0350 : BasePool := (.leaf ⟨((7065, -6930, 1470), (6426,
    7143, 2790), (-2982, -1026, 9495)),
    0, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0351 : BasePool := (.node gPool8p28_pool28_part_0349
    gPool8p28_pool28_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0352 : BasePool := (.leaf ⟨((7977, 5886, -1350), (5130,
    -7785, -3630), (-3186, 2202,
    -9225)), 0, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0353 : BasePool := (.leaf ⟨((2727, -8814, 3870), (-2010,
    -4455, -8730), (9414, 1602,
    -2985)), 0, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0354 : BasePool := (.node gPool8p28_pool28_part_0352
    gPool8p28_pool28_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0355 : BasePool := (.node gPool8p28_pool28_part_0351
    gPool8p28_pool28_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0356 : BasePool := (.leaf ⟨((5751, 5118, 6390), (7818,
    -5751, -2430),
    (2430, 6390, -7305)), 0, 1, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0357 : BasePool := (.leaf ⟨((-8793, -774, -4710), (-4770,
    1065, 8730), (-174,
    9918, -1305)), 0, 1, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0358 : BasePool := (.node gPool8p28_pool28_part_0356
    gPool8p28_pool28_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0359 : BasePool := (.leaf ⟨((-5415, -3870, -7470),
    (-7974,
    5193, 3090),
    (2682, 7626, -5895)), 0, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0360 : BasePool := (.leaf ⟨((7545, 5310, 3870), (5706,
    -8217, 150), (3258,
    2094, -9225)), 0, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0361 : BasePool := (.node gPool8p28_pool28_part_0359
    gPool8p28_pool28_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0362 : BasePool := (.node gPool8p28_pool28_part_0358
    gPool8p28_pool28_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0363 : BasePool := (.node gPool8p28_pool28_part_0355
    gPool8p28_pool28_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0364 : BasePool := (.leaf ⟨((-7929, -5922, 1470), (378,
    1929, 9810), (-6090, 7830, -1305)), 0, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0365 : BasePool := (.leaf ⟨((2985, -6570, 6930), (8334,
    5337,
    1470), (-4662, 5334, 7065)), 0, 1, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0366 : BasePool := (.node gPool8p28_pool28_part_0364
    gPool8p28_pool28_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0367 : BasePool := (.leaf ⟨((8439, -4698, -2610), (-5202,
    -8361, -1770), (-1350, 2850, -9495)), 0, 1, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0368 : BasePool := (.leaf ⟨((4599, -6570, 5982), (-1890,
    -7305, -6570), (8682, 1890, -4599)), 0, 2, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0369 : BasePool := (.node gPool8p28_pool28_part_0367
    gPool8p28_pool28_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0370 : BasePool := (.node gPool8p28_pool28_part_0366
    gPool8p28_pool28_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0371 : BasePool := (.leaf ⟨((7641, -5250,
    -3762), (4470, 8505, -2790), (4662, 450, 8841)), 0, 2, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0372 : BasePool := (.leaf ⟨((-8679, 4950, 522),
    (-990, -2745, 9570), (4878, 8250, 2871)), 0, 3, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0373 : BasePool := (.node gPool8p28_pool28_part_0371
    gPool8p28_pool28_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0374 : BasePool := (.leaf ⟨((8217, -150, -5706),
    (2094, -9225, 3258), (-5310, -3870, -7545)), 0, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0375 : BasePool := (.leaf ⟨((9225, 3630, -1350),
    (2202, -7785, -5886), (-3186, 5130, -7977)), 0, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0376 : BasePool := (.node gPool8p28_pool28_part_0374
    gPool8p28_pool28_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0377 : BasePool := (.node gPool8p28_pool28_part_0373
    gPool8p28_pool28_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0378 : BasePool := (.node gPool8p28_pool28_part_0370
    gPool8p28_pool28_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0379 : BasePool := (.node gPool8p28_pool28_part_0363
    gPool8p28_pool28_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0380 : BasePool := (.node gPool8p28_pool28_part_0348
    gPool8p28_pool28_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0381 : BasePool := (.node gPool8p28_pool28_part_0317
    gPool8p28_pool28_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0382 : BasePool := (.leaf ⟨((-4089, 7830, -4698), (8910,
    2295, -3930), (-1998, -5790, -7911)), 0,
    3, 5, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0383 : BasePool := (.leaf ⟨((9495, 1770, -2610), (-498,
    -7335, -6786), (-3114, 6570, -6873)), 0, 3, 6,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0384 : BasePool := (.node gPool8p28_pool28_part_0382
    gPool8p28_pool28_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0385 : BasePool := (.leaf ⟨((-9513, -450, -3066), (-234,
    9975, -738), (3090, -630, -9495)), 0, 3, 10,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0386 : BasePool := (.leaf ⟨((5655, -7830, 2610), (8082,
    5895, 174), (-1674, 2010, 9657)), 0, 3, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0387 : BasePool := (.node gPool8p28_pool28_part_0385
    gPool8p28_pool28_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0388 : BasePool := (.node gPool8p28_pool28_part_0384
    gPool8p28_pool28_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0389 : BasePool := (.leaf ⟨((7047, 6090, 3654), (-1554,
    6345, -7578), (-6930, 4770, 5415)), 0, 3,
    19, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0390 : BasePool := (.leaf ⟨((3255, -7290, 6030), (-450,
    -6489, -7602), (9450, 2202, -2439)), 0, 5, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0391 : BasePool := (.node gPool8p28_pool28_part_0389
    gPool8p28_pool28_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0392 : BasePool := (.leaf ⟨((-7335, -5358, -4194), (4470,
    855, -8910), (5130, -8406, 1767)), 0, 5,
    14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0393 : BasePool := (.leaf ⟨((-6615, -6846, -3078),
    (-4470,
    297, 8946), (-6030, 7290, -3255)), 0, 5, 20,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0394 : BasePool := (.node gPool8p28_pool28_part_0392
    gPool8p28_pool28_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0395 : BasePool := (.node gPool8p28_pool28_part_0391
    gPool8p28_pool28_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0396 : BasePool := (.node gPool8p28_pool28_part_0388
    gPool8p28_pool28_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0397 : BasePool := (.leaf ⟨((3255, -9270, 1890), (4050,
    -441, -9138), (8550, 3738,
    3609)), 0, 5, 22, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0398 : BasePool := (.leaf ⟨((-4455, -930, -8910), (2010,
    -9801, 18), (-8730, -1782,
    4551)), 0, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0399 : BasePool := (.node gPool8p28_pool28_part_0397
    gPool8p28_pool28_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0400 : BasePool := (.leaf ⟨((-4455, 6570, 6090), (8190,
    231,
    5742), (3630, 7542,
    -5481)), 0, 6, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0401 : BasePool := (.leaf ⟨((-7335, -4386, -5202), (6630,
    -6327, -4014), (-1530, -6390,
    7545)), 0, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0402 : BasePool := (.node gPool8p28_pool28_part_0400
    gPool8p28_pool28_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0403 : BasePool := (.node gPool8p28_pool28_part_0399
    gPool8p28_pool28_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0404 : BasePool := (.leaf ⟨((8435, -2980, -4480), (-5380,
    -4795, -6940),
    (-80, 8260, -5645)), 1, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0405 : BasePool := (.leaf ⟨((-3205, 9460, -580), (9260,
    2995, -2320), (-2020,
    -1280, -9715)), 3, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0406 : BasePool := (.node gPool8p28_pool28_part_0404
    gPool8p28_pool28_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0407 : BasePool := (.leaf ⟨((-2583, 7506, -6090), (-3510,
    5145, 7830),
    (9006, 4158, 1305)), 0, 1, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0408 : BasePool := (.leaf ⟨((-4953, 7146, 4950), (-7470,
    -585, -6630), (-4446,
    -6978, 5625)), 0, 1, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0409 : BasePool := (.node gPool8p28_pool28_part_0407
    gPool8p28_pool28_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0410 : BasePool := (.node gPool8p28_pool28_part_0406
    gPool8p28_pool28_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0411 : BasePool := (.node gPool8p28_pool28_part_0403
    gPool8p28_pool28_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0412 : BasePool := (.node gPool8p28_pool28_part_0396
    gPool8p28_pool28_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0413 : BasePool := (.leaf ⟨((6009, -1638, 7830),
    (7938, 9, -6090), (990, 9870, 1305)), 0, 1, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0414 : BasePool := (.leaf ⟨((-4521, -2790, -8478),
    (-8910,
    855, 4470), (-522, 9570, -2871)), 0, 2, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0415 : BasePool := (.node gPool8p28_pool28_part_0413
    gPool8p28_pool28_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0416 : BasePool := (.leaf ⟨((-6489, 450, -7602), (7290,
    3255, -6030), (2202, -9450, -2439)), 0, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0417 : BasePool := (.leaf ⟨((7641, -5250, 3762), (4470,
    8505,
    2790), (-4662, -450, 8841)), 0, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0418 : BasePool := (.node gPool8p28_pool28_part_0416
    gPool8p28_pool28_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0419 : BasePool := (.node gPool8p28_pool28_part_0415
    gPool8p28_pool28_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0420 : BasePool := (.leaf ⟨((-1593, 9450, 2874),
    (-6174, -3225, 7182), (7710, -630, 6345)), 0, 3, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0421 : BasePool := (.leaf ⟨((8631, -150, -5058), (1470,
    -9495, 2790), (-4842, -3150, -8169)), 0, 3, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0422 : BasePool := (.node gPool8p28_pool28_part_0420
    gPool8p28_pool28_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0423 : BasePool := (.leaf ⟨((-9225, -3870, 150),
    (3258, -7545, 5706), (-2094, 5310, 8217)), 0, 3, 24, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0424 : BasePool := (.leaf ⟨((-7545, 5202, -4014), (1530,
    7335, 6630), (6390, 4386, -6327)), 0, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0425 : BasePool := (.node gPool8p28_pool28_part_0423
    gPool8p28_pool28_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0426 : BasePool := (.node gPool8p28_pool28_part_0422
    gPool8p28_pool28_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0427 : BasePool := (.node gPool8p28_pool28_part_0419
    gPool8p28_pool28_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0428 : BasePool := (.leaf ⟨((-4455,
    6570, -6090), (8190, 231, -5742), (-3630, -7542, -5481)), 0, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0429 : BasePool := (.leaf ⟨((8505, -5166,
    1038), (-2790, -6087, -7434), (4470, 6030, -6615)), 0, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0430 : BasePool := (.node gPool8p28_pool28_part_0428
    gPool8p28_pool28_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0431 : BasePool := (.leaf ⟨((2827,
    -2864, 9160), (1936, 9523, 2380), (-9400, 1100, 3245)), 1, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0432 : BasePool := (.leaf ⟨((9395, -2740,
    -2080), (332, -5299, 8480), (-3424, -8032, -4885)), 1, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0433 : BasePool := (.node gPool8p28_pool28_part_0431
    gPool8p28_pool28_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0434 : BasePool := (.node gPool8p28_pool28_part_0430
    gPool8p28_pool28_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0435 : BasePool := (.leaf ⟨((109, 1912, 9820), (-6520,
    -7435, 1520), (7588, -6416, 1165)), 1, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0436 : BasePool := (.leaf ⟨((-7829, -3872, -4880), (1120,
    6835, -7220), (6128, -6196, -4915)), 1, 1, 20, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0437 : BasePool := (.node gPool8p28_pool28_part_0435
    gPool8p28_pool28_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0438 : BasePool := (.leaf ⟨((8939, 4352, -1120), (-4480,
    8435, -2980), (-352, 3164, 9485)), 1, 1, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0439 : BasePool := (.leaf ⟨((3835, -2180, 8980), (-5036,
    -8645, 52), (7748, -4540, -4411)), 1, 2, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0440 : BasePool := (.node gPool8p28_pool28_part_0438
    gPool8p28_pool28_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0441 : BasePool := (.node gPool8p28_pool28_part_0437
    gPool8p28_pool28_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0442 : BasePool := (.node gPool8p28_pool28_part_0434
    gPool8p28_pool28_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0443 : BasePool := (.node gPool8p28_pool28_part_0427
    gPool8p28_pool28_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0444 : BasePool := (.node gPool8p28_pool28_part_0412
    gPool8p28_pool28_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0445 : BasePool := (.leaf ⟨((-7987, -340, -6016), (-4820,
    6355, 6040), (3616, 7720,
    -5237)), 1, 2, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0446 : BasePool := (.leaf ⟨((-5075, -620, -8600), (-4756,
    8525, 2192), (7192, 5200,
    -4619)), 1, 2, 2, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0447 : BasePool := (.node gPool8p28_pool28_part_0445
    gPool8p28_pool28_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0448 : BasePool := (.leaf ⟨((6707, -4960, -5524), (6560,
    7445, 1280), (3476,
    -4480, 8243)), 1, 2, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0449 : BasePool := (.leaf ⟨((3541, -8600, 3688), (-1912,
    -4525, -8716), (9160, 2380,
    -3245)), 1, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0450 : BasePool := (.node gPool8p28_pool28_part_0448
    gPool8p28_pool28_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0451 : BasePool := (.node gPool8p28_pool28_part_0447
    gPool8p28_pool28_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0452 : BasePool := (.leaf ⟨((6635, -5680, 4880), (-2416,
    -7795, -5788),
    (7088, 2660, -6541)), 1, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0453 : BasePool := (.leaf ⟨((-6005, 6520, -4640), (-7736,
    -3245, 5452),
    (2048, 6860, 6989)), 1, 2, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0454 : BasePool := (.node gPool8p28_pool28_part_0452
    gPool8p28_pool28_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0455 : BasePool := (.leaf ⟨((-9845, -1280, 1240), (-224,
    7795, 6268),
    (-1768, 6140, -7699)), 1, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0456 : BasePool := (.leaf ⟨((8435, -5380, 80), (-1796,
    -2675, 9472), (-5072,
    -8000, -3221)), 1, 2, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0457 : BasePool := (.node gPool8p28_pool28_part_0455
    gPool8p28_pool28_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0458 : BasePool := (.node gPool8p28_pool28_part_0454
    gPool8p28_pool28_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0459 : BasePool := (.node gPool8p28_pool28_part_0451
    gPool8p28_pool28_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0460 : BasePool := (.leaf ⟨((4757, -8800, 176), (-1760,
    -755, 9820), (-8624, -4700, -1907)), 1, 2, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0461 : BasePool := (.leaf ⟨((-1925, 8620, -4700), (-9244,
    -3205, -2092), (-3308, 3940, 8581)), 1, 2, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0462 : BasePool := (.node gPool8p28_pool28_part_0460
    gPool8p28_pool28_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0463 : BasePool := (.leaf ⟨((2939, -6460, 7052),
    (8852, -955, -4564), (3620, 7580, 5435)), 1, 2, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0464 : BasePool := (.leaf ⟨((8891, 1340, 4388), (4588,
    -2555, -8516), (-20, 9580, -2885)), 1, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0465 : BasePool := (.node gPool8p28_pool28_part_0463
    gPool8p28_pool28_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0466 : BasePool := (.node gPool8p28_pool28_part_0462
    gPool8p28_pool28_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0467 : BasePool := (.leaf ⟨((-3955, 9020,
    1760), (836, -1555, 9848), (9152, 4040, -139)), 1, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0468 : BasePool := (.leaf ⟨((8525, 5120, 1100),
    (3616, -4235, -8312), (-3788, 7480, -5459)), 1, 2, 13, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0469 : BasePool := (.node gPool8p28_pool28_part_0467
    gPool8p28_pool28_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0470 : BasePool := (.leaf ⟨((-9715, -2020,
    1280), (-2204, 5485, -8072), (928, -8120, -5771)), 1, 2, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0471 : BasePool := (.leaf ⟨((-1453, 3380,
    -9304), (-9100, 3245, 2600), (3896, 8840, 2603)), 1, 2, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0472 : BasePool := (.node gPool8p28_pool28_part_0470
    gPool8p28_pool28_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0473 : BasePool := (.node gPool8p28_pool28_part_0469
    gPool8p28_pool28_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0474 : BasePool := (.node gPool8p28_pool28_part_0466
    gPool8p28_pool28_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0475 : BasePool := (.node gPool8p28_pool28_part_0459
    gPool8p28_pool28_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0476 : BasePool := (.leaf ⟨((7885, 5680, 2380), (-2864,
    6805, -6752), (-5452, 4640, 6989)), 1, 2, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0477 : BasePool := (.leaf ⟨((3451, -8780, -3332), (8932,
    4165, -1724), (2900, -2380, 9275)), 1, 2, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0478 : BasePool := (.node gPool8p28_pool28_part_0476
    gPool8p28_pool28_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0479 : BasePool := (.leaf ⟨((1939, -9800, -548), (9352,
    1675, 3136), (-2980, -1120, 9485)), 1, 2, 24, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0480 : BasePool := (.leaf ⟨((-725, 3016, -9512), (9880,
    1555, -260), (1400, -9412, -3091)), 1, 5, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0481 : BasePool := (.node gPool8p28_pool28_part_0479
    gPool8p28_pool28_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0482 : BasePool := (.node gPool8p28_pool28_part_0478
    gPool8p28_pool28_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0483 : BasePool := (.leaf ⟨((3835, -5876, 7132), (9220,
    1915, -3380), (620, 7868, 6149)), 1, 5, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0484 : BasePool := (.leaf ⟨((5555, 7340, 3920), (-6740,
    6733, -3056), (-4880, -944, 8683)), 1, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0485 : BasePool := (.node gPool8p28_pool28_part_0483
    gPool8p28_pool28_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0486 : BasePool := (.leaf ⟨((-1555, 9656, 2108), (-7480,
    245, -6640), (-6460, -2608, 7181)), 1, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0487 : BasePool := (.leaf ⟨((8845, -1340, 4480), (580,
    -9197, -3896), (4640, 3704, -8053)), 1, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0488 : BasePool := (.node gPool8p28_pool28_part_0486
    gPool8p28_pool28_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0489 : BasePool := (.node gPool8p28_pool28_part_0485
    gPool8p28_pool28_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0490 : BasePool := (.node gPool8p28_pool28_part_0482
    gPool8p28_pool28_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0491 : BasePool := (.leaf ⟨((6355, -2936, -7148), (7720,
    2005, 6040), (-340, -9352, 3539)),
    1, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0492 : BasePool := (.leaf ⟨((4205, -7588, -4984), (4060,
    -3341, 8512), (-8120, -5600, 1675)), 1,
    5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0493 : BasePool := (.node gPool8p28_pool28_part_0491
    gPool8p28_pool28_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0494 : BasePool := (.leaf ⟨((-9275, -1724, -3332),
    (-2380,
    -4165, 8780), (-2900, 8932,
    3451)), 1, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0495 : BasePool := (.leaf ⟨((2675, -3172, 9104), (-6500,
    -7571, -728), (7120, -5720,
    -4085)), 1, 5, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0496 : BasePool := (.node gPool8p28_pool28_part_0494
    gPool8p28_pool28_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0497 : BasePool := (.node gPool8p28_pool28_part_0493
    gPool8p28_pool28_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0498 : BasePool := (.leaf ⟨((-5995, 1856, -7792), (4480,
    8845, -1340),
    (6640, -4292, -6131)), 1, 5, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0499 : BasePool := (.leaf ⟨((9205, -3920, 40), (3920,
    9203,
    -196), (40, 196,
    10003)), 1, 5, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0500 : BasePool := (.node gPool8p28_pool28_part_0498
    gPool8p28_pool28_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0501 : BasePool := (.leaf ⟨((955, -9716, 2188), (9820,
    1285,
    1420), (-1660, 2012,
    9659)), 1, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0502 : BasePool := (.leaf ⟨((-2555, 6820, -6860), (-8780,
    -4613, -1316), (-4060, 5684,
    7163)), 1, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0503 : BasePool := (.node gPool8p28_pool28_part_0501
    gPool8p28_pool28_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0504 : BasePool := (.node gPool8p28_pool28_part_0500
    gPool8p28_pool28_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0505 : BasePool := (.node gPool8p28_pool28_part_0497
    gPool8p28_pool28_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0506 : BasePool := (.node gPool8p28_pool28_part_0490
    gPool8p28_pool28_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0507 : BasePool := (.node gPool8p28_pool28_part_0475
    gPool8p28_pool28_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0508 : BasePool := (.node gPool8p28_pool28_part_0444
    gPool8p28_pool28_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0509 : BasePool := (.node gPool8p28_pool28_part_0381
    gPool8p28_pool28_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p28_pool28_part_0510 : BasePool := (.node gPool8p28_pool28_part_0254
    gPool8p28_pool28_part_0509)

/-- Generated certificate root. -/
noncomputable def pool28 : BasePool := gPool8p28_pool28_part_0510

theorem pool28_ok : poolValid 23 29 dirs23 dirs29 pool28 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
