/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p0 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool0` for the quad geo pool6p0 case. -/
noncomputable abbrev gPool6p0_pool0Part0000 : BasePool := (.leaf ⟨((-2755, -5510, -5510), (-5510,
    -2755, 5510), (-5510, 5510, -2755)), 4, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0001 : BasePool := (.leaf ⟨((4959, 6612, 0), (6612, -4959,
    0),
    (0, 0, -8265)), 0, 1, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0002 : BasePool := (.node gPool6p0_pool0Part0000
    gPool6p0_pool0Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0003 : BasePool := (.leaf ⟨((-8265, 0, 0), (0, 4959, 6612),
    (0, 6612,
    -4959)), 0, 5, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0004 : BasePool := (.leaf ⟨((6525, 2610, -4350), (4350,
    -6525,
    2610), (-2610, -4350,
    -6525)), 0, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0005 : BasePool := (.node gPool6p0_pool0Part0003
    gPool6p0_pool0Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0006 : BasePool := (.node gPool6p0_pool0Part0002
    gPool6p0_pool0Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0007 : BasePool := (.leaf ⟨((-3135, -3420, -6840), (-3420,
    -5985, 4560),
    (-6840, 4560, 855)), 0, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0008 : BasePool := (.leaf ⟨((-5985, 4560, -3420), (4560,
    855,
    -6840), (-3420,
    -6840, -3135)), 0, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0009 : BasePool := (.node gPool6p0_pool0Part0007
    gPool6p0_pool0Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0010 : BasePool := (.leaf ⟨((7105, 4060, -1160), (-4060,
    5945,
    -4060),
    (-1160, 4060, 7105)), 1, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0011 : BasePool := (.leaf ⟨((-3335, 4060, -6380), (580,
    -6815,
    -4640), (-7540,
    -2320, 2465)), 1, 0, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0012 : BasePool := (.node gPool6p0_pool0Part0010
    gPool6p0_pool0Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0013 : BasePool := (.node gPool6p0_pool0Part0009
    gPool6p0_pool0Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0014 : BasePool := (.node gPool6p0_pool0Part0006
    gPool6p0_pool0Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0015 : BasePool := (.leaf ⟨((7105, -4060, -1160), (4060,
    5945, 4060), (-1160, -4060, 7105)), 3, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0016 : BasePool := (.leaf ⟨((-3335, -7540, 580), (6380,
    -2465,
    4640), (-4060, 2320, 6815)), 3, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0017 : BasePool := (.node gPool6p0_pool0Part0015
    gPool6p0_pool0Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0018 : BasePool := (.leaf ⟨((-435, -2610, -7830), (-4698,
    6525,
    -1914), (6786, 4350, -1827)), 0, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0019 : BasePool := (.leaf ⟨((7395, -2610, -2610), (522,
    6525,
    -5046),
    (3654, 4350, 6003)), 0, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0020 : BasePool := (.node gPool6p0_pool0Part0018
    gPool6p0_pool0Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0021 : BasePool := (.node gPool6p0_pool0Part0017
    gPool6p0_pool0Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0022 : BasePool := (.leaf ⟨((-2349, -7830, -1218), (2610,
    435,
    -7830), (7482, -2610, 2349)), 0, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0023 : BasePool := (.leaf ⟨((7315, -3230, 2090), (3610,
    7315,
    -1330),
    (-1330, 2090, 7885)), 2, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0024 : BasePool := (.node gPool6p0_pool0Part0022
    gPool6p0_pool0Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0025 : BasePool := (.leaf ⟨((-1235, -7790, -2470), (-8170,
    1235, 190),
    (190, 2470, -7885)), 2, 0, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0026 : BasePool := (.leaf ⟨((1805, 7790, 2090), (-5510,
    2755,
    -5510), (-5890,
    -190, 5795)), 1, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0027 : BasePool := (.node gPool6p0_pool0Part0025
    gPool6p0_pool0Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0028 : BasePool := (.node gPool6p0_pool0Part0024
    gPool6p0_pool0Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0029 : BasePool := (.node gPool6p0_pool0Part0021
    gPool6p0_pool0Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0030 : BasePool := (.node gPool6p0_pool0Part0014
    gPool6p0_pool0Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0031 : BasePool := (.leaf ⟨((-3325, -5890, -4750),
    (3610, 3325, -6650), (6650, -4750, 1235)), 1, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0032 : BasePool := (.leaf ⟨((-7885, 2470, -190), (190,
    1235, 8170), (2470, 7790, -1235)), 3, 0, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0033 : BasePool := (.node gPool6p0_pool0Part0031
    gPool6p0_pool0Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0034 : BasePool := (.leaf ⟨((3591, 6612, -3420), (-4788,
    4959, 4560), (5700, 0, 5985)), 0, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0035 : BasePool := (.leaf ⟨((4161, 2052, 6840), (2052,
    7239,
    -3420),
    (-6840, 3420, 3135)), 0, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0036 : BasePool := (.node gPool6p0_pool0Part0034
    gPool6p0_pool0Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0037 : BasePool := (.node gPool6p0_pool0Part0033
    gPool6p0_pool0Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0038 : BasePool := (.leaf ⟨((-4617, 456, -6840), (6840,
    855,
    -4560), (456, -8208, -855)), 0, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0039 : BasePool := (.leaf ⟨((5985, 3420, 4560), (-1596,
    7353,
    -3420),
    (-5472, 1596, 5985)), 0, 4, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0040 : BasePool := (.node gPool6p0_pool0Part0038
    gPool6p0_pool0Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0041 : BasePool := (.leaf ⟨((-855, -2736, -7752), (-4560,
    -6327,
    2736), (-6840, 4560, -855)), 0, 6, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0042 : BasePool := (.leaf ⟨((-5985, -4560, -3420), (0,
    -4959,
    6612),
    (-5700, 4788, 3591)), 0, 6, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0043 : BasePool := (.node gPool6p0_pool0Part0041
    gPool6p0_pool0Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0044 : BasePool := (.node gPool6p0_pool0Part0040
    gPool6p0_pool0Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0045 : BasePool := (.node gPool6p0_pool0Part0037
    gPool6p0_pool0Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0046 : BasePool := (.leaf ⟨((-4959, 0, -6612),
    (-4560, -5985, 3420), (-4788, 5700, 3591)), 0, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0047 : BasePool := (.leaf ⟨((8151, 0, -1368), (0, 8265,
    0), (1368, 0, 8151)), 0, 3, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0048 : BasePool := (.node gPool6p0_pool0Part0046
    gPool6p0_pool0Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0049 : BasePool := (.leaf ⟨((-7353, 3420, -1596), (1596,
    5985,
    5472),
    (3420, 4560, -5985)), 0, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0050 : BasePool := (.leaf ⟨((-5985, -3420, 4560), (5700,
    -3591, 4788), (0,
    6612, 4959)), 0, 6, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0051 : BasePool := (.node gPool6p0_pool0Part0049
    gPool6p0_pool0Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0052 : BasePool := (.node gPool6p0_pool0Part0048
    gPool6p0_pool0Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0053 : BasePool := (.leaf ⟨((5887, 1160, -5684), (5800,
    -1015,
    5800),
    (116, -8120, -1537)), 3, 2, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0054 : BasePool := (.leaf ⟨((7511, -1160, 3248), (-2552,
    -7105, 3364), (2320,
    -4060, -6815)), 3, 2, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0055 : BasePool := (.node gPool6p0_pool0Part0053
    gPool6p0_pool0Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0056 : BasePool := (.leaf ⟨((2233, -4060, 6844), (-6380,
    3335,
    4060),
    (-4756, -6380, -2233)), 3, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0057 : BasePool := (.leaf ⟨((7511, 1160, 3248), (2552,
    -7105,
    -3364),
    (2320, 4060, -6815)), 1, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0058 : BasePool := (.node gPool6p0_pool0Part0056
    gPool6p0_pool0Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0059 : BasePool := (.node gPool6p0_pool0Part0055
    gPool6p0_pool0Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0060 : BasePool := (.node gPool6p0_pool0Part0052
    gPool6p0_pool0Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0061 : BasePool := (.node gPool6p0_pool0Part0045
    gPool6p0_pool0Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0062 : BasePool := (.node gPool6p0_pool0Part0030
    gPool6p0_pool0Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0063 : BasePool := (.leaf ⟨((6583,
    -4640, -1856), (-4640, -6815, 580), (-1856, 580, -8033)), 1, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0064 : BasePool := (.leaf ⟨((-8033, 580,
    1856), (-580, 6815, -4640), (-1856, -4640, -6583)), 2, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0065 : BasePool := (.node gPool6p0_pool0Part0063
    gPool6p0_pool0Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0066 : BasePool := (.leaf ⟨((7337,
    2320, -3016), (-2320, -2465, -7540), (-3016, 7540, -1537)), 3, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0067 : BasePool := (.leaf ⟨((6815,
    -3364, -3248), (-4060, -7105, -1160), (-2320, 2552, -7511)), 2, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0068 : BasePool := (.node gPool6p0_pool0Part0066
    gPool6p0_pool0Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0069 : BasePool := (.node gPool6p0_pool0Part0065
    gPool6p0_pool0Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0070 : BasePool := (.leaf ⟨((-3625, -1856, -7192), (-4640,
    6815, 580), (5800, 4292, -4031)), 3, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0071 : BasePool := (.leaf ⟨((-7105, 3944, 1508), (1160,
    -1015,
    8120), (4060, 7192, 319)), 1, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0072 : BasePool := (.node gPool6p0_pool0Part0070
    gPool6p0_pool0Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0073 : BasePool := (.leaf ⟨((-1537, -5684, -5800), (116,
    5887,
    -5800), (8120, -1160, -1015)), 3, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0074 : BasePool := (.leaf ⟨((5887, -116, 5800), (5684,
    -1537,
    -5800), (1160, 8120, -1015)), 1, 4, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0075 : BasePool := (.node gPool6p0_pool0Part0073
    gPool6p0_pool0Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0076 : BasePool := (.node gPool6p0_pool0Part0072
    gPool6p0_pool0Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0077 : BasePool := (.node gPool6p0_pool0Part0069
    gPool6p0_pool0Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0078 : BasePool := (.leaf ⟨((6815, -2320, 4060), (3248,
    7511,
    -1160), (-3364, 2552, 7105)), 2, 4,
    3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0079 : BasePool := (.leaf ⟨((3103, 6496, -4060), (6496,
    -4553,
    -2320), (-4060, -2320, -6815)), 2, 4, 5,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0080 : BasePool := (.node gPool6p0_pool0Part0078
    gPool6p0_pool0Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0081 : BasePool := (.leaf ⟨((-3325, -3610, -6650), (-7334,
    3325, 1862), (1862, 6650, -4541)), 2, 3,
    0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0082 : BasePool := (.leaf ⟨((2717, 6194, 4750), (494, 4883,
    -6650), (-7790, 2470, 1235)), 2, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0083 : BasePool := (.node gPool6p0_pool0Part0081
    gPool6p0_pool0Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0084 : BasePool := (.node gPool6p0_pool0Part0080
    gPool6p0_pool0Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0085 : BasePool := (.leaf ⟨((5985, 5472, -1596), (-4560,
    5985,
    3420), (3420, -1596, 7353)), 0, 6,
    0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0086 : BasePool := (.leaf ⟨((-3325, -7486, -1102), (5890,
    -1805, -5510), (4750, -3002, 6061)), 1, 6, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0087 : BasePool := (.node gPool6p0_pool0Part0085
    gPool6p0_pool0Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0088 : BasePool := (.leaf ⟨((7885, 1330, -2090), (190,
    -7277,
    -3914), (-2470, 3686, -6973)), 1, 6, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0089 : BasePool := (.leaf ⟨((3629, 4978, 5510), (-5890,
    -1805,
    5510), (4522, -6346, 2755)), 3, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0090 : BasePool := (.node gPool6p0_pool0Part0088
    gPool6p0_pool0Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0091 : BasePool := (.node gPool6p0_pool0Part0087
    gPool6p0_pool0Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0092 : BasePool := (.node gPool6p0_pool0Part0084
    gPool6p0_pool0Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0093 : BasePool := (.node gPool6p0_pool0Part0077
    gPool6p0_pool0Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0094 : BasePool := (.leaf ⟨((-7885, 874, 2318), (-2090,
    1805,
    -7790), (-1330, -8018,
    -1501)), 3, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0095 : BasePool := (.leaf ⟨((-8189, 190, 1102), (1102,
    2755,
    7714), (-190, 7790, -2755)),
    1, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0096 : BasePool := (.node gPool6p0_pool0Part0094
    gPool6p0_pool0Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0097 : BasePool := (.leaf ⟨((6973, -2090, -3914), (2470,
    7885,
    190), (3686, -1330, 7277)),
    1, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0098 : BasePool := (.leaf ⟨((1805, 2090, 7790), (-874,
    -7885,
    2318), (8018, -1330, -1501)), 1, 2,
    0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0099 : BasePool := (.node gPool6p0_pool0Part0097
    gPool6p0_pool0Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0100 : BasePool := (.node gPool6p0_pool0Part0096
    gPool6p0_pool0Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0101 : BasePool := (.leaf ⟨((-7885, 2090, -1330), (-874,
    1805,
    8018), (2318, 7790,
    -1501)), 1, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0102 : BasePool := (.leaf ⟨((-5491, -5890, 1862), (-5662,
    5795, 1634), (-2470, -190,
    -7885)), 1, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0103 : BasePool := (.node gPool6p0_pool0Part0101
    gPool6p0_pool0Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0104 : BasePool := (.leaf ⟨((-4883, 2470, -6194), (-6650,
    -1235, 4750), (494,
    7790, 2717)), 1, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0105 : BasePool := (.leaf ⟨((-6973, -2470, 3686), (-2090,
    7885, 1330), (-3914, 190,
    -7277)), 1, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0106 : BasePool := (.node gPool6p0_pool0Part0104
    gPool6p0_pool0Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0107 : BasePool := (.node gPool6p0_pool0Part0103
    gPool6p0_pool0Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0108 : BasePool := (.node gPool6p0_pool0Part0100
    gPool6p0_pool0Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0109 : BasePool := (.leaf ⟨((1235, 7790, -2470), (-5054,
    -1235,
    -6422), (-6422, 2470, 4579)), 1, 2, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0110 : BasePool := (.leaf ⟨((7277, -1330, 3686), (-190,
    -7885,
    -2470), (3914, 2090, -6973)), 1, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0111 : BasePool := (.node gPool6p0_pool0Part0109
    gPool6p0_pool0Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0112 : BasePool := (.leaf ⟨((1805, 5890, 5510), (-7486,
    3325,
    -1102), (-3002, -4750, 6061)), 3, 3, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0113 : BasePool := (.leaf ⟨((7277, 190, 3914), (1330,
    -7885,
    -2090),
    (3686, 2470, -6973)), 3, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0114 : BasePool := (.node gPool6p0_pool0Part0112
    gPool6p0_pool0Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0115 : BasePool := (.node gPool6p0_pool0Part0111
    gPool6p0_pool0Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0116 : BasePool := (.leaf ⟨((2717, 4750, 6194), (-7790,
    1235,
    2470), (494, -6650, 4883)), 3, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0117 : BasePool := (.leaf ⟨((3059, 1330, 7562), (3838,
    -7315,
    -266),
    (6650, 3610, -3325)), 3, 2, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0118 : BasePool := (.node gPool6p0_pool0Part0116
    gPool6p0_pool0Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0119 : BasePool := (.leaf ⟨((-7965, -270, 2190), (-1530,
    -5235,
    -6210), (1590, -6390, 4995)), 0, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0120 : BasePool := (.leaf ⟨((-6525, -1110, 4950), (-4350,
    -2925,
    -6390), (2610, -7650, 1725)), 0, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0121 : BasePool := (.node gPool6p0_pool0Part0119
    gPool6p0_pool0Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0122 : BasePool := (.node gPool6p0_pool0Part0118
    gPool6p0_pool0Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0123 : BasePool := (.node gPool6p0_pool0Part0115
    gPool6p0_pool0Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0124 : BasePool := (.node gPool6p0_pool0Part0108
    gPool6p0_pool0Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0125 : BasePool := (.node gPool6p0_pool0Part0093
    gPool6p0_pool0Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0126 : BasePool := (.node gPool6p0_pool0Part0062
    gPool6p0_pool0Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0127 : BasePool := (.leaf ⟨((435, 7830, 2610), (-7470,
    1485,
    -3210), (-3510, -2190, 7155)), 0, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0128 : BasePool := (.leaf ⟨((7875, 1110, -2250), (-1650,
    7875,
    -1890), (1890, 2250, 7725)), 0, 0, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0129 : BasePool := (.node gPool6p0_pool0Part0127
    gPool6p0_pool0Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0130 : BasePool := (.leaf ⟨((-7965, 1530, -1590), (270,
    -5235,
    -6390), (-2190, -6210, 4995)), 0, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0131 : BasePool := (.leaf ⟨((-5085, -5670, 3210), (270,
    3885,
    7290), (-6510, 4590, -2205)), 0, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0132 : BasePool := (.node gPool6p0_pool0Part0130
    gPool6p0_pool0Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0133 : BasePool := (.node gPool6p0_pool0Part0129
    gPool6p0_pool0Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0134 : BasePool := (.leaf ⟨((2925, 1110, 7650), (4350,
    6525,
    -2610), (-6390, 4950, 1725)), 0, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0135 : BasePool := (.leaf ⟨((-2925, -4350, -6390), (-1110,
    -6525, 4950), (-7650, 2610, 1725)), 0, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0136 : BasePool := (.node gPool6p0_pool0Part0134
    gPool6p0_pool0Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0137 : BasePool := (.leaf ⟨((-5715, -90, -5970), (2610,
    7395,
    -2610), (5370, -3690, -5085)), 0, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0138 : BasePool := (.leaf ⟨((-7395, 90, 3690), (-2610,
    5715,
    -5370), (-2610, -5970, -5085)), 0, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0139 : BasePool := (.node gPool6p0_pool0Part0137
    gPool6p0_pool0Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0140 : BasePool := (.node gPool6p0_pool0Part0136
    gPool6p0_pool0Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0141 : BasePool := (.node gPool6p0_pool0Part0133
    gPool6p0_pool0Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0142 : BasePool := (.leaf ⟨((-3555, -1590, -7290), (6990,
    2115, -3870), (2610, -7830, 435)),
    0, 0, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0143 : BasePool := (.leaf ⟨((2925, 7650, -1110), (-6390,
    1725,
    -4950), (-4350, 2610, 6525)), 0, 0,
    13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0144 : BasePool := (.node gPool6p0_pool0Part0142
    gPool6p0_pool0Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0145 : BasePool := (.leaf ⟨((6525, -2610, -4350), (-1350,
    -7725, 2610), (-4890, -1350, -6525)),
    0, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0146 : BasePool := (.leaf ⟨((4995, 1590, 6390), (2190,
    -7965,
    270), (6210, 1530, -5235)), 0, 0, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0147 : BasePool := (.node gPool6p0_pool0Part0145
    gPool6p0_pool0Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0148 : BasePool := (.node gPool6p0_pool0Part0144
    gPool6p0_pool0Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0149 : BasePool := (.leaf ⟨((1725, 7650, -2610), (6390,
    -2925,
    -4350), (-4950, -1110,
    -6525)), 0, 0, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0150 : BasePool := (.leaf ⟨((-1485, -7830, -2190), (7470,
    -435, -3510), (3210, -2610,
    7155)), 0, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0151 : BasePool := (.node gPool6p0_pool0Part0149
    gPool6p0_pool0Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0152 : BasePool := (.leaf ⟨((-6525, 2610, -4350), (-1350,
    -7725, -2610), (-4890,
    -1350, 6525)), 0, 0, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0153 : BasePool := (.leaf ⟨((-8205, 90, 990), (990, 1485,
    8070), (-90, 8130,
    -1485)), 0, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0154 : BasePool := (.node gPool6p0_pool0Part0152
    gPool6p0_pool0Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0155 : BasePool := (.node gPool6p0_pool0Part0151
    gPool6p0_pool0Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0156 : BasePool := (.node gPool6p0_pool0Part0148
    gPool6p0_pool0Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0157 : BasePool := (.node gPool6p0_pool0Part0141
    gPool6p0_pool0Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0158 : BasePool := (.leaf ⟨((3885, 270, 7290), (5670,
    5085, -3210), (-4590, 6510, 2205)), 0, 0, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0159 : BasePool := (.leaf ⟨((1485, 7830, -2190), (-7470,
    435,
    -3510), (-3210, 2610, 7155)), 0, 0, 20, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0160 : BasePool := (.node gPool6p0_pool0Part0158
    gPool6p0_pool0Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0161 : BasePool := (.leaf ⟨((-2835, -1890, -7530), (7290,
    -3405, -1890), (-2670, -7290, 2835)), 0, 0, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0162 : BasePool := (.leaf ⟨((5565, -990, 6030), (-4410,
    4995, 4890), (-4230, -6510, 2835)), 0, 0, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0163 : BasePool := (.node gPool6p0_pool0Part0161
    gPool6p0_pool0Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0164 : BasePool := (.node gPool6p0_pool0Part0160
    gPool6p0_pool0Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0165 : BasePool := (.leaf ⟨((-5235, -4950,
    -4050), (-4050, -1485, 7050), (-4950, 6450, -1485)), 0, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0166 : BasePool := (.leaf ⟨((-2925, -6390,
    -4350), (-7650, 1725, 2610), (-1110, 4950, -6525)), 0, 0, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0167 : BasePool := (.node gPool6p0_pool0Part0165
    gPool6p0_pool0Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0168 : BasePool := (.leaf ⟨((-1485,
    -7050, -4050), (-6450, -1485, 4950), (-4950, 4050, -5235)), 0, 0, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0169 : BasePool := (.leaf ⟨((7725,
    -1890, -2250), (2250, 7875, 1110), (1890, -1650, 7875)), 0, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0170 : BasePool := (.node gPool6p0_pool0Part0168
    gPool6p0_pool0Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0171 : BasePool := (.node gPool6p0_pool0Part0167
    gPool6p0_pool0Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0172 : BasePool := (.node gPool6p0_pool0Part0164
    gPool6p0_pool0Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0173 : BasePool := (.leaf ⟨((-7155, -3510, 2190), (-2610,
    435,
    -7830), (3210, -7470, -1485)), 0, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0174 : BasePool := (.leaf ⟨((6045, -1890, 5310), (4410,
    6435,
    -2730), (-3510, 4830, 5715)), 0, 0, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0175 : BasePool := (.node gPool6p0_pool0Part0173
    gPool6p0_pool0Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0176 : BasePool := (.leaf ⟨((-1245, -7290, -3690), (5310,
    2115, -5970), (6210, -3270, 4365)), 0, 0, 13,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0177 : BasePool := (.leaf ⟨((-3405, -1890, -7290), (-7290,
    2835, 2670), (1890, 7530, -2835)), 0, 0, 13,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0178 : BasePool := (.node gPool6p0_pool0Part0176
    gPool6p0_pool0Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0179 : BasePool := (.node gPool6p0_pool0Part0175
    gPool6p0_pool0Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0180 : BasePool := (.leaf ⟨((-6525, 2610, -4350), (-4950,
    -1725, 6390), (1110, 7650, 2925)),
    0, 0, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0181 : BasePool := (.leaf ⟨((-7725, 1350, 2610), (-2610,
    -6525, -4350), (1350, -4890, 6525)), 0,
    0, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0182 : BasePool := (.node gPool6p0_pool0Part0180
    gPool6p0_pool0Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0183 : BasePool := (.leaf ⟨((6435, 4830, 1890), (-2730,
    5715,
    -5310), (-4410, 3510, 6045)), 0,
    0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0184 : BasePool := (.leaf ⟨((4995, 2190, 6210), (1590,
    -7965,
    1530), (6390, 270, -5235)), 0, 0, 20,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0185 : BasePool := (.node gPool6p0_pool0Part0183
    gPool6p0_pool0Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0186 : BasePool := (.node gPool6p0_pool0Part0182
    gPool6p0_pool0Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0187 : BasePool := (.node gPool6p0_pool0Part0179
    gPool6p0_pool0Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0188 : BasePool := (.node gPool6p0_pool0Part0172
    gPool6p0_pool0Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0189 : BasePool := (.node gPool6p0_pool0Part0157
    gPool6p0_pool0Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0190 : BasePool := (.leaf ⟨((-5235, 4050, -4950), (4950,
    -1485,
    -6450), (-4050, -7050, -1485)), 0, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0191 : BasePool := (.leaf ⟨((5085, -3690, 5370), (2610,
    7395,
    2610), (-5970, 90, 5715)), 0, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0192 : BasePool := (.node gPool6p0_pool0Part0190
    gPool6p0_pool0Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0193 : BasePool := (.leaf ⟨((4995, 4890, -4410), (-6510,
    2835,
    -4230), (-990, 6030, 5565)), 0, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0194 : BasePool := (.leaf ⟨((-6525, -4950, -1110), (-2610,
    1725, 7650),
    (-4350, 6390, -2925)), 0, 0, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0195 : BasePool := (.node gPool6p0_pool0Part0193
    gPool6p0_pool0Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0196 : BasePool := (.node gPool6p0_pool0Part0192
    gPool6p0_pool0Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0197 : BasePool := (.leaf ⟨((-1485, -8070, -990), (8130,
    -1485, -90), (-90, -990, 8205)), 0, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0198 : BasePool := (.leaf ⟨((8205, 990, 90), (-90, 1485,
    -8130),
    (-990, 8070, 1485)), 0, 0, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0199 : BasePool := (.node gPool6p0_pool0Part0197
    gPool6p0_pool0Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0200 : BasePool := (.leaf ⟨((-5085, -5970, 2610), (-5370,
    5715,
    2610), (-3690, -90, -7395)), 0, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0201 : BasePool := (.leaf ⟨((-4365, 1110, -6930), (6990,
    -45,
    -4410),
    (-630, -8190, -915)), 0, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0202 : BasePool := (.node gPool6p0_pool0Part0200
    gPool6p0_pool0Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0203 : BasePool := (.node gPool6p0_pool0Part0199
    gPool6p0_pool0Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0204 : BasePool := (.node gPool6p0_pool0Part0196
    gPool6p0_pool0Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0205 : BasePool := (.leaf ⟨((1485, 3210, 7470),
    (2190, 7155, -3510), (-7830, 2610, 435)), 0, 0, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0206 : BasePool := (.leaf ⟨((5345, 5060, -3760), (-1340,
    -3905, -7160), (-6160, 5240, -1705)), 1, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0207 : BasePool := (.node gPool6p0_pool0Part0205
    gPool6p0_pool0Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0208 : BasePool := (.leaf ⟨((1015, -4760, -6680),
    (8120, 1535, 140), (1160, -6580, 4865)), 1, 0, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0209 : BasePool := (.leaf ⟨((4225, -2360, 6700), (-3640,
    5975, 4400), (-6100, -5200, 2015)), 1, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0210 : BasePool := (.node gPool6p0_pool0Part0208
    gPool6p0_pool0Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0211 : BasePool := (.node gPool6p0_pool0Part0207
    gPool6p0_pool0Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0212 : BasePool := (.leaf ⟨((-4225, -6700,
    2360), (6100, -2015, 5200), (-3640, 4400, 5975)), 1, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0213 : BasePool := (.leaf ⟨((-7225, 3140, -2500),
    (-3860, -4025, 6100), (1100, 6500, 4985)), 1, 0, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0214 : BasePool := (.node gPool6p0_pool0Part0212
    gPool6p0_pool0Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0215 : BasePool := (.leaf ⟨((-2465, -4640,
    -6380), (3520, 5335, -5240), (7060, -4280, 385)), 1, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0216 : BasePool := (.leaf ⟨((5335, 2080, -5960),
    (-640, -7585, -3220), (-6280, 2540, -4735)), 1, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0217 : BasePool := (.node gPool6p0_pool0Part0215
    gPool6p0_pool0Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0218 : BasePool := (.node gPool6p0_pool0Part0214
    gPool6p0_pool0Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0219 : BasePool := (.node gPool6p0_pool0Part0211
    gPool6p0_pool0Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0220 : BasePool := (.node gPool6p0_pool0Part0204
    gPool6p0_pool0Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0221 : BasePool := (.leaf ⟨((3335, 1820, 7340), (7540,
    -185,
    -3380), (-580, 8060, -1735)), 1, 0, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0222 : BasePool := (.leaf ⟨((6815, 1340, -4480), (580,
    7615,
    3160), (4640, -2920, 6185)), 1, 0, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0223 : BasePool := (.node gPool6p0_pool0Part0221
    gPool6p0_pool0Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0224 : BasePool := (.leaf ⟨((-6185, -4760, 2720), (-680,
    4735,
    6740), (-5440, 4820, -3935)), 2, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0225 : BasePool := (.leaf ⟨((5825, 200, 5860), (5800, 1015,
    -5800), (-860, 8200, 575)), 2, 0, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0226 : BasePool := (.node gPool6p0_pool0Part0224
    gPool6p0_pool0Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0227 : BasePool := (.node gPool6p0_pool0Part0223
    gPool6p0_pool0Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0228 : BasePool := (.leaf ⟨((7895, -640, -2360), (160,
    8095,
    -1660), (2440, 1540, 7745)), 2, 0, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0229 : BasePool := (.leaf ⟨((-6535, -1660, 4780), (-3020,
    -4985, -5860), (4060, -6380, 3335)), 2, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0230 : BasePool := (.node gPool6p0_pool0Part0228
    gPool6p0_pool0Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0231 : BasePool := (.leaf ⟨((4535, 5120, -4640), (-640,
    -5215,
    -6380), (-6880, 3860, -2465)), 2, 0, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0232 : BasePool := (.leaf ⟨((6905, 140, 4540), (-3940,
    4295,
    5860), (-2260, -7060, 3655)), 2, 0, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0233 : BasePool := (.node gPool6p0_pool0Part0231
    gPool6p0_pool0Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0234 : BasePool := (.node gPool6p0_pool0Part0230
    gPool6p0_pool0Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0235 : BasePool := (.node gPool6p0_pool0Part0227
    gPool6p0_pool0Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0236 : BasePool := (.leaf ⟨((-5345, -1340, -6160), (5060,
    3905, -5240), (3760, -7160,
    -1705)), 2, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0237 : BasePool := (.leaf ⟨((-6625, 1700, -4640), (4900,
    3265,
    -5800), (640, -7400,
    -3625)), 2, 0, 19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0238 : BasePool := (.node gPool6p0_pool0Part0236
    gPool6p0_pool0Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0239 : BasePool := (.leaf ⟨((-7585, 2540, 2080), (-3220,
    -4735, -5960), (-640,
    -6280, 5335)), 2, 0, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0240 : BasePool := (.leaf ⟨((6265, 5380, -340), (-5260,
    6215,
    1420), (1180, -860,
    8135)), 2, 0, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0241 : BasePool := (.node gPool6p0_pool0Part0239
    gPool6p0_pool0Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0242 : BasePool := (.node gPool6p0_pool0Part0238
    gPool6p0_pool0Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0243 : BasePool := (.leaf ⟨((-7225, 3860, -1100), (-3140,
    -4025, 6500),
    (2500, 6100, 4985)), 2, 0, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0244 : BasePool := (.leaf ⟨((-6815, -4060, 2320), (-3620,
    1985, -7160),
    (2960, -6920, -3415)), 3, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0245 : BasePool := (.node gPool6p0_pool0Part0243
    gPool6p0_pool0Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0246 : BasePool := (.leaf ⟨((-2335, 1180, -7840), (3940,
    7265,
    -80),
    (6880, -3760, -2615)), 3, 0, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0247 : BasePool := (.leaf ⟨((-545, 7340, 3760), (-340,
    3745,
    -7360), (-8240,
    -640, 55)), 3, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0248 : BasePool := (.node gPool6p0_pool0Part0246
    gPool6p0_pool0Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0249 : BasePool := (.node gPool6p0_pool0Part0245
    gPool6p0_pool0Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0250 : BasePool := (.node gPool6p0_pool0Part0242
    gPool6p0_pool0Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0251 : BasePool := (.node gPool6p0_pool0Part0235
    gPool6p0_pool0Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0252 : BasePool := (.node gPool6p0_pool0Part0220
    gPool6p0_pool0Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0253 : BasePool := (.node gPool6p0_pool0Part0189
    gPool6p0_pool0Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0254 : BasePool := (.node gPool6p0_pool0Part0126
    gPool6p0_pool0Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0255 : BasePool := (.leaf ⟨((2345, 3640, 7040), (-1160,
    -7105,
    4060), (7840, -2140, -1505)), 3, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0256 : BasePool := (.leaf ⟨((-3385, -6020, -4540), (-6740,
    185, 4780), (-3380, 5660, -4985)), 3, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0257 : BasePool := (.node gPool6p0_pool0Part0255
    gPool6p0_pool0Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0258 : BasePool := (.leaf ⟨((-1705, -5240, -6160), (7160,
    -3905, 1340), (-3760, -5060, 5345)), 3, 0, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0259 : BasePool := (.leaf ⟨((7895, 160, -2440), (640,
    -8095,
    1540), (-2360, -1660, -7745)), 3, 0, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0260 : BasePool := (.node gPool6p0_pool0Part0258
    gPool6p0_pool0Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0261 : BasePool := (.node gPool6p0_pool0Part0257
    gPool6p0_pool0Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0262 : BasePool := (.leaf ⟨((-6265, 5260, -1180), (5380,
    6215,
    -860), (340, -1420, -8135)), 3, 0,
    20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0263 : BasePool := (.leaf ⟨((6435, -4410, 2730), (1890,
    6045,
    5310), (-4830, -3510, 5715)), 0, 0, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0264 : BasePool := (.node gPool6p0_pool0Part0262
    gPool6p0_pool0Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0265 : BasePool := (.leaf ⟨((-4365, -3270, 6210), (5970,
    2115,
    5310), (-3690, 7290, 1245)), 0, 0,
    15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0266 : BasePool := (.leaf ⟨((-7865, 1540, 2020), (20,
    -6535,
    5060), (2540, 4820, 6215)), 1, 0, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0267 : BasePool := (.node gPool6p0_pool0Part0265
    gPool6p0_pool0Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0268 : BasePool := (.node gPool6p0_pool0Part0264
    gPool6p0_pool0Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0269 : BasePool := (.node gPool6p0_pool0Part0261
    gPool6p0_pool0Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0270 : BasePool := (.leaf ⟨((-185, 8140, 1420), (220,
    -1415,
    8140), (8260, 220, -185)), 1,
    0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0271 : BasePool := (.leaf ⟨((2785, 7780, 160), (5860,
    -1985,
    -5480), (-5120, 1960, -6185)), 1, 0, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0272 : BasePool := (.node gPool6p0_pool0Part0270
    gPool6p0_pool0Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0273 : BasePool := (.leaf ⟨((6815, -3760, 2780), (-2320,
    -6985, -3760), (4060, 2320, -6815)), 1, 0,
    6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0274 : BasePool := (.leaf ⟨((4025, 3860, -6100), (-3140,
    7225,
    2500), (6500, 1100, 4985)), 1, 0, 7,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0275 : BasePool := (.node gPool6p0_pool0Part0273
    gPool6p0_pool0Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0276 : BasePool := (.node gPool6p0_pool0Part0272
    gPool6p0_pool0Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0277 : BasePool := (.leaf ⟨((-6815, 1120, 4540), (4640,
    2615,
    6320), (-580, 7760, -2785)),
    1, 0, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0278 : BasePool := (.leaf ⟨((-8225, -500, 640), (500, 2015,
    8000), (-640, 8000, -1975)), 1, 0, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0279 : BasePool := (.node gPool6p0_pool0Part0277
    gPool6p0_pool0Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0280 : BasePool := (.leaf ⟨((7105, 1960, -3740), (1160,
    -7945,
    -1960), (-4060, 1160, -7105)), 1, 0,
    12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0281 : BasePool := (.leaf ⟨((-385, -1960, -8020), (-3080,
    -7415, 1960), (-7660, 3080, -385)), 1, 0, 17,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0282 : BasePool := (.node gPool6p0_pool0Part0280
    gPool6p0_pool0Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0283 : BasePool := (.node gPool6p0_pool0Part0279
    gPool6p0_pool0Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0284 : BasePool := (.node gPool6p0_pool0Part0276
    gPool6p0_pool0Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0285 : BasePool := (.node gPool6p0_pool0Part0269
    gPool6p0_pool0Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0286 : BasePool := (.leaf ⟨((3415, 3760, 6520), (-7120,
    3935,
    1460), (-2440,
    -6220, 4865)), 1, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0287 : BasePool := (.leaf ⟨((-7465, 3080, -1760), (440,
    -3265,
    -7580), (-3520,
    -6940, 2785)), 2, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0288 : BasePool := (.node gPool6p0_pool0Part0286
    gPool6p0_pool0Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0289 : BasePool := (.leaf ⟨((-4255, -5440, 4540), (4960,
    1495,
    6440),
    (-5060, 6040, 2495)), 2, 0, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0290 : BasePool := (.leaf ⟨((7295, -3160, 2260), (440,
    -4105,
    -7160), (3860,
    6440, -3455)), 2, 0, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0291 : BasePool := (.node gPool6p0_pool0Part0289
    gPool6p0_pool0Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0292 : BasePool := (.node gPool6p0_pool0Part0288
    gPool6p0_pool0Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0293 : BasePool := (.leaf ⟨((-7295, 2260, -3160), (-3860,
    -3455,
    6440), (440, 7160, 4105)), 2, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0294 : BasePool := (.leaf ⟨((-2815, -7540, -1880), (1420,
    -2465, 7760),
    (-7640, 2320, 2135)), 2, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0295 : BasePool := (.node gPool6p0_pool0Part0293
    gPool6p0_pool0Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0296 : BasePool := (.leaf ⟨((-6815, 4060, -2320), (3620,
    1985,
    -7160),
    (-2960, -6920, -3415)), 2, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0297 : BasePool := (.leaf ⟨((3625, 7360, -1000), (-4640,
    1375,
    -6700),
    (-5800, 3500, 4735)), 2, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0298 : BasePool := (.node gPool6p0_pool0Part0296
    gPool6p0_pool0Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0299 : BasePool := (.node gPool6p0_pool0Part0295
    gPool6p0_pool0Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0300 : BasePool := (.node gPool6p0_pool0Part0292
    gPool6p0_pool0Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0301 : BasePool := (.leaf ⟨((-7735, 1040, -2720),
    (2320, -2465, -7540), (-1760, -7820, 2015)), 2, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0302 : BasePool := (.leaf ⟨((6905, -4540, -140),
    (2260, 3655, -7060), (3940, 5860, 4295)), 2, 0, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0303 : BasePool := (.node gPool6p0_pool0Part0301
    gPool6p0_pool0Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0304 : BasePool := (.leaf ⟨((-1375, -8140, 400),
    (-6860, 1375, 4400), (-4400, 400, -6985)), 2, 0, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0305 : BasePool := (.leaf ⟨((7265, 3200, -2300),
    (-3200, 1975, -7360), (-2300, 7360, 2975)), 2, 0, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0306 : BasePool := (.node gPool6p0_pool0Part0304
    gPool6p0_pool0Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0307 : BasePool := (.node gPool6p0_pool0Part0303
    gPool6p0_pool0Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0308 : BasePool := (.leaf ⟨((7745,
    -2440, 1540), (2360, 7895, 640), (-1660, -160, 8095)), 2, 0, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0309 : BasePool := (.leaf ⟨((4985, -6100,
    2500), (-6500, -4025, 3140), (-1100, -3860, -7225)), 2, 0, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0310 : BasePool := (.node gPool6p0_pool0Part0308
    gPool6p0_pool0Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0311 : BasePool := (.leaf ⟨((6185,
    680, 5440), (4760, -4735, -4820), (2720, 6740, -3935)), 2, 0, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0312 : BasePool := (.leaf ⟨((6185, -3160,
    4480), (2920, 7615, 1340), (-4640, 580, 6815)), 2, 0, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0313 : BasePool := (.node gPool6p0_pool0Part0311
    gPool6p0_pool0Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0314 : BasePool := (.node gPool6p0_pool0Part0310
    gPool6p0_pool0Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0315 : BasePool := (.node gPool6p0_pool0Part0307
    gPool6p0_pool0Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0316 : BasePool := (.node gPool6p0_pool0Part0300
    gPool6p0_pool0Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0317 : BasePool := (.node gPool6p0_pool0Part0285
    gPool6p0_pool0Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0318 : BasePool := (.leaf ⟨((2425, 5860, 5300), (-140,
    5575,
    -6100), (-7900, 1700, 1735)), 2, 0,
    20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0319 : BasePool := (.leaf ⟨((-2785, -5120, -5860), (160,
    6185,
    -5480), (7780, -1960, -1985)), 3, 0, 6,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0320 : BasePool := (.node gPool6p0_pool0Part0318
    gPool6p0_pool0Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0321 : BasePool := (.leaf ⟨((-2785, -7760, -580), (-6320,
    2615, -4640), (4540, -1120, -6815)), 3, 0,
    7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0322 : BasePool := (.leaf ⟨((-6665, 680, 4840), (-2360,
    -7615,
    -2180), (4280, -3140, 6335)), 3, 0, 7,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0323 : BasePool := (.node gPool6p0_pool0Part0321
    gPool6p0_pool0Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0324 : BasePool := (.node gPool6p0_pool0Part0320
    gPool6p0_pool0Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0325 : BasePool := (.leaf ⟨((4345, -4060, 5740), (-5740,
    -5945, 140), (4060, -4060, -5945)),
    3, 0, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0326 : BasePool := (.leaf ⟨((-5945, -4060, 4060), (-140,
    5945,
    5740), (-5740, 4060, -4345)), 3, 0,
    10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0327 : BasePool := (.node gPool6p0_pool0Part0325
    gPool6p0_pool0Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0328 : BasePool := (.leaf ⟨((1535, -140, 8120), (6580,
    4865,
    -1160), (-4760, 6680, 1015)), 3, 0,
    11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0329 : BasePool := (.leaf ⟨((-2015, -7540, -2720), (7820,
    -2465, 1040), (-1760, -2320, 7735)), 3, 0, 11,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0330 : BasePool := (.node gPool6p0_pool0Part0328
    gPool6p0_pool0Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0331 : BasePool := (.node gPool6p0_pool0Part0327
    gPool6p0_pool0Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0332 : BasePool := (.node gPool6p0_pool0Part0324
    gPool6p0_pool0Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0333 : BasePool := (.leaf ⟨((7585, -3280, -140), (-2960,
    -6985, 3280), (-1420, -2960,
    -7585)), 3, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0334 : BasePool := (.leaf ⟨((-7105, 2140, -3640), (-4060,
    -1505, 7040), (1160, 7840,
    2345)), 3, 0, 17, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0335 : BasePool := (.node gPool6p0_pool0Part0333
    gPool6p0_pool0Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0336 : BasePool := (.leaf ⟨((6815, 580, 4640), (-4540,
    2785,
    6320), (-1120, -7760,
    2615)), 3, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0337 : BasePool := (.leaf ⟨((6003, 4350, 3654), (1854,
    -6525,
    4722), (5370, -2610,
    -5715)), 0, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0338 : BasePool := (.node gPool6p0_pool0Part0336
    gPool6p0_pool0Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0339 : BasePool := (.node gPool6p0_pool0Part0335
    gPool6p0_pool0Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0340 : BasePool := (.leaf ⟨((5565, 990, -6030), (738,
    -8205,
    -666), (-6066,
    -90, -5613)), 0, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0341 : BasePool := (.leaf ⟨((-5571, 5970, -1278), (-3870,
    -2115, 6990), (4722, 5310,
    4221)), 0, 2, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0342 : BasePool := (.node gPool6p0_pool0Part0340
    gPool6p0_pool0Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0343 : BasePool := (.leaf ⟨((4749, 6210, 2682), (-4050,
    5235,
    -4950), (-5418, 1530,
    6051)), 0, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0344 : BasePool := (.leaf ⟨((-7587, 3210, -666), (234,
    2205,
    7962), (3270, 7290, -2115)),
    0, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0345 : BasePool := (.node gPool6p0_pool0Part0343
    gPool6p0_pool0Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0346 : BasePool := (.node gPool6p0_pool0Part0342
    gPool6p0_pool0Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0347 : BasePool := (.node gPool6p0_pool0Part0339
    gPool6p0_pool0Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0348 : BasePool := (.node gPool6p0_pool0Part0332
    gPool6p0_pool0Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0349 : BasePool := (.leaf ⟨((2541, 7830, 738), (-3510, 435,
    7470),
    (7038, -2610, 3459)), 0, 2, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0350 : BasePool := (.leaf ⟨((4131, -6030, 3858), (2670,
    -2835,
    -7290), (6642,
    4890, 531)), 0, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0351 : BasePool := (.node gPool6p0_pool0Part0349
    gPool6p0_pool0Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0352 : BasePool := (.leaf ⟨((-7101, -4050, -1218), (-2190,
    1485, 7830),
    (-3618, 7050, -2349)), 0, 2, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0353 : BasePool := (.leaf ⟨((-4995, 4410, -4890), (5802,
    45,
    -5886), (-3114,
    -6990, -3123)), 0, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0354 : BasePool := (.node gPool6p0_pool0Part0352
    gPool6p0_pool0Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0355 : BasePool := (.node gPool6p0_pool0Part0351
    gPool6p0_pool0Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0356 : BasePool := (.leaf ⟨((6237, -3510, 4134), (-4134,
    -7155,
    162), (3510, -2190, -7155)), 0, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0357 : BasePool := (.leaf ⟨((-3555, -6990, -2610), (-4878,
    4365,
    -5046), (5646, -630, -6003)), 0, 3, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0358 : BasePool := (.node gPool6p0_pool0Part0356
    gPool6p0_pool0Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0359 : BasePool := (.leaf ⟨((-3459, 2610, -7038), (7470,
    435,
    -3510), (-738, -7830, -2541)), 0, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0360 : BasePool := (.leaf ⟨((2349, 7050, 3618), (-7830,
    1485,
    2190),
    (1218, -4050, 7101)), 0, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0361 : BasePool := (.node gPool6p0_pool0Part0359
    gPool6p0_pool0Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0362 : BasePool := (.node gPool6p0_pool0Part0358
    gPool6p0_pool0Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0363 : BasePool := (.node gPool6p0_pool0Part0355
    gPool6p0_pool0Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0364 : BasePool := (.leaf ⟨((3501, 6990, 2682),
    (-6210, 4365, -3270), (-4182, -630, 7101)), 0, 3, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0365 : BasePool := (.leaf ⟨((-1827, -7830, -1914),
    (-1914, -1485, 7902), (-7830, 2190, -1485)), 0, 3, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0366 : BasePool := (.node gPool6p0_pool0Part0364
    gPool6p0_pool0Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0367 : BasePool := (.leaf ⟨((-435, 7830,
    2610), (8154, 3, 1350), (1278, 2646, -7725)), 0, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0368 : BasePool := (.leaf ⟨((-4365, -6930, 1110),
    (-5214, 4077, 4950), (-4698, 1914, -6525)), 0, 4, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0369 : BasePool := (.node gPool6p0_pool0Part0367
    gPool6p0_pool0Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0370 : BasePool := (.node gPool6p0_pool0Part0366
    gPool6p0_pool0Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0371 : BasePool := (.leaf ⟨((-4995,
    -6390, 1590), (-1974, 3357, 7290), (-6282, 4026, -3555)), 0, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0372 : BasePool := (.leaf ⟨((6003, 5646,
    630), (-2610, 3555, -6990), (-5046, 4878, 4365)), 0, 4, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0373 : BasePool := (.node gPool6p0_pool0Part0371
    gPool6p0_pool0Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0374 : BasePool := (.leaf ⟨((6525,
    -1350, 4890), (-5046, -2547, 6030), (522, -7746, -2835)), 0, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0375 : BasePool := (.leaf ⟨((-915,
    -6930, -4410), (-6174, 3507, -4230), (5418, 2826, -5565)), 0, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0376 : BasePool := (.node gPool6p0_pool0Part0374
    gPool6p0_pool0Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0377 : BasePool := (.node gPool6p0_pool0Part0373
    gPool6p0_pool0Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0378 : BasePool := (.node gPool6p0_pool0Part0370
    gPool6p0_pool0Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0379 : BasePool := (.node gPool6p0_pool0Part0363
    gPool6p0_pool0Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0380 : BasePool := (.node gPool6p0_pool0Part0348
    gPool6p0_pool0Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0381 : BasePool := (.node gPool6p0_pool0Part0317
    gPool6p0_pool0Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0382 : BasePool := (.leaf ⟨((6525, 1350, 4890), (-1914,
    -6723,
    4410), (4698, -4614,
    -4995)), 0, 4, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0383 : BasePool := (.leaf ⟨((-4995, -3114, 5802), (-4890,
    -3123, -5886), (4410, -6990,
    45)), 0, 6, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0384 : BasePool := (.node gPool6p0_pool0Part0382
    gPool6p0_pool0Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0385 : BasePool := (.leaf ⟨((-1725, -2142, -7794), (2610,
    7395, -2610), (7650, -3006,
    -867)), 0, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0386 : BasePool := (.leaf ⟨((6525, 5046, 522), (4950,
    -6147,
    -2454), (-1110, 2250, -7875)),
    0, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0387 : BasePool := (.node gPool6p0_pool0Part0385
    gPool6p0_pool0Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0388 : BasePool := (.node gPool6p0_pool0Part0384
    gPool6p0_pool0Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0389 : BasePool := (.leaf ⟨((-2835, -4230, -6510), (7530,
    189,
    -3402), (1890,
    -7098, 3789)), 0, 6, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0390 : BasePool := (.leaf ⟨((-8205, -846, -522), (-990,
    7347,
    3654), (90, 3690,
    -7395)), 0, 6, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0391 : BasePool := (.node gPool6p0_pool0Part0389
    gPool6p0_pool0Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0392 : BasePool := (.leaf ⟨((6525, 4014, -3102), (-4350,
    1827,
    -6786), (-2610,
    6990, 3555)), 0, 6, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0393 : BasePool := (.leaf ⟨((-3885, -7290, 270), (7290,
    -3891,
    -162), (270, 162,
    8259)), 0, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0394 : BasePool := (.node gPool6p0_pool0Part0392
    gPool6p0_pool0Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0395 : BasePool := (.node gPool6p0_pool0Part0391
    gPool6p0_pool0Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0396 : BasePool := (.node gPool6p0_pool0Part0388
    gPool6p0_pool0Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0397 : BasePool := (.leaf ⟨((3555, 4878, 5646), (-6990,
    4365,
    630), (-2610, -5046, 6003)), 0, 6, 20, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0398 : BasePool := (.leaf ⟨((5715, 3510, -4830), (-5310,
    6045,
    -1890),
    (2730, 4410, 6435)), 0, 0, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0399 : BasePool := (.node gPool6p0_pool0Part0397
    gPool6p0_pool0Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0400 : BasePool := (.leaf ⟨((-7105, 1160, -4060), (1960,
    7945,
    -1160),
    (3740, -1960, -7105)), 1, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0401 : BasePool := (.leaf ⟨((4735, 5800, -3500), (-1000,
    -3625, -7360),
    (-6700, 4640, -1375)), 1, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0402 : BasePool := (.node gPool6p0_pool0Part0400
    gPool6p0_pool0Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0403 : BasePool := (.node gPool6p0_pool0Part0399
    gPool6p0_pool0Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0404 : BasePool := (.leaf ⟨((-6535, -4060, 3020), (-4780,
    3335, -5860), (1660, -6380, -4985)), 1, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0405 : BasePool := (.leaf ⟨((6215, -2020, 5060), (2540,
    7865,
    20), (-4820, 1540, 6535)), 1, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0406 : BasePool := (.node gPool6p0_pool0Part0404
    gPool6p0_pool0Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0407 : BasePool := (.leaf ⟨((2825, 2360, 7400), (7640, 575,
    -3100), (-1400, 7900, -1985)), 1, 0, 17, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0408 : BasePool := (.leaf ⟨((5545, 4840, 3760), (-6040,
    3455,
    4460), (1040, -5740, 5855)), 1, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0409 : BasePool := (.node gPool6p0_pool0Part0407
    gPool6p0_pool0Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0410 : BasePool := (.node gPool6p0_pool0Part0406
    gPool6p0_pool0Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0411 : BasePool := (.node gPool6p0_pool0Part0403
    gPool6p0_pool0Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0412 : BasePool := (.node gPool6p0_pool0Part0396
    gPool6p0_pool0Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0413 : BasePool := (.leaf ⟨((5855,
    1040, -5740), (3760, 5545, 4840), (4460, -6040, 3455)), 1, 0, 19, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0414 : BasePool := (.leaf ⟨((6535, -4820,
    -1540), (5060, 6215, 2020), (-20, -2540, 7865)), 2, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0415 : BasePool := (.node gPool6p0_pool0Part0413
    gPool6p0_pool0Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0416 : BasePool := (.leaf ⟨((5975, -3640,
    -4400), (2360, -4225, 6700), (-5200, -6100, -2015)), 2, 0, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0417 : BasePool := (.leaf ⟨((-7775, 2800, 140),
    (2800, 7735, 800), (140, 800, -8225)), 2, 0, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0418 : BasePool := (.node gPool6p0_pool0Part0416
    gPool6p0_pool0Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0419 : BasePool := (.node gPool6p0_pool0Part0415
    gPool6p0_pool0Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0420 : BasePool := (.leaf ⟨((4705, 3760,
    5660), (-3440, 7255, -1960), (-5860, -1240, 5695)), 2, 0, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0421 : BasePool := (.leaf ⟨((-2785, 3440,
    -6980), (7120, -1865, -3760), (-3140, -7280, -2335)), 2, 0, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0422 : BasePool := (.node gPool6p0_pool0Part0420
    gPool6p0_pool0Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0423 : BasePool := (.leaf ⟨((6815,
    2320, -4060), (3760, -6985, 2320), (-2780, -3760, -6815)), 3, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0424 : BasePool := (.leaf ⟨((-2135,
    -2320, -7640), (-7760, 2465, 1420), (1880, 7540, -2815)), 3, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0425 : BasePool := (.node gPool6p0_pool0Part0423
    gPool6p0_pool0Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0426 : BasePool := (.node gPool6p0_pool0Part0422
    gPool6p0_pool0Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0427 : BasePool := (.node gPool6p0_pool0Part0419
    gPool6p0_pool0Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0428 : BasePool := (.leaf ⟨((-8135, 1340, 580), (20, 3385,
    -7540), (-1460, -7420, -3335)), 3, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0429 : BasePool := (.leaf ⟨((55, 8240, 640), (-3760, -545,
    7340), (7360, -340, 3745)), 3, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0430 : BasePool := (.node gPool6p0_pool0Part0428
    gPool6p0_pool0Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0431 : BasePool := (.leaf ⟨((2495, 4540, 6440), (-5060,
    -4255,
    4960), (6040, -5440, 1495)), 3, 0, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0432 : BasePool := (.leaf ⟨((5825, 5800, 860), (-200,
    -1015,
    8200), (5860, -5800, -575)), 3, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0433 : BasePool := (.node gPool6p0_pool0Part0431
    gPool6p0_pool0Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0434 : BasePool := (.node gPool6p0_pool0Part0430
    gPool6p0_pool0Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0435 : BasePool := (.leaf ⟨((6905, -860, 4460), (-4340,
    1145,
    6940), (-1340, -8140, 505)), 3, 0, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0436 : BasePool := (.leaf ⟨((-4705, -3440, -5860), (3760,
    -7255, 1240), (-5660, -1960, 5695)), 3, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0437 : BasePool := (.node gPool6p0_pool0Part0435
    gPool6p0_pool0Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0438 : BasePool := (.leaf ⟨((5545, 1040, 6040), (3760,
    5855,
    -4460), (-4840, 5740, 3455)), 3, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0439 : BasePool := (.leaf ⟨((5613, 2250, 5634), (2934,
    -7725,
    162), (5310, 1890, -6045)), 0, 2, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0440 : BasePool := (.node gPool6p0_pool0Part0438
    gPool6p0_pool0Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0441 : BasePool := (.node gPool6p0_pool0Part0437
    gPool6p0_pool0Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0442 : BasePool := (.node gPool6p0_pool0Part0434
    gPool6p0_pool0Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0443 : BasePool := (.node gPool6p0_pool0Part0427
    gPool6p0_pool0Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0444 : BasePool := (.node gPool6p0_pool0Part0412
    gPool6p0_pool0Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0445 : BasePool := (.leaf ⟨((-2541, -3510, -7038), (7830,
    -435, -2610), (738, -7470,
    3459)), 0, 2, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0446 : BasePool := (.leaf ⟨((6531, 4590, -2142), (4590,
    -3885,
    5670), (2142, -5670,
    -5619)), 0, 2, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0447 : BasePool := (.node gPool6p0_pool0Part0445
    gPool6p0_pool0Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0448 : BasePool := (.leaf ⟨((4269, 6390, 3042), (-4950,
    5235,
    -4050), (-5058, 270,
    6531)), 0, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0449 : BasePool := (.leaf ⟨((6909, -4410, 1062), (-4230,
    -5565, 4410), (-1638, -4230,
    -6909)), 0, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0450 : BasePool := (.node gPool6p0_pool0Part0448
    gPool6p0_pool0Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0451 : BasePool := (.node gPool6p0_pool0Part0447
    gPool6p0_pool0Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0452 : BasePool := (.leaf ⟨((-7155, -2190, 3510), (162,
    -7155,
    -4134),
    (4134, -3510, 6237)), 0, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0453 : BasePool := (.leaf ⟨((333, 2730, 7794), (5706,
    -5715,
    1758), (5970,
    5310, -2115)), 0, 2, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0454 : BasePool := (.node gPool6p0_pool0Part0452
    gPool6p0_pool0Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0455 : BasePool := (.leaf ⟨((-3, 7830, 2646), (8154, 435,
    -1278), (-1350,
    2610, -7725)), 0, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0456 : BasePool := (.leaf ⟨((7155, -2610, -3210), (3858,
    6525,
    3294), (1494, -4350,
    6867)), 0, 2, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0457 : BasePool := (.node gPool6p0_pool0Part0455
    gPool6p0_pool0Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0458 : BasePool := (.node gPool6p0_pool0Part0454
    gPool6p0_pool0Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0459 : BasePool := (.node gPool6p0_pool0Part0451
    gPool6p0_pool0Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0460 : BasePool := (.leaf ⟨((-6045, 3510, -4410), (4698,
    -435,
    -6786), (-3114, -7470, -1677)), 0, 2, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0461 : BasePool := (.leaf ⟨((8109, -1590, 162), (1530,
    7965,
    1590), (-462, -1530, 8109)), 0, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0462 : BasePool := (.node gPool6p0_pool0Part0460
    gPool6p0_pool0Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0463 : BasePool := (.leaf ⟨((-2211, -6030, -5202), (990,
    -5565, 6030), (-7902, 990, 2211)), 0, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0464 : BasePool := (.leaf ⟨((-3357, -7290, -1974), (4026,
    -3555,
    6282), (-6390, 1590, 4995)), 0, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0465 : BasePool := (.node gPool6p0_pool0Part0463
    gPool6p0_pool0Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0466 : BasePool := (.node gPool6p0_pool0Part0462
    gPool6p0_pool0Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0467 : BasePool := (.leaf ⟨((7875, 1890, -1650), (462,
    -6435, -5166), (-2466, 4830, -6237)), 0, 3, 1, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0468 : BasePool := (.leaf ⟨((-7395, -90, -3690), (522,
    -8205,
    -846), (-3654, -990, 7347)), 0, 3, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0469 : BasePool := (.node gPool6p0_pool0Part0467
    gPool6p0_pool0Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0470 : BasePool := (.leaf ⟨((-7965, 2190, 270), (-2178,
    -7965,
    354), (354, 270, 8253)), 0, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0471 : BasePool := (.leaf ⟨((4995, 4410, 4890), (5802, -45,
    -5886),
    (-3114, 6990, -3123)), 0, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0472 : BasePool := (.node gPool6p0_pool0Part0470
    gPool6p0_pool0Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0473 : BasePool := (.node gPool6p0_pool0Part0469
    gPool6p0_pool0Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0474 : BasePool := (.node gPool6p0_pool0Part0466
    gPool6p0_pool0Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0475 : BasePool := (.node gPool6p0_pool0Part0459
    gPool6p0_pool0Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0476 : BasePool := (.leaf ⟨((-6147, 4950,
    -2454), (5046, 6525, 522), (2250, -1110, -7875)), 0, 3, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0477 : BasePool := (.leaf ⟨((-2211, -990, -7902),
    (6030, -5565, -990), (-5202, -6030, 2211)), 0, 3, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0478 : BasePool := (.node gPool6p0_pool0Part0476
    gPool6p0_pool0Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0479 : BasePool := (.leaf ⟨((3555, 7290,
    -1590), (-7158, 2835, -3006), (-2106, 2670, 7533)), 0, 3, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0480 : BasePool := (.leaf ⟨((7347, -3690,
    -846), (-3654, -7395, 522), (-990, -90, -8205)), 0, 3, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0481 : BasePool := (.node gPool6p0_pool0Part0479
    gPool6p0_pool0Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0482 : BasePool := (.node gPool6p0_pool0Part0478
    gPool6p0_pool0Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0483 : BasePool := (.leaf ⟨((-8163, 1110, -666), (-666, 45,
    8238), (1110, 8190, 45)), 0, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0484 : BasePool := (.leaf ⟨((-45,
    8190, 1110), (-8238, 45, -666), (-666, -1110, 8163)), 0, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0485 : BasePool := (.node gPool6p0_pool0Part0483
    gPool6p0_pool0Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0486 : BasePool := (.leaf ⟨((-1245,
    -3690, -7290), (522, -7395, 3654), (-8154, 90, 1347)), 0, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0487 : BasePool := (.leaf ⟨((-6045, -3510,
    4410), (-4698, -435, -6786), (3114, -7470, -1677)), 0, 3, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0488 : BasePool := (.node gPool6p0_pool0Part0486
    gPool6p0_pool0Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0489 : BasePool := (.node gPool6p0_pool0Part0485
    gPool6p0_pool0Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0490 : BasePool := (.node gPool6p0_pool0Part0482
    gPool6p0_pool0Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0491 : BasePool := (.leaf ⟨((6525, -4890, 1350), (-4698,
    -4995, 4614), (-1914, -4410, -6723)), 0, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0492 : BasePool := (.leaf ⟨((5715, -5310, 2730), (1758,
    -2115,
    -7794), (5706, 5970, -333)), 0, 3, 20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0493 : BasePool := (.node gPool6p0_pool0Part0491
    gPool6p0_pool0Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0494 : BasePool := (.leaf ⟨((8253, -354, -270), (-270,
    -7965,
    2190), (-354, -2178, -7965)), 0, 4, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0495 : BasePool := (.leaf ⟨((3069, 4158, 6450), (1758,
    6381,
    -4950), (-7470, 3210, 1485)), 0, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0496 : BasePool := (.node gPool6p0_pool0Part0494
    gPool6p0_pool0Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0497 : BasePool := (.node gPool6p0_pool0Part0493
    gPool6p0_pool0Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0498 : BasePool := (.leaf ⟨((5565, 6030, 990), (6066,
    -5613,
    90), (738, 666, -8205)), 0, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0499 : BasePool := (.leaf ⟨((-5517, -1494, -5970), (-5370,
    5085, 3690), (3006, 6342, -4365)), 0, 4, 8, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0500 : BasePool := (.node gPool6p0_pool0Part0498
    gPool6p0_pool0Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0501 : BasePool := (.leaf ⟨((-2349, -7218, 3270), (-1218,
    3699, 7290), (-7830, 1590, -2115)), 0, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0502 : BasePool := (.leaf ⟨((-5613, -6066, -90), (-6030,
    5565,
    990), (-666, 738, -8205)), 0, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0503 : BasePool := (.node gPool6p0_pool0Part0501
    gPool6p0_pool0Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0504 : BasePool := (.node gPool6p0_pool0Part0500
    gPool6p0_pool0Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0505 : BasePool := (.node gPool6p0_pool0Part0497
    gPool6p0_pool0Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0506 : BasePool := (.node gPool6p0_pool0Part0490
    gPool6p0_pool0Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0507 : BasePool := (.node gPool6p0_pool0Part0475
    gPool6p0_pool0Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0508 : BasePool := (.node gPool6p0_pool0Part0444
    gPool6p0_pool0Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0509 : BasePool := (.node gPool6p0_pool0Part0381
    gPool6p0_pool0Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p0_pool0Part0510 : BasePool := (.node gPool6p0_pool0Part0254
    gPool6p0_pool0Part0509)

/-- Generated certificate root. -/
noncomputable def pool0 : BasePool := gPool6p0_pool0Part0510

theorem pool0_ok : poolValid 19 29 dirs19 dirs29 pool0 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
