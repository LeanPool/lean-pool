/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p6 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool6` for the quad geo pool2p6 case. -/
noncomputable abbrev gPool2p6_pool6Part0000 : BasePool := (.leaf ⟨((-2615, -5240, 320), (-4280,
    2335, 3260), (-3040, 1220, -4865)), 2, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0001 : BasePool := (.leaf ⟨((-415, 1880, -5540), (3640,
    -4265,
    -1720), (-4580, -3560, -865)), 2, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0002 : BasePool := (.node gPool2p6_pool6Part0000
    gPool2p6_pool6Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0003 : BasePool := (.leaf ⟨((2335, 3260, -4280), (1220,
    -4865, -3040), (-5240, 320, -2615)), 3, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0004 : BasePool := (.leaf ⟨((65, 2860, 5120), (-5420, 1985,
    -1040), (-2240, -4720, 2665)), 3, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0005 : BasePool := (.node gPool2p6_pool6Part0003
    gPool2p6_pool6Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0006 : BasePool := (.node gPool2p6_pool6Part0002
    gPool2p6_pool6Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0007 : BasePool := (.leaf ⟨((5695, -340, -1360),
    (940, -3295, 4760), (-1040, -4840, -3145)), 4, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0008 : BasePool := (.leaf ⟨((-5815, -80, 760), (560,
    -4415, 3820), (520, 3860, 4385)), 4, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0009 : BasePool := (.node gPool2p6_pool6Part0007
    gPool2p6_pool6Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0010 : BasePool := (.leaf ⟨((-2355, -810, -5310), (-522,
    5805, -654), (5346, 210, -2403)), 0, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0011 : BasePool := (.leaf ⟨((1965, 5490, 630), (18, -675,
    5826),
    (5526, -1950, -243)), 0, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0012 : BasePool := (.node gPool2p6_pool6Part0010
    gPool2p6_pool6Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0013 : BasePool := (.node gPool2p6_pool6Part0009
    gPool2p6_pool6Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0014 : BasePool := (.node gPool2p6_pool6Part0006
    gPool2p6_pool6Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0015 : BasePool := (.leaf ⟨((2259, 3138, -4410),
    (4638, 1341, 3330), (2790, -4770, -1965)), 0, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0016 : BasePool := (.leaf ⟨((5379, -2322, -270), (-2322,
    -5229, -1290), (270, 1290, -5715)), 0, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0017 : BasePool := (.node gPool2p6_pool6Part0015
    gPool2p6_pool6Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0018 : BasePool := (.leaf ⟨((-5715, 1290, 270), (1290,
    5229, 2322), (270, 2322, -5379)), 0, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0019 : BasePool := (.leaf ⟨((4515, -3690, 630), (-3690,
    -4221,
    1722), (-630, -1722, -5571)), 0, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0020 : BasePool := (.node gPool2p6_pool6Part0018
    gPool2p6_pool6Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0021 : BasePool := (.node gPool2p6_pool6Part0017
    gPool2p6_pool6Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0022 : BasePool := (.leaf ⟨((-3645, 1614, 4302),
    (210, -5427, 2214), (4590, 1530, 3315)), 0, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0023 : BasePool := (.leaf ⟨((-45, 5514, -1998), (2490,
    1827, 4986), (5310, -810, -2355)), 0, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0024 : BasePool := (.node gPool2p6_pool6Part0022
    gPool2p6_pool6Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0025 : BasePool := (.leaf ⟨((2355, 1998, 4986), (-5310,
    45, 2490), (810, -5514, 1827)), 0, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0026 : BasePool := (.leaf ⟨((1395, 2574, -5082), (990,
    5043,
    2826),
    (5610, -1530, 765)), 0, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0027 : BasePool := (.node gPool2p6_pool6Part0025
    gPool2p6_pool6Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0028 : BasePool := (.node gPool2p6_pool6Part0024
    gPool2p6_pool6Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0029 : BasePool := (.node gPool2p6_pool6Part0021
    gPool2p6_pool6Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0030 : BasePool := (.node gPool2p6_pool6Part0014
    gPool2p6_pool6Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0031 : BasePool := (.leaf ⟨((1895, 5540,
    -340), (5372, -1921, -1360), (-1396, 128, -5695)), 1, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0032 : BasePool := (.leaf ⟨((-425, 136, 5848),
    (-5240, -2615, -320), (2600, -5248, 311)), 1, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0033 : BasePool := (.node gPool2p6_pool6Part0031
    gPool2p6_pool6Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0034 : BasePool := (.leaf ⟨((935, 3740, -4420),
    (-5660, -353, -1496), (-1220, 4504, 3553)), 1, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0035 : BasePool := (.leaf ⟨((865, 1528, -5596), (-1720,
    5471, 1228), (5540, 1460, 1255)), 2, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0036 : BasePool := (.node gPool2p6_pool6Part0034
    gPool2p6_pool6Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0037 : BasePool := (.node gPool2p6_pool6Part0033
    gPool2p6_pool6Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0038 : BasePool := (.leaf ⟨((95, -436, 5848),
    (4660, -3545, -340), (3560, 4652, 289)), 2, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0039 : BasePool := (.leaf ⟨((2713, 4316, -2900), (3484,
    -3937, -2600), (-3860, -520, -4385)), 3, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0040 : BasePool := (.node gPool2p6_pool6Part0038
    gPool2p6_pool6Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0041 : BasePool := (.leaf ⟨((-5015, -2992, 544),
    (-2480, 4631, 2608), (-1760, 2000, -5225)), 3, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0042 : BasePool := (.leaf ⟨((-2327, -2560, 4736), (2560,
    -5065, -1480), (4736, 1480, 3127)), 4, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0043 : BasePool := (.node gPool2p6_pool6Part0041
    gPool2p6_pool6Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0044 : BasePool := (.node gPool2p6_pool6Part0040
    gPool2p6_pool6Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0045 : BasePool := (.node gPool2p6_pool6Part0037
    gPool2p6_pool6Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0046 : BasePool := (.leaf ⟨((-2975,
    476, -5032), (-740, 5735, 980), (5000, 1132, -2849)), 4, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0047 : BasePool := (.leaf ⟨((-4375, 3904,
    -128), (-2240, -2665, -4720), (-3200, -3472, 3479)), 4, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0048 : BasePool := (.node gPool2p6_pool6Part0046
    gPool2p6_pool6Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0049 : BasePool := (.leaf ⟨((345,
    4140, 4140), (4140, -3105, 2760), (4140, 2760, -3105)), 0, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0050 : BasePool := (.leaf ⟨((-3105, 2760,
    4140), (2760, -3105, 4140), (4140, 4140, 345)), 0, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0051 : BasePool := (.node gPool2p6_pool6Part0049
    gPool2p6_pool6Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0052 : BasePool := (.node gPool2p6_pool6Part0048
    gPool2p6_pool6Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0053 : BasePool := (.leaf ⟨((-3315,
    -1530, -4590), (-4590, -765, 3570), (-1530, 5610, -765)), 0, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0054 : BasePool := (.leaf ⟨((-765, 3570,
    4590), (5610, -765, 1530), (1530, 4590, -3315)), 0, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0055 : BasePool := (.node gPool2p6_pool6Part0053
    gPool2p6_pool6Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0056 : BasePool := (.leaf ⟨((5865, 0, 0),
    (0, 5313, -2484), (0, 2484, 5313)), 0, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0057 : BasePool := (.leaf ⟨((3105, 4968, -276), (-2760,
    1449,
    -4968), (-4140, 2760, 3105)), 0, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0058 : BasePool := (.node gPool2p6_pool6Part0056
    gPool2p6_pool6Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0059 : BasePool := (.node gPool2p6_pool6Part0055
    gPool2p6_pool6Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0060 : BasePool := (.node gPool2p6_pool6Part0052
    gPool2p6_pool6Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0061 : BasePool := (.node gPool2p6_pool6Part0045
    gPool2p6_pool6Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0062 : BasePool := (.node gPool2p6_pool6Part0030
    gPool2p6_pool6Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0063 : BasePool := (.leaf ⟨((897, 0, 5796), (0, 5865, 0),
    (-5796, 0, 897)), 0, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0064 : BasePool := (.leaf ⟨((1955, -5290, 1610),
    (-3910, -115, 4370), (-3910, -2530, -3565)), 1, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0065 : BasePool := (.node gPool2p6_pool6Part0063
    gPool2p6_pool6Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0066 : BasePool := (.leaf ⟨((3519, -4140,
    2208), (4692, 3105, -1656), (0, 2760, 5175)), 0, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0067 : BasePool := (.leaf ⟨((-2975, 4760, 1700),
    (-3400, -425, -4760), (-3740, -3400, 2975)), 4, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0068 : BasePool := (.node gPool2p6_pool6Part0066
    gPool2p6_pool6Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0069 : BasePool := (.node gPool2p6_pool6Part0065
    gPool2p6_pool6Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0070 : BasePool := (.leaf ⟨((-5175,
    2760, 0), (1656, 3105, -4692), (-2208, -4140, -3519)), 0, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0071 : BasePool := (.leaf ⟨((3519, 2208,
    4140), (0, 5175, -2760), (-4692, 1656, 3105)), 0, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0072 : BasePool := (.node gPool2p6_pool6Part0070
    gPool2p6_pool6Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0073 : BasePool := (.leaf ⟨((3213, 3570,
    3366), (-4590, 765, 3570), (1734, -4590, 3213)), 0, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0074 : BasePool := (.leaf ⟨((4275, 3150, -2490),
    (3990, -2925, 3150), (450, -3990, -4275)), 0, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0075 : BasePool := (.node gPool2p6_pool6Part0073
    gPool2p6_pool6Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0076 : BasePool := (.node gPool2p6_pool6Part0072
    gPool2p6_pool6Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0077 : BasePool := (.node gPool2p6_pool6Part0069
    gPool2p6_pool6Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0078 : BasePool := (.leaf ⟨((-1955, 1610, 5290), (-5474,
    -1357, -1610), (782, -5474, 1955)), 3, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0079 : BasePool := (.leaf ⟨((4063, -4216, -340), (-3400,
    -2975, -3740), (2516, 2788, -4505)), 4, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0080 : BasePool := (.node gPool2p6_pool6Part0078
    gPool2p6_pool6Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0081 : BasePool := (.leaf ⟨((765, -102, 5814), (-1530,
    -5661,
    102), (5610, -1530, -765)), 0, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0082 : BasePool := (.leaf ⟨((-1955, 3910, 3910), (1886,
    -3427,
    4370), (5198, 2714, -115)), 1, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0083 : BasePool := (.node gPool2p6_pool6Part0081
    gPool2p6_pool6Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0084 : BasePool := (.node gPool2p6_pool6Part0080
    gPool2p6_pool6Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0085 : BasePool := (.leaf ⟨((-851, 5750, 782), (4370, 115,
    3910), (3818, 1150, -4301)), 4, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0086 : BasePool := (.leaf ⟨((-5185, -340, 2720), (-1972,
    4505,
    -3196), (-1904, -3740, -4097)), 1, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0087 : BasePool := (.node gPool2p6_pool6Part0085
    gPool2p6_pool6Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0088 : BasePool := (.leaf ⟨((-3145, -4624, -1768), (1360,
    1207, -5576), (4760, -3400, 425)), 1, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0089 : BasePool := (.leaf ⟨((-2975, -3400, -3740), (1496,
    3553, -4420), (4828, -3196, -935)), 3, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0090 : BasePool := (.node gPool2p6_pool6Part0088
    gPool2p6_pool6Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0091 : BasePool := (.node gPool2p6_pool6Part0087
    gPool2p6_pool6Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0092 : BasePool := (.node gPool2p6_pool6Part0084
    gPool2p6_pool6Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0093 : BasePool := (.node gPool2p6_pool6Part0077
    gPool2p6_pool6Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0094 : BasePool := (.leaf ⟨((289, -340, -5848), (-5780,
    935,
    -340), (952, 5780, -289)), 4,
    2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0095 : BasePool := (.leaf ⟨((765, 102, -5814), (1530,
    -5661,
    102), (-5610, -1530, -765)), 0, 5, 0,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0096 : BasePool := (.node gPool2p6_pool6Part0094
    gPool2p6_pool6Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0097 : BasePool := (.leaf ⟨((675, 4650, 3510), (5490, 675,
    -1950), (-1950, 3510, -4275)), 0, 0, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0098 : BasePool := (.leaf ⟨((-4515, 630, 3690), (-3330,
    1965,
    -4410), (-1710, -5490, -1155)), 0, 0, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0099 : BasePool := (.node gPool2p6_pool6Part0097
    gPool2p6_pool6Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0100 : BasePool := (.node gPool2p6_pool6Part0096
    gPool2p6_pool6Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0101 : BasePool := (.leaf ⟨((1357, 1610, 5474), (5474,
    -1955,
    -782), (1610, 5290, -1955)),
    4, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0102 : BasePool := (.leaf ⟨((-2205, -4590, -2910), (3990,
    765,
    -4230), (3690, -3570, 2835)), 0, 0,
    2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0103 : BasePool := (.node gPool2p6_pool6Part0101
    gPool2p6_pool6Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0104 : BasePool := (.leaf ⟨((1965, -3330, -4410), (630,
    -4515,
    3690), (-5490, -1710, -1155)), 0,
    0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0105 : BasePool := (.leaf ⟨((765, 4230, 3990), (-3570,
    -2835,
    3690), (4590, -2910, 2205)), 0, 0, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0106 : BasePool := (.node gPool2p6_pool6Part0104
    gPool2p6_pool6Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0107 : BasePool := (.node gPool2p6_pool6Part0103
    gPool2p6_pool6Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0108 : BasePool := (.node gPool2p6_pool6Part0100
    gPool2p6_pool6Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0109 : BasePool := (.leaf ⟨((989, -5198, -2530), (-598,
    2461,
    -5290), (5750, 1150,
    -115)), 3, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0110 : BasePool := (.leaf ⟨((989, 2530, -5198), (-5750,
    -115,
    -1150), (-598, 5290, 2461)),
    4, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0111 : BasePool := (.node gPool2p6_pool6Part0109
    gPool2p6_pool6Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0112 : BasePool := (.leaf ⟨((3383, -2720, 3944), (-544,
    -5015,
    -2992), (4760, 1360,
    -3145)), 3, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0113 : BasePool := (.leaf ⟨((-5085, 2490, 1530), (-1710,
    -45,
    -5610), (-2370, -5310, 765)),
    0, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0114 : BasePool := (.node gPool2p6_pool6Part0112
    gPool2p6_pool6Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0115 : BasePool := (.node gPool2p6_pool6Part0111
    gPool2p6_pool6Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0116 : BasePool := (.leaf ⟨((5715, -990, -870), (1290,
    4995,
    2790), (270, -2910,
    5085)), 0, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0117 : BasePool := (.leaf ⟨((5085, 870, -2790), (-270,
    5715,
    1290), (2910, -990, 4995)),
    0, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0118 : BasePool := (.node gPool2p6_pool6Part0116
    gPool2p6_pool6Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0119 : BasePool := (.leaf ⟨((-1955, -3910, -3910), (-4462,
    3565, -1334), (3266, 2530,
    -4163)), 4, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0120 : BasePool := (.leaf ⟨((115, 5750, -1150), (-2530,
    -989,
    -5198), (-5290, 598, 2461)),
    4, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0121 : BasePool := (.node gPool2p6_pool6Part0119
    gPool2p6_pool6Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0122 : BasePool := (.node gPool2p6_pool6Part0118
    gPool2p6_pool6Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0123 : BasePool := (.node gPool2p6_pool6Part0115
    gPool2p6_pool6Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0124 : BasePool := (.node gPool2p6_pool6Part0108
    gPool2p6_pool6Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0125 : BasePool := (.node gPool2p6_pool6Part0093
    gPool2p6_pool6Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0126 : BasePool := (.node gPool2p6_pool6Part0062
    gPool2p6_pool6Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0127 : BasePool := (.leaf ⟨((5695, 340, -1360),
    (884, -5287, 2380), (-1088, -2516, -5185)), 2, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0128 : BasePool := (.leaf ⟨((2023, -5236, 1700), (2380,
    2465, 4760), (-4964, -952, 2975)), 4, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0129 : BasePool := (.node gPool2p6_pool6Part0127
    gPool2p6_pool6Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0130 : BasePool := (.leaf ⟨((-4199, -2380, 3332), (2380,
    2465, 4760), (-3332, 4760, -799)), 4, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0131 : BasePool := (.leaf ⟨((-2465, 4760, 2380), (-3080,
    -3415,
    3640), (4340, 280, 3935)), 3, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0132 : BasePool := (.node gPool2p6_pool6Part0130
    gPool2p6_pool6Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0133 : BasePool := (.node gPool2p6_pool6Part0129
    gPool2p6_pool6Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0134 : BasePool := (.leaf ⟨((4415, -560, -3820), (80,
    5815, -760), (3860, 520, 4385)), 3, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0135 : BasePool := (.leaf ⟨((-2061, 102, 5490), (-1398,
    5661,
    -630), (-5310, -1530, -1965)), 0, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0136 : BasePool := (.node gPool2p6_pool6Part0134
    gPool2p6_pool6Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0137 : BasePool := (.leaf ⟨((-4275, 1950, 3510), (-3510,
    675, -4650), (-1950, -5490, 675)), 0, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0138 : BasePool := (.leaf ⟨((765, 1290, 5670), (4590,
    -3645,
    210), (3570, 4410, -1485)), 0, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0139 : BasePool := (.node gPool2p6_pool6Part0137
    gPool2p6_pool6Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0140 : BasePool := (.node gPool2p6_pool6Part0136
    gPool2p6_pool6Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0141 : BasePool := (.node gPool2p6_pool6Part0133
    gPool2p6_pool6Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0142 : BasePool := (.leaf ⟨((2023, 5236,
    1700), (-2380, 2465, -4760), (-4964, 952, 2975)), 2, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0143 : BasePool := (.leaf ⟨((1055, 3260, 4760),
    (4540, -3455, 1360), (3560, 3440, -3145)), 1, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0144 : BasePool := (.node gPool2p6_pool6Part0142
    gPool2p6_pool6Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0145 : BasePool := (.leaf ⟨((1535, 1760, 5380),
    (-4480, 3785, 40), (-3460, -4120, 2335)), 2, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0146 : BasePool := (.leaf ⟨((-5015, 3040, 80), (2720,
    4415, 2740), (1360, 2380, -5185)), 2, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0147 : BasePool := (.node gPool2p6_pool6Part0145
    gPool2p6_pool6Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0148 : BasePool := (.node gPool2p6_pool6Part0144
    gPool2p6_pool6Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0149 : BasePool := (.leaf ⟨((2465, -140, 5320),
    (-2380, 5215, 1240), (-4760, -2680, 2135)), 4, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0150 : BasePool := (.leaf ⟨((765, -1530, 5610), (-2646,
    4947, 1710), (-5178, -2754, -45)), 0, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0151 : BasePool := (.node gPool2p6_pool6Part0149
    gPool2p6_pool6Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0152 : BasePool := (.leaf ⟨((-45, -1710, -5610), (-2754,
    -4947, 1530), (-5178, 2646, -765)), 0, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0153 : BasePool := (.leaf ⟨((4995, -1290, -2790), (-1734,
    3213,
    -4590), (2538, 4734, 2355)), 0, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0154 : BasePool := (.node gPool2p6_pool6Part0152
    gPool2p6_pool6Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0155 : BasePool := (.node gPool2p6_pool6Part0151
    gPool2p6_pool6Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0156 : BasePool := (.node gPool2p6_pool6Part0148
    gPool2p6_pool6Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0157 : BasePool := (.node gPool2p6_pool6Part0141
    gPool2p6_pool6Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0158 : BasePool := (.leaf ⟨((-3987,
    1950, 3834), (3666, 4275, 1638), (-2250, 3510, -4125)), 0, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0159 : BasePool := (.leaf ⟨((1005, 3510,
    4590), (-4590, 3315, -1530), (-3510, -3330, 3315)), 0, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0160 : BasePool := (.node gPool2p6_pool6Part0158
    gPool2p6_pool6Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0161 : BasePool := (.leaf ⟨((-5805,
    810, 210), (-210, -2835, 5130), (810, 5070, 2835)), 0, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0162 : BasePool := (.leaf ⟨((-2835, -210,
    5130), (810, -5805, 210), (5070, 810, 2835)), 0, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0163 : BasePool := (.node gPool2p6_pool6Part0161
    gPool2p6_pool6Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0164 : BasePool := (.node gPool2p6_pool6Part0160
    gPool2p6_pool6Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0165 : BasePool := (.leaf ⟨((765,
    5670, 1290), (-3570, 1485, -4410), (-4590, -210, 3645)), 0, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0166 : BasePool := (.leaf ⟨((2839, -4352,
    -2720), (4352, 3689, -1360), (2720, -1360, 5015)), 1, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0167 : BasePool := (.node gPool2p6_pool6Part0165
    gPool2p6_pool6Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0168 : BasePool := (.leaf ⟨((-4135,
    1820, 3740), (2860, -2585, 4420), (3020, 4940, 935)), 1, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0169 : BasePool := (.leaf ⟨((-1825, 5240,
    -1900), (4760, 425, -3400), (-2900, -2600, -4385)), 1, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0170 : BasePool := (.node gPool2p6_pool6Part0168
    gPool2p6_pool6Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0171 : BasePool := (.node gPool2p6_pool6Part0167
    gPool2p6_pool6Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0172 : BasePool := (.node gPool2p6_pool6Part0164
    gPool2p6_pool6Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0173 : BasePool := (.leaf ⟨((4865, -2800, -1700), (-2800,
    -1975, -4760), (1700, 4760, -2975)), 2, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0174 : BasePool := (.leaf ⟨((-985, -3820, -4340), (-4540,
    -2215, 2980), (-3580, 3860, -2585)), 2, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0175 : BasePool := (.node gPool2p6_pool6Part0173
    gPool2p6_pool6Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0176 : BasePool := (.leaf ⟨((-3785, -4120, -1760), (40,
    -2335,
    5380), (-4480, 3460, 1535)), 3, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0177 : BasePool := (.leaf ⟨((-4735, 2980, 1760), (2140,
    4865,
    -2480), (-2720, -1360, -5015)), 3, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0178 : BasePool := (.node gPool2p6_pool6Part0176
    gPool2p6_pool6Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0179 : BasePool := (.node gPool2p6_pool6Part0175
    gPool2p6_pool6Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0180 : BasePool := (.leaf ⟨((425, -2600, -5240), (-3400,
    -4385, 1900), (-4760, 2900, -1825)), 4, 0,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0181 : BasePool := (.leaf ⟨((4029, -3978, -1530), (522,
    -1629,
    5610), (-4230, -3990, -765)), 0, 1, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0182 : BasePool := (.node gPool2p6_pool6Part0180
    gPool2p6_pool6Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0183 : BasePool := (.leaf ⟨((1683, -5406, -1530), (-2370,
    765,
    -5310), (5094, 2142, -1965)), 0, 1, 2,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0184 : BasePool := (.leaf ⟨((-2355, -2790, -4590), (-3834,
    -2637, 3570), (-3762, 4434, -765)), 0, 1, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0185 : BasePool := (.node gPool2p6_pool6Part0183
    gPool2p6_pool6Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0186 : BasePool := (.node gPool2p6_pool6Part0182
    gPool2p6_pool6Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0187 : BasePool := (.node gPool2p6_pool6Part0179
    gPool2p6_pool6Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0188 : BasePool := (.node gPool2p6_pool6Part0172
    gPool2p6_pool6Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0189 : BasePool := (.node gPool2p6_pool6Part0157
    gPool2p6_pool6Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0190 : BasePool := (.leaf ⟨((1683, -5406, -1530), (-2910,
    -2205,
    4590), (-4806, -558, -3315)), 0, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0191 : BasePool := (.leaf ⟨((-2925, -3150, -3990), (4914,
    -573,
    -3150), (1302, -4914, 2925)), 0, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0192 : BasePool := (.node gPool2p6_pool6Part0190
    gPool2p6_pool6Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0193 : BasePool := (.leaf ⟨((-4461, 3402, -1710), (3798,
    3789, -2370), (-270, -2910, -5085)), 0, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0194 : BasePool := (.leaf ⟨((3843, -3990, -1926), (-426,
    2205,
    -5418), (4410, 3690, 1155)), 0, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0195 : BasePool := (.node gPool2p6_pool6Part0193
    gPool2p6_pool6Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0196 : BasePool := (.node gPool2p6_pool6Part0192
    gPool2p6_pool6Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0197 : BasePool := (.leaf ⟨((669, -990, 5742), (-990,
    -5715, -870), (5742, -870, -819)), 0, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0198 : BasePool := (.leaf ⟨((2397, -4590, -2754), (-2754,
    -3645,
    3678), (-4590, -210, -3645)), 0, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0199 : BasePool := (.node gPool2p6_pool6Part0197
    gPool2p6_pool6Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0200 : BasePool := (.leaf ⟨((-2835, 210, 5130), (-4542,
    -2835, -2394), (2394, -5130, 1533)), 0, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0201 : BasePool := (.leaf ⟨((2403, -2250, -4854), (2646,
    -4125, 3222), (-4650, -3510, -675)), 0, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0202 : BasePool := (.node gPool2p6_pool6Part0200
    gPool2p6_pool6Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0203 : BasePool := (.node gPool2p6_pool6Part0199
    gPool2p6_pool6Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0204 : BasePool := (.node gPool2p6_pool6Part0196
    gPool2p6_pool6Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0205 : BasePool := (.leaf ⟨((-2205,
    -2910, 4590), (-5406, 1683, -1530), (-558, -4806, -3315)), 0, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0206 : BasePool := (.leaf ⟨((3411, 1302,
    -4590), (102, -5661, -1530), (-4770, 810, -3315)), 0, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0207 : BasePool := (.node gPool2p6_pool6Part0205
    gPool2p6_pool6Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0208 : BasePool := (.leaf ⟨((-2925, 3150,
    3990), (-4914, -573, -3150), (-1302, -4914, 2925)), 0, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0209 : BasePool := (.leaf ⟨((3213, -4734,
    1290), (-4590, -2355, 2790), (-1734, -2538, -4995)), 0, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0210 : BasePool := (.node gPool2p6_pool6Part0208
    gPool2p6_pool6Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0211 : BasePool := (.node gPool2p6_pool6Part0207
    gPool2p6_pool6Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0212 : BasePool := (.leaf ⟨((-765, 2370, 5310), (3570,
    4419,
    -1458), (-4590, 3042, -2019)), 0, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0213 : BasePool := (.leaf ⟨((-2835, -2394, 4542), (5130,
    -1533, 2394), (210, 5130, 2835)), 0, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0214 : BasePool := (.node gPool2p6_pool6Part0212
    gPool2p6_pool6Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0215 : BasePool := (.leaf ⟨((3315, 3978, -2754), (3510,
    -4275,
    -1950), (-3330, -546, -4797)), 0, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0216 : BasePool := (.leaf ⟨((5085, -870, -2790), (-2490,
    -4221, -3222), (-1530, 3978, -4029)), 0, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0217 : BasePool := (.node gPool2p6_pool6Part0215
    gPool2p6_pool6Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0218 : BasePool := (.node gPool2p6_pool6Part0214
    gPool2p6_pool6Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0219 : BasePool := (.node gPool2p6_pool6Part0211
    gPool2p6_pool6Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0220 : BasePool := (.node gPool2p6_pool6Part0204
    gPool2p6_pool6Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0221 : BasePool := (.leaf ⟨((-3315, -4590, -1530), (3510,
    -1005, -4590), (3330, -3510,
    3315)), 0, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0222 : BasePool := (.leaf ⟨((-935, -4420, -3740), (-3196,
    3553, -3400), (4828, 1496,
    -2975)), 3, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0223 : BasePool := (.node gPool2p6_pool6Part0221
    gPool2p6_pool6Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0224 : BasePool := (.leaf ⟨((-5815, 80, -760), (-560,
    -4415,
    3820), (-520, 3860,
    4385)), 1, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0225 : BasePool := (.leaf ⟨((2135, 4760, 2680), (-5320,
    2465,
    -140), (-1240, -2380, 5215)),
    2, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0226 : BasePool := (.node gPool2p6_pool6Part0224
    gPool2p6_pool6Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0227 : BasePool := (.node gPool2p6_pool6Part0223
    gPool2p6_pool6Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0228 : BasePool := (.leaf ⟨((415, -5660, -1480), (-1820,
    -1535, 5360), (-5560, 80,
    -1865)), 2, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0229 : BasePool := (.leaf ⟨((-2945, 4060, -3040), (1060,
    -2945, -4960), (-4960, -3040,
    745)), 2, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0230 : BasePool := (.node gPool2p6_pool6Part0228
    gPool2p6_pool6Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0231 : BasePool := (.leaf ⟨((-3425, 760, 4700), (-4760,
    -425,
    -3400), (-100, -5800,
    865)), 2, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0232 : BasePool := (.leaf ⟨((-3145, 1040, 4840), (1360,
    5695,
    -340), (-4760, 940, -3295)),
    2, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0233 : BasePool := (.node gPool2p6_pool6Part0231
    gPool2p6_pool6Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0234 : BasePool := (.node gPool2p6_pool6Part0230
    gPool2p6_pool6Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0235 : BasePool := (.node gPool2p6_pool6Part0227
    gPool2p6_pool6Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0236 : BasePool := (.leaf ⟨((-3175, 2740, 4100), (-3260,
    -4825, 700),
    (3700, -1900, 4135)), 3, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0237 : BasePool := (.leaf ⟨((5185, -340, -2720), (-980,
    -5665,
    -1160), (-2560,
    1480, -5065)), 3, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0238 : BasePool := (.node gPool2p6_pool6Part0236
    gPool2p6_pool6Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0239 : BasePool := (.leaf ⟨((-3935, 4340, 280), (2380,
    2465,
    -4760), (-3640,
    -3080, -3415)), 3, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0240 : BasePool := (.leaf ⟨((-3145, -3440, 3560), (-1360,
    -3455, -4540), (4760,
    -3260, 1055)), 3, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0241 : BasePool := (.node gPool2p6_pool6Part0239
    gPool2p6_pool6Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0242 : BasePool := (.node gPool2p6_pool6Part0238
    gPool2p6_pool6Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0243 : BasePool := (.leaf ⟨((2905, 3740, -3460), (-2060,
    4505,
    3140), (4660, -340, 3545)), 4, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0244 : BasePool := (.leaf ⟨((-665, -1540, -5620), (-4180,
    -3815, 1540),
    (-4060, 4180, -665)), 4, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0245 : BasePool := (.node gPool2p6_pool6Part0243
    gPool2p6_pool6Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0246 : BasePool := (.leaf ⟨((-5815, -560, 520), (80, -4415,
    -3860),
    (760, -3820, 4385)), 4, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0247 : BasePool := (.leaf ⟨((-45, 2490, 5310), (5514, 1827,
    -810), (-1998,
    4986, -2355)), 0, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0248 : BasePool := (.node gPool2p6_pool6Part0246
    gPool2p6_pool6Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0249 : BasePool := (.node gPool2p6_pool6Part0245
    gPool2p6_pool6Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0250 : BasePool := (.node gPool2p6_pool6Part0242
    gPool2p6_pool6Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0251 : BasePool := (.node gPool2p6_pool6Part0235
    gPool2p6_pool6Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0252 : BasePool := (.node gPool2p6_pool6Part0220
    gPool2p6_pool6Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0253 : BasePool := (.node gPool2p6_pool6Part0189
    gPool2p6_pool6Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0254 : BasePool := (.node gPool2p6_pool6Part0126
    gPool2p6_pool6Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0255 : BasePool := (.leaf ⟨((3747, -954, -4410), (-2790,
    -4995, -1290), (-3546, 2922, -3645)), 0, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0256 : BasePool := (.leaf ⟨((-333, 2250, 5406), (-1206,
    -5325,
    2142), (5730, -990, 765)), 0, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0257 : BasePool := (.node gPool2p6_pool6Part0255
    gPool2p6_pool6Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0258 : BasePool := (.leaf ⟨((2835, -3690, -3570), (1638,
    4515,
    -3366), (4866, 630, 3213)), 0, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0259 : BasePool := (.leaf ⟨((4131,
    -3570, -2142), (210, -2835, 5130), (-4158, -3690, -1869)), 0, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0260 : BasePool := (.node gPool2p6_pool6Part0258
    gPool2p6_pool6Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0261 : BasePool := (.node gPool2p6_pool6Part0257
    gPool2p6_pool6Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0262 : BasePool := (.leaf ⟨((-1437, 5310, 2034), (4734,
    -45,
    3462), (3150, 2490, -4275)), 0, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0263 : BasePool := (.leaf ⟨((1155, 4410, 3690), (4662,
    1485,
    -3234), (-3366, 3570, -3213)), 0, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0264 : BasePool := (.node gPool2p6_pool6Part0262
    gPool2p6_pool6Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0265 : BasePool := (.leaf ⟨((2403, -5310, 654), (-5346,
    -2355,
    522), (-210, -810, -5805)), 0, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0266 : BasePool := (.leaf ⟨((-3315, 4590, 1530), (-4302,
    -3645, 1614), (2214, -210, 5427)), 0, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0267 : BasePool := (.node gPool2p6_pool6Part0265
    gPool2p6_pool6Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0268 : BasePool := (.node gPool2p6_pool6Part0264
    gPool2p6_pool6Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0269 : BasePool := (.node gPool2p6_pool6Part0261
    gPool2p6_pool6Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0270 : BasePool := (.leaf ⟨((45, -2490, 5310), (-3462,
    4275,
    2034), (-4734, -3150, -1437)), 0, 2,
    16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0271 : BasePool := (.leaf ⟨((2733, 990, -5094), (3006,
    -4995,
    642), (-4230, -2910, -2835)), 0, 3, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0272 : BasePool := (.node gPool2p6_pool6Part0270
    gPool2p6_pool6Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0273 : BasePool := (.leaf ⟨((1965, 2790, -4770), (1962,
    -5085,
    -2166), (-5166, -870, -2637)), 0, 3,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0274 : BasePool := (.leaf ⟨((-3651, 810, 4518), (4230,
    2835,
    2910), (-1782, 5070, -2349)), 0, 3, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0275 : BasePool := (.node gPool2p6_pool6Part0273
    gPool2p6_pool6Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0276 : BasePool := (.node gPool2p6_pool6Part0272
    gPool2p6_pool6Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0277 : BasePool := (.leaf ⟨((1683, 5406, -1530), (2910,
    -2205,
    -4590), (-4806, 558, -3315)),
    0, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0278 : BasePool := (.leaf ⟨((2355, 810, -5310), (4986,
    1827,
    2490), (1998, -5514, 45)), 0, 4, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0279 : BasePool := (.node gPool2p6_pool6Part0277
    gPool2p6_pool6Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0280 : BasePool := (.leaf ⟨((-4275, 3150, 2490), (-2034,
    1437,
    -5310), (-3462, -4734, 45)), 0, 4,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0281 : BasePool := (.leaf ⟨((-1341, 4638, 3330), (3138,
    -2259,
    4410), (4770, 2790, -1965)), 0, 4, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0282 : BasePool := (.node gPool2p6_pool6Part0280
    gPool2p6_pool6Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0283 : BasePool := (.node gPool2p6_pool6Part0279
    gPool2p6_pool6Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0284 : BasePool := (.node gPool2p6_pool6Part0276
    gPool2p6_pool6Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0285 : BasePool := (.node gPool2p6_pool6Part0269
    gPool2p6_pool6Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0286 : BasePool := (.leaf ⟨((1485, 4662, -3234), (4410,
    1155,
    3690), (3570,
    -3366, -3213)), 0, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0287 : BasePool := (.leaf ⟨((-1965, -18, 5526), (-5490,
    675,
    -1950), (-630, -5826,
    -243)), 0, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0288 : BasePool := (.node gPool2p6_pool6Part0286
    gPool2p6_pool6Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0289 : BasePool := (.leaf ⟨((3645, 2922, 3546), (-1290,
    4995,
    -2790), (-4410, 954,
    3747)), 0, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0290 : BasePool := (.leaf ⟨((-765, 4230, 3990), (1530,
    4029,
    -3978), (-5610, 522, -1629)),
    0, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0291 : BasePool := (.node gPool2p6_pool6Part0289
    gPool2p6_pool6Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0292 : BasePool := (.node gPool2p6_pool6Part0288
    gPool2p6_pool6Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0293 : BasePool := (.leaf ⟨((4515, -1638, -3366), (3690,
    2835,
    3570), (630, -4866,
    3213)), 0, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0294 : BasePool := (.leaf ⟨((1395, 5082, 2574), (5610,
    -765,
    -1530), (-990, 2826, -5043)),
    0, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0295 : BasePool := (.node gPool2p6_pool6Part0293
    gPool2p6_pool6Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0296 : BasePool := (.leaf ⟨((-1005, 54, 5778), (-3510,
    4653,
    -654), (-4590, -3570, -765)),
    0, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0297 : BasePool := (.leaf ⟨((-765, -3990, -4230), (5610,
    -1629, 522), (-1530, -3978, 4029)), 0, 6,
    18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0298 : BasePool := (.node gPool2p6_pool6Part0296
    gPool2p6_pool6Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0299 : BasePool := (.node gPool2p6_pool6Part0295
    gPool2p6_pool6Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0300 : BasePool := (.node gPool2p6_pool6Part0292
    gPool2p6_pool6Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0301 : BasePool := (.leaf ⟨((1559, -5488, -1360), (-2800,
    -1975, 4760), (-4912,
    -616, -3145)), 1, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0302 : BasePool := (.leaf ⟨((-2273, -2564, -4760), (964,
    -5273, 2380), (-5320, 140,
    2465)), 1, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0303 : BasePool := (.node gPool2p6_pool6Part0301
    gPool2p6_pool6Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0304 : BasePool := (.leaf ⟨((-5119, -892, 2720), (-1180,
    5735,
    -340), (-2608, -844,
    -5185)), 1, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0305 : BasePool := (.leaf ⟨((599, 632, -5800), (5560, 1705,
    760), (1768, -5576, -425)), 1,
    1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0306 : BasePool := (.node gPool2p6_pool6Part0304
    gPool2p6_pool6Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0307 : BasePool := (.node gPool2p6_pool6Part0303
    gPool2p6_pool6Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0308 : BasePool := (.leaf ⟨((-1433, 5380, -1844), (-5660,
    -1535, -80), (-556, 1760,
    5567)), 1, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0309 : BasePool := (.leaf ⟨((-985, -4540, -3580), (5764,
    -1055, -248), (-452, -3560, 4639)),
    1, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0310 : BasePool := (.node gPool2p6_pool6Part0308
    gPool2p6_pool6Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0311 : BasePool := (.leaf ⟨((2777, -3460, 3836), (-4900,
    -385,
    3200), (-1636, -4720,
    -3073)), 1, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0312 : BasePool := (.leaf ⟨((-3295, -4840, -340), (3608,
    -2719, 3740), (-3244, 1892,
    4505)), 1, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0313 : BasePool := (.node gPool2p6_pool6Part0311
    gPool2p6_pool6Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0314 : BasePool := (.node gPool2p6_pool6Part0310
    gPool2p6_pool6Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0315 : BasePool := (.node gPool2p6_pool6Part0307
    gPool2p6_pool6Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0316 : BasePool := (.node gPool2p6_pool6Part0300
    gPool2p6_pool6Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0317 : BasePool := (.node gPool2p6_pool6Part0285
    gPool2p6_pool6Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0318 : BasePool := (.leaf ⟨((5735, -1180, -340),
    (-892, -5119, 2720), (-844, -2608, -5185)), 1, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0319 : BasePool := (.leaf ⟨((1855, -4940, 2560),
    (-5228, -2471, -980), (1904, -1972, -5185)), 1, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0320 : BasePool := (.node gPool2p6_pool6Part0318
    gPool2p6_pool6Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0321 : BasePool := (.leaf ⟨((-2215, -5380,
    740), (4132, -1151, 4000), (-3524, 2032, 4225)), 1, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0322 : BasePool := (.leaf ⟨((191, -5488, 2060),
    (3040, 1855, 4660), (-5012, 916, 2905)), 1, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0323 : BasePool := (.node gPool2p6_pool6Part0321
    gPool2p6_pool6Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0324 : BasePool := (.node gPool2p6_pool6Part0320
    gPool2p6_pool6Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0325 : BasePool := (.leaf ⟨((-95, 4660,
    -3560), (-5492, -1319, -1580), (-2056, 3308, 4385)), 1, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0326 : BasePool := (.leaf ⟨((4135, 700,
    -4100), (4100, 287, 4184), (700, -5816, -287)), 1, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0327 : BasePool := (.node gPool2p6_pool6Part0325
    gPool2p6_pool6Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0328 : BasePool := (.leaf ⟨((-1055, -3524,
    -4568), (-3140, -3545, 3460), (-4840, 3068, -1249)), 1, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0329 : BasePool := (.leaf ⟨((1025, -1276,
    -5632), (-3740, -4505, 340), (-4400, 3532, -1601)), 1, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0330 : BasePool := (.node gPool2p6_pool6Part0328
    gPool2p6_pool6Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0331 : BasePool := (.node gPool2p6_pool6Part0327
    gPool2p6_pool6Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0332 : BasePool := (.node gPool2p6_pool6Part0324
    gPool2p6_pool6Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0333 : BasePool := (.leaf ⟨((1825, 2068, 5176), (-1900,
    5351,
    -1468), (-5240, -1220, 2335)), 1, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0334 : BasePool := (.leaf ⟨((385, 3460, 4720), (-4900,
    2777,
    -1636), (-3200, -3836, 3073)), 1, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0335 : BasePool := (.node gPool2p6_pool6Part0333
    gPool2p6_pool6Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0336 : BasePool := (.leaf ⟨((3743, -3976, 2140), (1976,
    -1057,
    -5420), (4060, 4180, 665)), 2, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0337 : BasePool := (.leaf ⟨((4447, -2804, 2600), (-1396,
    -4903, -2900), (3560, 1580, -4385)), 2, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0338 : BasePool := (.node gPool2p6_pool6Part0336
    gPool2p6_pool6Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0339 : BasePool := (.node gPool2p6_pool6Part0335
    gPool2p6_pool6Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0340 : BasePool := (.leaf ⟨((3895, 2560, 3560), (-4352,
    2839,
    2720), (-536, -4448, 3785)), 2, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0341 : BasePool := (.leaf ⟨((-4009, 2888, 3160), (4280,
    2615,
    3040), (88, 4384, -3895)), 2, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0342 : BasePool := (.node gPool2p6_pool6Part0340
    gPool2p6_pool6Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0343 : BasePool := (.leaf ⟨((1831, -5420, 1292), (5492,
    1985,
    544), (-940, 1040, 5695)), 2, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0344 : BasePool := (.leaf ⟨((-4553, -2720, 2504), (-3040,
    5015, -80), (-2104, -1360, -5303)), 2, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0345 : BasePool := (.node gPool2p6_pool6Part0343
    gPool2p6_pool6Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0346 : BasePool := (.node gPool2p6_pool6Part0342
    gPool2p6_pool6Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0347 : BasePool := (.node gPool2p6_pool6Part0339
    gPool2p6_pool6Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0348 : BasePool := (.node gPool2p6_pool6Part0332
    gPool2p6_pool6Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0349 : BasePool := (.leaf ⟨((3383, 2720, -3944), (-1760,
    -3785, -4120), (-4456, 3560,
    -1367)), 2, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0350 : BasePool := (.leaf ⟨((-487, 1220, 5716), (-5380,
    -2335,
    40), (2284, -5240, 1313)),
    2, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0351 : BasePool := (.node gPool2p6_pool6Part0349
    gPool2p6_pool6Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0352 : BasePool := (.leaf ⟨((703, 3700, 4496), (-1900,
    -4135,
    3700), (5504, -1900, 703)),
    2, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0353 : BasePool := (.leaf ⟨((5695, 1396, 128), (340, -1895,
    5540), (1360, -5372, -1921)), 2, 5, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0354 : BasePool := (.node gPool2p6_pool6Part0352
    gPool2p6_pool6Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0355 : BasePool := (.node gPool2p6_pool6Part0351
    gPool2p6_pool6Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0356 : BasePool := (.leaf ⟨((-5785, 740, -620), (220,
    -2657,
    -5224), (-940, -5176, 2593)), 2,
    6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0357 : BasePool := (.leaf ⟨((3295, -340, 4840), (4372,
    -2329,
    -3140), (2104, 5372, -1055)), 3, 1, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0358 : BasePool := (.node gPool2p6_pool6Part0356
    gPool2p6_pool6Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0359 : BasePool := (.leaf ⟨((4063, -4216, 340), (-1816,
    -1313,
    5420), (-3820, -3860, -2215)), 3, 1,
    10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0360 : BasePool := (.leaf ⟨((3745, -1240, -4340), (-2728,
    3871, -3460), (3596, 4228, 1895)), 3, 1, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0361 : BasePool := (.node gPool2p6_pool6Part0359
    gPool2p6_pool6Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0362 : BasePool := (.node gPool2p6_pool6Part0358
    gPool2p6_pool6Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0363 : BasePool := (.node gPool2p6_pool6Part0355
    gPool2p6_pool6Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0364 : BasePool := (.leaf ⟨((-665, -2140, -5420), (2876,
    -4865, 1568), (-5068,
    -2480, 1601)), 3, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0365 : BasePool := (.leaf ⟨((3745, -1240, -4340), (4216,
    2975,
    2788), (1612, -4900,
    2791)), 3, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0366 : BasePool := (.node gPool2p6_pool6Part0364
    gPool2p6_pool6Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0367 : BasePool := (.leaf ⟨((3671, -3560, -2872), (4328,
    3895,
    704), (1480, -2560,
    5065)), 3, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0368 : BasePool := (.leaf ⟨((2719, -220, -5192), (4708,
    2585,
    2356), (2200, -5260, 1375)),
    3, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0369 : BasePool := (.node gPool2p6_pool6Part0367
    gPool2p6_pool6Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0370 : BasePool := (.node gPool2p6_pool6Part0366
    gPool2p6_pool6Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0371 : BasePool := (.leaf ⟨((935, 5260, 2420), (5644,
    -1375,
    808), (1292, 2200,
    -5281)), 3, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0372 : BasePool := (.leaf ⟨((3815, -2420, 3740), (-308,
    4769,
    3400), (-4444, -2408,
    2975)), 3, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0373 : BasePool := (.node gPool2p6_pool6Part0371
    gPool2p6_pool6Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0374 : BasePool := (.leaf ⟨((-1025, 5456, -1892), (1760,
    -1535, -5380), (-5500,
    -1508, -1369)), 3, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0375 : BasePool := (.leaf ⟨((-2975, 476, 5032), (-740,
    5735,
    -980), (-5000, -1132,
    -2849)), 3, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0376 : BasePool := (.node gPool2p6_pool6Part0374
    gPool2p6_pool6Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0377 : BasePool := (.node gPool2p6_pool6Part0373
    gPool2p6_pool6Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0378 : BasePool := (.node gPool2p6_pool6Part0370
    gPool2p6_pool6Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0379 : BasePool := (.node gPool2p6_pool6Part0363
    gPool2p6_pool6Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0380 : BasePool := (.node gPool2p6_pool6Part0348
    gPool2p6_pool6Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0381 : BasePool := (.node gPool2p6_pool6Part0317
    gPool2p6_pool6Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0382 : BasePool := (.leaf ⟨((935, 340,
    5780), (-5260, 2497, 704), (-2420, -5296, 703)), 3, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0383 : BasePool := (.leaf ⟨((-65, -1312, 5716),
    (-5680, -1409, -388), (1460, -5540, -1255)), 3, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0384 : BasePool := (.node gPool2p6_pool6Part0382
    gPool2p6_pool6Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0385 : BasePool := (.leaf ⟨((-5015, -544,
    2992), (-3040, 745, -4960), (80, -5792, -919)), 3, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0386 : BasePool := (.leaf ⟨((425, 1768, 5576),
    (5800, 599, -632), (-760, 5560, -1705)), 3, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0387 : BasePool := (.node gPool2p6_pool6Part0385
    gPool2p6_pool6Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0388 : BasePool := (.node gPool2p6_pool6Part0384
    gPool2p6_pool6Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0389 : BasePool := (.leaf ⟨((833, 5644,
    1360), (-5356, 217, 2380), (2240, -1580, 5185)), 4, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0390 : BasePool := (.leaf ⟨((-1063, -5684, -980),
    (-5684, 863, 1160), (-980, 1160, -5665)), 4, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0391 : BasePool := (.node gPool2p6_pool6Part0389
    gPool2p6_pool6Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0392 : BasePool := (.leaf ⟨((-665, -5620, -1540),
    (908, -1631, 5560), (-5756, 392, 1055)), 4, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0393 : BasePool := (.leaf ⟨((-5287, 1900, 1684), (-340,
    -4385, 3880), (2516, 3400, 4063)), 4, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0394 : BasePool := (.node gPool2p6_pool6Part0392
    gPool2p6_pool6Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0395 : BasePool := (.node gPool2p6_pool6Part0391
    gPool2p6_pool6Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0396 : BasePool := (.node gPool2p6_pool6Part0388
    gPool2p6_pool6Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0397 : BasePool := (.leaf ⟨((-4553,
    2720, 2504), (3040, 5015, 80), (-2104, 1360, -5303)), 4, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0398 : BasePool := (.leaf ⟨((1151, 5380,
    2032), (-4132, 2215, -3524), (-4000, -740, 4225)), 4, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0399 : BasePool := (.node gPool2p6_pool6Part0397
    gPool2p6_pool6Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0400 : BasePool := (.leaf ⟨((2999,
    -3560, 3568), (-1768, 3145, 4624), (-4720, -3440, 535)), 4, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0401 : BasePool := (.leaf ⟨((2839, 5120,
    -352), (-4352, 2615, 2936), (2720, -1160, 5065)), 4, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0402 : BasePool := (.node gPool2p6_pool6Part0400
    gPool2p6_pool6Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0403 : BasePool := (.node gPool2p6_pool6Part0399
    gPool2p6_pool6Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0404 : BasePool := (.leaf ⟨((-385, -5600, -1700), (5840,
    -257,
    -476), (380, -1724, 5593)), 4, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0405 : BasePool := (.leaf ⟨((2615,
    5248, 136), (320, -311, 5848), (5240, -2600, -425)), 4, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0406 : BasePool := (.node gPool2p6_pool6Part0404
    gPool2p6_pool6Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0407 : BasePool := (.leaf ⟨((1705,
    3992, 3944), (-2840, 4169, -2992), (-4840, -1040, 3145)), 4, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0408 : BasePool := (.leaf ⟨((-5185, 2380,
    1360), (1580, 217, 5644), (2240, 5356, -833)), 4, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0409 : BasePool := (.node gPool2p6_pool6Part0407
    gPool2p6_pool6Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0410 : BasePool := (.node gPool2p6_pool6Part0406
    gPool2p6_pool6Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0411 : BasePool := (.node gPool2p6_pool6Part0403
    gPool2p6_pool6Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0412 : BasePool := (.node gPool2p6_pool6Part0396
    gPool2p6_pool6Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0413 : BasePool := (.leaf ⟨((-665, -5620, -1540), (-5780,
    833,
    -544), (740, 1456, -5633)), 4, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0414 : BasePool := (.leaf ⟨((345, 4140, -4140), (4140,
    -3105,
    -2760), (-4140, -2760, -3105)), 0, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0415 : BasePool := (.node gPool2p6_pool6Part0413
    gPool2p6_pool6Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0416 : BasePool := (.leaf ⟨((-3519, 0, -4692), (-2208,
    -5175,
    1656), (-4140, 2760, 3105)), 0, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0417 : BasePool := (.leaf ⟨((-3213, 1734, 4590), (3366,
    -3213,
    3570), (3570, 4590, 765)), 0, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0418 : BasePool := (.node gPool2p6_pool6Part0416
    gPool2p6_pool6Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0419 : BasePool := (.node gPool2p6_pool6Part0415
    gPool2p6_pool6Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0420 : BasePool := (.leaf ⟨((4995, 990, 2910), (-1290,
    5715,
    270), (-2790, -870, 5085)), 0, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0421 : BasePool := (.leaf ⟨((-4531, -1150, 3542), (-1610,
    5635, -230), (-3358, -1150, -4669)), 1, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0422 : BasePool := (.node gPool2p6_pool6Part0420
    gPool2p6_pool6Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0423 : BasePool := (.leaf ⟨((-2975, -1700, -4760), (476,
    -5593, 1700), (-5032, 476, 2975)), 1, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0424 : BasePool := (.leaf ⟨((-3145, 3944, -2992), (4760,
    3383,
    -544), (1360, -2720, -5015)), 1, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0425 : BasePool := (.node gPool2p6_pool6Part0423
    gPool2p6_pool6Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0426 : BasePool := (.node gPool2p6_pool6Part0422
    gPool2p6_pool6Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0427 : BasePool := (.node gPool2p6_pool6Part0419
    gPool2p6_pool6Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0428 : BasePool := (.leaf ⟨((-4131, 3570, 2142), (-2142,
    765,
    -5406), (-3570, -4590, 765)), 0, 2,
    0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0429 : BasePool := (.leaf ⟨((-1683, -306, 5610), (5406,
    -1683,
    1530), (1530, 5610, 765)), 0, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0430 : BasePool := (.node gPool2p6_pool6Part0428
    gPool2p6_pool6Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0431 : BasePool := (.leaf ⟨((-765, -5610, 1530), (990,
    1395,
    5610), (-5730, 990, 765)), 0, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0432 : BasePool := (.leaf ⟨((3565, 4370, -1610), (1610,
    -3059,
    -4738), (-4370, 2438, -3059)), 3, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0433 : BasePool := (.node gPool2p6_pool6Part0431
    gPool2p6_pool6Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0434 : BasePool := (.node gPool2p6_pool6Part0430
    gPool2p6_pool6Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0435 : BasePool := (.leaf ⟨((-2975, -3740, 3400), (-2788,
    4505, 2516), (-4216, -340, -4063)), 1, 2,
    0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0436 : BasePool := (.leaf ⟨((4865, 2480, 2140), (1360,
    -5015,
    2720), (2980, -1760, -4735)), 2, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0437 : BasePool := (.node gPool2p6_pool6Part0435
    gPool2p6_pool6Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0438 : BasePool := (.leaf ⟨((-2585, 3580, 3860), (4340,
    -985,
    3820), (2980, 4540, -2215)), 2, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0439 : BasePool := (.leaf ⟨((5805, 210, -810), (-654,
    -2403,
    -5310), (-522, 5346, -2355)), 0, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0440 : BasePool := (.node gPool2p6_pool6Part0438
    gPool2p6_pool6Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0441 : BasePool := (.node gPool2p6_pool6Part0437
    gPool2p6_pool6Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0442 : BasePool := (.node gPool2p6_pool6Part0434
    gPool2p6_pool6Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0443 : BasePool := (.node gPool2p6_pool6Part0427
    gPool2p6_pool6Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0444 : BasePool := (.node gPool2p6_pool6Part0412
    gPool2p6_pool6Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0445 : BasePool := (.leaf ⟨((-425, -4760, 3400), (-3400,
    2975,
    3740), (-4760,
    -1700, -2975)), 1, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0446 : BasePool := (.leaf ⟨((-5185, -1360, 2380), (-2720,
    1921, -4828), (340,
    -5372, -2329)), 2, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0447 : BasePool := (.node gPool2p6_pool6Part0445
    gPool2p6_pool6Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0448 : BasePool := (.leaf ⟨((3553, -4420, -1496), (3196,
    935,
    4828), (-3400,
    -3740, 2975)), 3, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0449 : BasePool := (.leaf ⟨((-3213, 4590, -1734), (-1566,
    1005, 5562), (4650, 3510,
    675)), 0, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0450 : BasePool := (.node gPool2p6_pool6Part0448
    gPool2p6_pool6Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0451 : BasePool := (.node gPool2p6_pool6Part0447
    gPool2p6_pool6Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0452 : BasePool := (.leaf ⟨((-765, 4590, -3570), (5778,
    1005,
    54), (654,
    -3510, -4653)), 0, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0453 : BasePool := (.leaf ⟨((-3213, 630, 4866), (3366,
    4515,
    1638), (-3570, 3690,
    -2835)), 0, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0454 : BasePool := (.node gPool2p6_pool6Part0452
    gPool2p6_pool6Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0455 : BasePool := (.leaf ⟨((1155, 4662, -3366), (-4410,
    -1485, -3570), (-3690,
    3234, 3213)), 0, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0456 : BasePool := (.leaf ⟨((2879, 4960, -1228), (-5072,
    2945,
    4), (620, 1060, 5735)),
    3, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0457 : BasePool := (.node gPool2p6_pool6Part0455
    gPool2p6_pool6Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0458 : BasePool := (.node gPool2p6_pool6Part0454
    gPool2p6_pool6Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0459 : BasePool := (.node gPool2p6_pool6Part0451
    gPool2p6_pool6Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0460 : BasePool := (.leaf ⟨((3647, 940, 4496), (4340,
    -2585,
    -2980), (1504,
    5180, -2303)), 3, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0461 : BasePool := (.leaf ⟨((-4199, -2380, -3332), (-532,
    -4415, 3824), (-4060,
    3040, 2945)), 3, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0462 : BasePool := (.node gPool2p6_pool6Part0460
    gPool2p6_pool6Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0463 : BasePool := (.leaf ⟨((-1895, 4340, -3460), (-3052,
    2239, 4480),
    (4636, 3248, 1535)), 4, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0464 : BasePool := (.leaf ⟨((3745, -1240, 4340), (-2728,
    3871,
    3460), (-3596,
    -4228, 1895)), 4, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0465 : BasePool := (.node gPool2p6_pool6Part0463
    gPool2p6_pool6Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0466 : BasePool := (.node gPool2p6_pool6Part0462
    gPool2p6_pool6Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0467 : BasePool := (.leaf ⟨((-4865, 1568, 2876), (-2480,
    1601,
    -5068), (-2140, -5420, -665)), 4, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0468 : BasePool := (.leaf ⟨((-4301, -3910, -782), (782,
    -1955,
    5474), (-3910, 3910, 1955)), 3, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0469 : BasePool := (.node gPool2p6_pool6Part0467
    gPool2p6_pool6Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0470 : BasePool := (.leaf ⟨((345, -4140, -4140), (5796,
    -345,
    828), (-828, -4140, 4071)), 0, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0471 : BasePool := (.leaf ⟨((-3565, -2530, -3910), (4370,
    -115, -3910),
    (1610, -5290, 1955)), 1, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0472 : BasePool := (.node gPool2p6_pool6Part0470
    gPool2p6_pool6Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0473 : BasePool := (.node gPool2p6_pool6Part0469
    gPool2p6_pool6Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0474 : BasePool := (.node gPool2p6_pool6Part0466
    gPool2p6_pool6Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0475 : BasePool := (.node gPool2p6_pool6Part0459
    gPool2p6_pool6Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0476 : BasePool := (.leaf ⟨((115, -1150,
    -5750), (1150, -5635, 1150), (-5750, -1150, 115)), 3, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0477 : BasePool := (.leaf ⟨((-2975, -1700,
    -4760), (3740, 2975, -3400), (3400, -4760, -425)), 1, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0478 : BasePool := (.node gPool2p6_pool6Part0476
    gPool2p6_pool6Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0479 : BasePool := (.leaf ⟨((-2975,
    -4760, -1700), (3400, -425, -4760), (3740, -3400, 2975)), 1, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0480 : BasePool := (.leaf ⟨((3427, 3910,
    2714), (-1886, -1955, 5198), (4370, -3910, 115)), 2, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0481 : BasePool := (.node gPool2p6_pool6Part0479
    gPool2p6_pool6Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0482 : BasePool := (.node gPool2p6_pool6Part0478
    gPool2p6_pool6Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0483 : BasePool := (.leaf ⟨((989,
    -5750, -598), (2530, -115, 5290), (-5198, -1150, 2461)), 3, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0484 : BasePool := (.leaf ⟨((-5185, 2380,
    -1360), (-2380, -2465, 4760), (1360, 4760, 3145)), 3, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0485 : BasePool := (.node gPool2p6_pool6Part0483
    gPool2p6_pool6Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0486 : BasePool := (.leaf ⟨((2093, 5474,
    230), (-5290, 1955, 1610), (1426, -782, 5635)), 1, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0487 : BasePool := (.leaf ⟨((2905, 2060, 4660),
    (3740, -4505, -340), (3460, 3140, -3545)), 3, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0488 : BasePool := (.node gPool2p6_pool6Part0486
    gPool2p6_pool6Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0489 : BasePool := (.node gPool2p6_pool6Part0485
    gPool2p6_pool6Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0490 : BasePool := (.node gPool2p6_pool6Part0482
    gPool2p6_pool6Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0491 : BasePool := (.leaf ⟨((765, -5610, 1530), (1530,
    1683,
    5406), (-5610, -306, 1683)), 0, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0492 : BasePool := (.leaf ⟨((-2355,
    2790, 4590), (-5310, -1965, -1530), (810, -4770, 3315)), 0, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0493 : BasePool := (.node gPool2p6_pool6Part0491
    gPool2p6_pool6Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0494 : BasePool := (.leaf ⟨((2403,
    5346, -210), (-5310, 2355, -810), (-654, 522, 5805)), 0, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0495 : BasePool := (.leaf ⟨((3315, -4590,
    1530), (-3330, -819, 4758), (-3510, -3558, -3069)), 0, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0496 : BasePool := (.node gPool2p6_pool6Part0494
    gPool2p6_pool6Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0497 : BasePool := (.node gPool2p6_pool6Part0493
    gPool2p6_pool6Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0498 : BasePool := (.leaf ⟨((1965, 5490, 630), (4410,
    -1155,
    -3690), (-3330, 1710, -4515)), 0, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0499 : BasePool := (.leaf ⟨((2835,
    4230, 2910), (3570, 765, -4590), (-3690, 3990, -2205)), 0, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0500 : BasePool := (.node gPool2p6_pool6Part0498
    gPool2p6_pool6Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0501 : BasePool := (.leaf ⟨((-115,
    4370, -3910), (5750, 851, 782), (1150, -3818, -4301)), 1, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0502 : BasePool := (.leaf ⟨((3383, 3944,
    2720), (-4760, 3145, 1360), (-544, -2992, 5015)), 1, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0503 : BasePool := (.node gPool2p6_pool6Part0501
    gPool2p6_pool6Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0504 : BasePool := (.node gPool2p6_pool6Part0500
    gPool2p6_pool6Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0505 : BasePool := (.node gPool2p6_pool6Part0497
    gPool2p6_pool6Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0506 : BasePool := (.node gPool2p6_pool6Part0490
    gPool2p6_pool6Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0507 : BasePool := (.node gPool2p6_pool6Part0475
    gPool2p6_pool6Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0508 : BasePool := (.node gPool2p6_pool6Part0444
    gPool2p6_pool6Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0509 : BasePool := (.node gPool2p6_pool6Part0381
    gPool2p6_pool6Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6Part0510 : BasePool := (.node gPool2p6_pool6Part0254
    gPool2p6_pool6Part0509)

/-- Generated certificate root. -/
noncomputable def pool6 : BasePool := gPool2p6_pool6Part0510

theorem pool6_ok : poolValid 17 23 dirs17 dirs23 pool6 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
