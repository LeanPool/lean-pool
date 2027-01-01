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
noncomputable abbrev gPool2p6_pool6_part_0000 : BasePool := (.leaf ⟨((-2615, -5240, 320), (-4280,
    2335, 3260), (-3040, 1220, -4865)), 2, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0001 : BasePool := (.leaf ⟨((-415, 1880, -5540), (3640,
    -4265,
    -1720), (-4580, -3560, -865)), 2, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0002 : BasePool := (.node gPool2p6_pool6_part_0000
    gPool2p6_pool6_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0003 : BasePool := (.leaf ⟨((2335, 3260, -4280), (1220,
    -4865, -3040), (-5240, 320, -2615)), 3, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0004 : BasePool := (.leaf ⟨((65, 2860, 5120), (-5420, 1985,
    -1040), (-2240, -4720, 2665)), 3, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0005 : BasePool := (.node gPool2p6_pool6_part_0003
    gPool2p6_pool6_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0006 : BasePool := (.node gPool2p6_pool6_part_0002
    gPool2p6_pool6_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0007 : BasePool := (.leaf ⟨((5695, -340, -1360),
    (940, -3295, 4760), (-1040, -4840, -3145)), 4, 0, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0008 : BasePool := (.leaf ⟨((-5815, -80, 760), (560,
    -4415, 3820), (520, 3860, 4385)), 4, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0009 : BasePool := (.node gPool2p6_pool6_part_0007
    gPool2p6_pool6_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0010 : BasePool := (.leaf ⟨((-2355, -810, -5310), (-522,
    5805, -654), (5346, 210, -2403)), 0, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0011 : BasePool := (.leaf ⟨((1965, 5490, 630), (18, -675,
    5826),
    (5526, -1950, -243)), 0, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0012 : BasePool := (.node gPool2p6_pool6_part_0010
    gPool2p6_pool6_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0013 : BasePool := (.node gPool2p6_pool6_part_0009
    gPool2p6_pool6_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0014 : BasePool := (.node gPool2p6_pool6_part_0006
    gPool2p6_pool6_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0015 : BasePool := (.leaf ⟨((2259, 3138, -4410),
    (4638, 1341, 3330), (2790, -4770, -1965)), 0, 4, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0016 : BasePool := (.leaf ⟨((5379, -2322, -270), (-2322,
    -5229, -1290), (270, 1290, -5715)), 0, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0017 : BasePool := (.node gPool2p6_pool6_part_0015
    gPool2p6_pool6_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0018 : BasePool := (.leaf ⟨((-5715, 1290, 270), (1290,
    5229, 2322), (270, 2322, -5379)), 0, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0019 : BasePool := (.leaf ⟨((4515, -3690, 630), (-3690,
    -4221,
    1722), (-630, -1722, -5571)), 0, 5, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0020 : BasePool := (.node gPool2p6_pool6_part_0018
    gPool2p6_pool6_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0021 : BasePool := (.node gPool2p6_pool6_part_0017
    gPool2p6_pool6_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0022 : BasePool := (.leaf ⟨((-3645, 1614, 4302),
    (210, -5427, 2214), (4590, 1530, 3315)), 0, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0023 : BasePool := (.leaf ⟨((-45, 5514, -1998), (2490,
    1827, 4986), (5310, -810, -2355)), 0, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0024 : BasePool := (.node gPool2p6_pool6_part_0022
    gPool2p6_pool6_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0025 : BasePool := (.leaf ⟨((2355, 1998, 4986), (-5310,
    45, 2490), (810, -5514, 1827)), 0, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0026 : BasePool := (.leaf ⟨((1395, 2574, -5082), (990,
    5043,
    2826),
    (5610, -1530, 765)), 0, 6, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0027 : BasePool := (.node gPool2p6_pool6_part_0025
    gPool2p6_pool6_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0028 : BasePool := (.node gPool2p6_pool6_part_0024
    gPool2p6_pool6_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0029 : BasePool := (.node gPool2p6_pool6_part_0021
    gPool2p6_pool6_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0030 : BasePool := (.node gPool2p6_pool6_part_0014
    gPool2p6_pool6_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0031 : BasePool := (.leaf ⟨((1895, 5540,
    -340), (5372, -1921, -1360), (-1396, 128, -5695)), 1, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0032 : BasePool := (.leaf ⟨((-425, 136, 5848),
    (-5240, -2615, -320), (2600, -5248, 311)), 1, 5, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0033 : BasePool := (.node gPool2p6_pool6_part_0031
    gPool2p6_pool6_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0034 : BasePool := (.leaf ⟨((935, 3740, -4420),
    (-5660, -353, -1496), (-1220, 4504, 3553)), 1, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0035 : BasePool := (.leaf ⟨((865, 1528, -5596), (-1720,
    5471, 1228), (5540, 1460, 1255)), 2, 5, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0036 : BasePool := (.node gPool2p6_pool6_part_0034
    gPool2p6_pool6_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0037 : BasePool := (.node gPool2p6_pool6_part_0033
    gPool2p6_pool6_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0038 : BasePool := (.leaf ⟨((95, -436, 5848),
    (4660, -3545, -340), (3560, 4652, 289)), 2, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0039 : BasePool := (.leaf ⟨((2713, 4316, -2900), (3484,
    -3937, -2600), (-3860, -520, -4385)), 3, 4, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0040 : BasePool := (.node gPool2p6_pool6_part_0038
    gPool2p6_pool6_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0041 : BasePool := (.leaf ⟨((-5015, -2992, 544),
    (-2480, 4631, 2608), (-1760, 2000, -5225)), 3, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0042 : BasePool := (.leaf ⟨((-2327, -2560, 4736), (2560,
    -5065, -1480), (4736, 1480, 3127)), 4, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0043 : BasePool := (.node gPool2p6_pool6_part_0041
    gPool2p6_pool6_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0044 : BasePool := (.node gPool2p6_pool6_part_0040
    gPool2p6_pool6_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0045 : BasePool := (.node gPool2p6_pool6_part_0037
    gPool2p6_pool6_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0046 : BasePool := (.leaf ⟨((-2975,
    476, -5032), (-740, 5735, 980), (5000, 1132, -2849)), 4, 5, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0047 : BasePool := (.leaf ⟨((-4375, 3904,
    -128), (-2240, -2665, -4720), (-3200, -3472, 3479)), 4, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0048 : BasePool := (.node gPool2p6_pool6_part_0046
    gPool2p6_pool6_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0049 : BasePool := (.leaf ⟨((345,
    4140, 4140), (4140, -3105, 2760), (4140, 2760, -3105)), 0, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0050 : BasePool := (.leaf ⟨((-3105, 2760,
    4140), (2760, -3105, 4140), (4140, 4140, 345)), 0, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0051 : BasePool := (.node gPool2p6_pool6_part_0049
    gPool2p6_pool6_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0052 : BasePool := (.node gPool2p6_pool6_part_0048
    gPool2p6_pool6_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0053 : BasePool := (.leaf ⟨((-3315,
    -1530, -4590), (-4590, -765, 3570), (-1530, 5610, -765)), 0, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0054 : BasePool := (.leaf ⟨((-765, 3570,
    4590), (5610, -765, 1530), (1530, 4590, -3315)), 0, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0055 : BasePool := (.node gPool2p6_pool6_part_0053
    gPool2p6_pool6_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0056 : BasePool := (.leaf ⟨((5865, 0, 0),
    (0, 5313, -2484), (0, 2484, 5313)), 0, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0057 : BasePool := (.leaf ⟨((3105, 4968, -276), (-2760,
    1449,
    -4968), (-4140, 2760, 3105)), 0, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0058 : BasePool := (.node gPool2p6_pool6_part_0056
    gPool2p6_pool6_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0059 : BasePool := (.node gPool2p6_pool6_part_0055
    gPool2p6_pool6_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0060 : BasePool := (.node gPool2p6_pool6_part_0052
    gPool2p6_pool6_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0061 : BasePool := (.node gPool2p6_pool6_part_0045
    gPool2p6_pool6_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0062 : BasePool := (.node gPool2p6_pool6_part_0030
    gPool2p6_pool6_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0063 : BasePool := (.leaf ⟨((897, 0, 5796), (0, 5865, 0),
    (-5796, 0, 897)), 0, 2, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0064 : BasePool := (.leaf ⟨((1955, -5290, 1610),
    (-3910, -115, 4370), (-3910, -2530, -3565)), 1, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0065 : BasePool := (.node gPool2p6_pool6_part_0063
    gPool2p6_pool6_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0066 : BasePool := (.leaf ⟨((3519, -4140,
    2208), (4692, 3105, -1656), (0, 2760, 5175)), 0, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0067 : BasePool := (.leaf ⟨((-2975, 4760, 1700),
    (-3400, -425, -4760), (-3740, -3400, 2975)), 4, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0068 : BasePool := (.node gPool2p6_pool6_part_0066
    gPool2p6_pool6_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0069 : BasePool := (.node gPool2p6_pool6_part_0065
    gPool2p6_pool6_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0070 : BasePool := (.leaf ⟨((-5175,
    2760, 0), (1656, 3105, -4692), (-2208, -4140, -3519)), 0, 2, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0071 : BasePool := (.leaf ⟨((3519, 2208,
    4140), (0, 5175, -2760), (-4692, 1656, 3105)), 0, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0072 : BasePool := (.node gPool2p6_pool6_part_0070
    gPool2p6_pool6_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0073 : BasePool := (.leaf ⟨((3213, 3570,
    3366), (-4590, 765, 3570), (1734, -4590, 3213)), 0, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0074 : BasePool := (.leaf ⟨((4275, 3150, -2490),
    (3990, -2925, 3150), (450, -3990, -4275)), 0, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0075 : BasePool := (.node gPool2p6_pool6_part_0073
    gPool2p6_pool6_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0076 : BasePool := (.node gPool2p6_pool6_part_0072
    gPool2p6_pool6_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0077 : BasePool := (.node gPool2p6_pool6_part_0069
    gPool2p6_pool6_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0078 : BasePool := (.leaf ⟨((-1955, 1610, 5290), (-5474,
    -1357, -1610), (782, -5474, 1955)), 3, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0079 : BasePool := (.leaf ⟨((4063, -4216, -340), (-3400,
    -2975, -3740), (2516, 2788, -4505)), 4, 1, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0080 : BasePool := (.node gPool2p6_pool6_part_0078
    gPool2p6_pool6_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0081 : BasePool := (.leaf ⟨((765, -102, 5814), (-1530,
    -5661,
    102), (5610, -1530, -765)), 0, 5, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0082 : BasePool := (.leaf ⟨((-1955, 3910, 3910), (1886,
    -3427,
    4370), (5198, 2714, -115)), 1, 1, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0083 : BasePool := (.node gPool2p6_pool6_part_0081
    gPool2p6_pool6_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0084 : BasePool := (.node gPool2p6_pool6_part_0080
    gPool2p6_pool6_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0085 : BasePool := (.leaf ⟨((-851, 5750, 782), (4370, 115,
    3910), (3818, 1150, -4301)), 4, 2, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0086 : BasePool := (.leaf ⟨((-5185, -340, 2720), (-1972,
    4505,
    -3196), (-1904, -3740, -4097)), 1, 2, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0087 : BasePool := (.node gPool2p6_pool6_part_0085
    gPool2p6_pool6_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0088 : BasePool := (.leaf ⟨((-3145, -4624, -1768), (1360,
    1207, -5576), (4760, -3400, 425)), 1, 6, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0089 : BasePool := (.leaf ⟨((-2975, -3400, -3740), (1496,
    3553, -4420), (4828, -3196, -935)), 3, 1, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0090 : BasePool := (.node gPool2p6_pool6_part_0088
    gPool2p6_pool6_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0091 : BasePool := (.node gPool2p6_pool6_part_0087
    gPool2p6_pool6_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0092 : BasePool := (.node gPool2p6_pool6_part_0084
    gPool2p6_pool6_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0093 : BasePool := (.node gPool2p6_pool6_part_0077
    gPool2p6_pool6_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0094 : BasePool := (.leaf ⟨((289, -340, -5848), (-5780,
    935,
    -340), (952, 5780, -289)), 4,
    2, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0095 : BasePool := (.leaf ⟨((765, 102, -5814), (1530,
    -5661,
    102), (-5610, -1530, -765)), 0, 5, 0,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0096 : BasePool := (.node gPool2p6_pool6_part_0094
    gPool2p6_pool6_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0097 : BasePool := (.leaf ⟨((675, 4650, 3510), (5490, 675,
    -1950), (-1950, 3510, -4275)), 0, 0, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0098 : BasePool := (.leaf ⟨((-4515, 630, 3690), (-3330,
    1965,
    -4410), (-1710, -5490, -1155)), 0, 0, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0099 : BasePool := (.node gPool2p6_pool6_part_0097
    gPool2p6_pool6_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0100 : BasePool := (.node gPool2p6_pool6_part_0096
    gPool2p6_pool6_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0101 : BasePool := (.leaf ⟨((1357, 1610, 5474), (5474,
    -1955,
    -782), (1610, 5290, -1955)),
    4, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0102 : BasePool := (.leaf ⟨((-2205, -4590, -2910), (3990,
    765,
    -4230), (3690, -3570, 2835)), 0, 0,
    2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0103 : BasePool := (.node gPool2p6_pool6_part_0101
    gPool2p6_pool6_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0104 : BasePool := (.leaf ⟨((1965, -3330, -4410), (630,
    -4515,
    3690), (-5490, -1710, -1155)), 0,
    0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0105 : BasePool := (.leaf ⟨((765, 4230, 3990), (-3570,
    -2835,
    3690), (4590, -2910, 2205)), 0, 0, 17,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0106 : BasePool := (.node gPool2p6_pool6_part_0104
    gPool2p6_pool6_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0107 : BasePool := (.node gPool2p6_pool6_part_0103
    gPool2p6_pool6_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0108 : BasePool := (.node gPool2p6_pool6_part_0100
    gPool2p6_pool6_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0109 : BasePool := (.leaf ⟨((989, -5198, -2530), (-598,
    2461,
    -5290), (5750, 1150,
    -115)), 3, 1, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0110 : BasePool := (.leaf ⟨((989, 2530, -5198), (-5750,
    -115,
    -1150), (-598, 5290, 2461)),
    4, 2, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0111 : BasePool := (.node gPool2p6_pool6_part_0109
    gPool2p6_pool6_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0112 : BasePool := (.leaf ⟨((3383, -2720, 3944), (-544,
    -5015,
    -2992), (4760, 1360,
    -3145)), 3, 2, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0113 : BasePool := (.leaf ⟨((-5085, 2490, 1530), (-1710,
    -45,
    -5610), (-2370, -5310, 765)),
    0, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0114 : BasePool := (.node gPool2p6_pool6_part_0112
    gPool2p6_pool6_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0115 : BasePool := (.node gPool2p6_pool6_part_0111
    gPool2p6_pool6_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0116 : BasePool := (.leaf ⟨((5715, -990, -870), (1290,
    4995,
    2790), (270, -2910,
    5085)), 0, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0117 : BasePool := (.leaf ⟨((5085, 870, -2790), (-270,
    5715,
    1290), (2910, -990, 4995)),
    0, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0118 : BasePool := (.node gPool2p6_pool6_part_0116
    gPool2p6_pool6_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0119 : BasePool := (.leaf ⟨((-1955, -3910, -3910), (-4462,
    3565, -1334), (3266, 2530,
    -4163)), 4, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0120 : BasePool := (.leaf ⟨((115, 5750, -1150), (-2530,
    -989,
    -5198), (-5290, 598, 2461)),
    4, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0121 : BasePool := (.node gPool2p6_pool6_part_0119
    gPool2p6_pool6_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0122 : BasePool := (.node gPool2p6_pool6_part_0118
    gPool2p6_pool6_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0123 : BasePool := (.node gPool2p6_pool6_part_0115
    gPool2p6_pool6_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0124 : BasePool := (.node gPool2p6_pool6_part_0108
    gPool2p6_pool6_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0125 : BasePool := (.node gPool2p6_pool6_part_0093
    gPool2p6_pool6_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0126 : BasePool := (.node gPool2p6_pool6_part_0062
    gPool2p6_pool6_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0127 : BasePool := (.leaf ⟨((5695, 340, -1360),
    (884, -5287, 2380), (-1088, -2516, -5185)), 2, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0128 : BasePool := (.leaf ⟨((2023, -5236, 1700), (2380,
    2465, 4760), (-4964, -952, 2975)), 4, 1, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0129 : BasePool := (.node gPool2p6_pool6_part_0127
    gPool2p6_pool6_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0130 : BasePool := (.leaf ⟨((-4199, -2380, 3332), (2380,
    2465, 4760), (-3332, 4760, -799)), 4, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0131 : BasePool := (.leaf ⟨((-2465, 4760, 2380), (-3080,
    -3415,
    3640), (4340, 280, 3935)), 3, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0132 : BasePool := (.node gPool2p6_pool6_part_0130
    gPool2p6_pool6_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0133 : BasePool := (.node gPool2p6_pool6_part_0129
    gPool2p6_pool6_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0134 : BasePool := (.leaf ⟨((4415, -560, -3820), (80,
    5815, -760), (3860, 520, 4385)), 3, 0, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0135 : BasePool := (.leaf ⟨((-2061, 102, 5490), (-1398,
    5661,
    -630), (-5310, -1530, -1965)), 0, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0136 : BasePool := (.node gPool2p6_pool6_part_0134
    gPool2p6_pool6_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0137 : BasePool := (.leaf ⟨((-4275, 1950, 3510), (-3510,
    675, -4650), (-1950, -5490, 675)), 0, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0138 : BasePool := (.leaf ⟨((765, 1290, 5670), (4590,
    -3645,
    210), (3570, 4410, -1485)), 0, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0139 : BasePool := (.node gPool2p6_pool6_part_0137
    gPool2p6_pool6_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0140 : BasePool := (.node gPool2p6_pool6_part_0136
    gPool2p6_pool6_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0141 : BasePool := (.node gPool2p6_pool6_part_0133
    gPool2p6_pool6_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0142 : BasePool := (.leaf ⟨((2023, 5236,
    1700), (-2380, 2465, -4760), (-4964, 952, 2975)), 2, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0143 : BasePool := (.leaf ⟨((1055, 3260, 4760),
    (4540, -3455, 1360), (3560, 3440, -3145)), 1, 0, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0144 : BasePool := (.node gPool2p6_pool6_part_0142
    gPool2p6_pool6_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0145 : BasePool := (.leaf ⟨((1535, 1760, 5380),
    (-4480, 3785, 40), (-3460, -4120, 2335)), 2, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0146 : BasePool := (.leaf ⟨((-5015, 3040, 80), (2720,
    4415, 2740), (1360, 2380, -5185)), 2, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0147 : BasePool := (.node gPool2p6_pool6_part_0145
    gPool2p6_pool6_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0148 : BasePool := (.node gPool2p6_pool6_part_0144
    gPool2p6_pool6_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0149 : BasePool := (.leaf ⟨((2465, -140, 5320),
    (-2380, 5215, 1240), (-4760, -2680, 2135)), 4, 0, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0150 : BasePool := (.leaf ⟨((765, -1530, 5610), (-2646,
    4947, 1710), (-5178, -2754, -45)), 0, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0151 : BasePool := (.node gPool2p6_pool6_part_0149
    gPool2p6_pool6_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0152 : BasePool := (.leaf ⟨((-45, -1710, -5610), (-2754,
    -4947, 1530), (-5178, 2646, -765)), 0, 1, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0153 : BasePool := (.leaf ⟨((4995, -1290, -2790), (-1734,
    3213,
    -4590), (2538, 4734, 2355)), 0, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0154 : BasePool := (.node gPool2p6_pool6_part_0152
    gPool2p6_pool6_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0155 : BasePool := (.node gPool2p6_pool6_part_0151
    gPool2p6_pool6_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0156 : BasePool := (.node gPool2p6_pool6_part_0148
    gPool2p6_pool6_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0157 : BasePool := (.node gPool2p6_pool6_part_0141
    gPool2p6_pool6_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0158 : BasePool := (.leaf ⟨((-3987,
    1950, 3834), (3666, 4275, 1638), (-2250, 3510, -4125)), 0, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0159 : BasePool := (.leaf ⟨((1005, 3510,
    4590), (-4590, 3315, -1530), (-3510, -3330, 3315)), 0, 0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0160 : BasePool := (.node gPool2p6_pool6_part_0158
    gPool2p6_pool6_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0161 : BasePool := (.leaf ⟨((-5805,
    810, 210), (-210, -2835, 5130), (810, 5070, 2835)), 0, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0162 : BasePool := (.leaf ⟨((-2835, -210,
    5130), (810, -5805, 210), (5070, 810, 2835)), 0, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0163 : BasePool := (.node gPool2p6_pool6_part_0161
    gPool2p6_pool6_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0164 : BasePool := (.node gPool2p6_pool6_part_0160
    gPool2p6_pool6_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0165 : BasePool := (.leaf ⟨((765,
    5670, 1290), (-3570, 1485, -4410), (-4590, -210, 3645)), 0, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0166 : BasePool := (.leaf ⟨((2839, -4352,
    -2720), (4352, 3689, -1360), (2720, -1360, 5015)), 1, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0167 : BasePool := (.node gPool2p6_pool6_part_0165
    gPool2p6_pool6_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0168 : BasePool := (.leaf ⟨((-4135,
    1820, 3740), (2860, -2585, 4420), (3020, 4940, 935)), 1, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0169 : BasePool := (.leaf ⟨((-1825, 5240,
    -1900), (4760, 425, -3400), (-2900, -2600, -4385)), 1, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0170 : BasePool := (.node gPool2p6_pool6_part_0168
    gPool2p6_pool6_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0171 : BasePool := (.node gPool2p6_pool6_part_0167
    gPool2p6_pool6_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0172 : BasePool := (.node gPool2p6_pool6_part_0164
    gPool2p6_pool6_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0173 : BasePool := (.leaf ⟨((4865, -2800, -1700), (-2800,
    -1975, -4760), (1700, 4760, -2975)), 2, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0174 : BasePool := (.leaf ⟨((-985, -3820, -4340), (-4540,
    -2215, 2980), (-3580, 3860, -2585)), 2, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0175 : BasePool := (.node gPool2p6_pool6_part_0173
    gPool2p6_pool6_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0176 : BasePool := (.leaf ⟨((-3785, -4120, -1760), (40,
    -2335,
    5380), (-4480, 3460, 1535)), 3, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0177 : BasePool := (.leaf ⟨((-4735, 2980, 1760), (2140,
    4865,
    -2480), (-2720, -1360, -5015)), 3, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0178 : BasePool := (.node gPool2p6_pool6_part_0176
    gPool2p6_pool6_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0179 : BasePool := (.node gPool2p6_pool6_part_0175
    gPool2p6_pool6_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0180 : BasePool := (.leaf ⟨((425, -2600, -5240), (-3400,
    -4385, 1900), (-4760, 2900, -1825)), 4, 0,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0181 : BasePool := (.leaf ⟨((4029, -3978, -1530), (522,
    -1629,
    5610), (-4230, -3990, -765)), 0, 1, 1,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0182 : BasePool := (.node gPool2p6_pool6_part_0180
    gPool2p6_pool6_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0183 : BasePool := (.leaf ⟨((1683, -5406, -1530), (-2370,
    765,
    -5310), (5094, 2142, -1965)), 0, 1, 2,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0184 : BasePool := (.leaf ⟨((-2355, -2790, -4590), (-3834,
    -2637, 3570), (-3762, 4434, -765)), 0, 1, 4,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0185 : BasePool := (.node gPool2p6_pool6_part_0183
    gPool2p6_pool6_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0186 : BasePool := (.node gPool2p6_pool6_part_0182
    gPool2p6_pool6_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0187 : BasePool := (.node gPool2p6_pool6_part_0179
    gPool2p6_pool6_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0188 : BasePool := (.node gPool2p6_pool6_part_0172
    gPool2p6_pool6_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0189 : BasePool := (.node gPool2p6_pool6_part_0157
    gPool2p6_pool6_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0190 : BasePool := (.leaf ⟨((1683, -5406, -1530), (-2910,
    -2205,
    4590), (-4806, -558, -3315)), 0, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0191 : BasePool := (.leaf ⟨((-2925, -3150, -3990), (4914,
    -573,
    -3150), (1302, -4914, 2925)), 0, 1, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0192 : BasePool := (.node gPool2p6_pool6_part_0190
    gPool2p6_pool6_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0193 : BasePool := (.leaf ⟨((-4461, 3402, -1710), (3798,
    3789, -2370), (-270, -2910, -5085)), 0, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0194 : BasePool := (.leaf ⟨((3843, -3990, -1926), (-426,
    2205,
    -5418), (4410, 3690, 1155)), 0, 2, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0195 : BasePool := (.node gPool2p6_pool6_part_0193
    gPool2p6_pool6_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0196 : BasePool := (.node gPool2p6_pool6_part_0192
    gPool2p6_pool6_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0197 : BasePool := (.leaf ⟨((669, -990, 5742), (-990,
    -5715, -870), (5742, -870, -819)), 0, 2, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0198 : BasePool := (.leaf ⟨((2397, -4590, -2754), (-2754,
    -3645,
    3678), (-4590, -210, -3645)), 0, 2, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0199 : BasePool := (.node gPool2p6_pool6_part_0197
    gPool2p6_pool6_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0200 : BasePool := (.leaf ⟨((-2835, 210, 5130), (-4542,
    -2835, -2394), (2394, -5130, 1533)), 0, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0201 : BasePool := (.leaf ⟨((2403, -2250, -4854), (2646,
    -4125, 3222), (-4650, -3510, -675)), 0, 3, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0202 : BasePool := (.node gPool2p6_pool6_part_0200
    gPool2p6_pool6_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0203 : BasePool := (.node gPool2p6_pool6_part_0199
    gPool2p6_pool6_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0204 : BasePool := (.node gPool2p6_pool6_part_0196
    gPool2p6_pool6_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0205 : BasePool := (.leaf ⟨((-2205,
    -2910, 4590), (-5406, 1683, -1530), (-558, -4806, -3315)), 0, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0206 : BasePool := (.leaf ⟨((3411, 1302,
    -4590), (102, -5661, -1530), (-4770, 810, -3315)), 0, 4, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0207 : BasePool := (.node gPool2p6_pool6_part_0205
    gPool2p6_pool6_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0208 : BasePool := (.leaf ⟨((-2925, 3150,
    3990), (-4914, -573, -3150), (-1302, -4914, 2925)), 0, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0209 : BasePool := (.leaf ⟨((3213, -4734,
    1290), (-4590, -2355, 2790), (-1734, -2538, -4995)), 0, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0210 : BasePool := (.node gPool2p6_pool6_part_0208
    gPool2p6_pool6_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0211 : BasePool := (.node gPool2p6_pool6_part_0207
    gPool2p6_pool6_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0212 : BasePool := (.leaf ⟨((-765, 2370, 5310), (3570,
    4419,
    -1458), (-4590, 3042, -2019)), 0, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0213 : BasePool := (.leaf ⟨((-2835, -2394, 4542), (5130,
    -1533, 2394), (210, 5130, 2835)), 0, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0214 : BasePool := (.node gPool2p6_pool6_part_0212
    gPool2p6_pool6_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0215 : BasePool := (.leaf ⟨((3315, 3978, -2754), (3510,
    -4275,
    -1950), (-3330, -546, -4797)), 0, 6, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0216 : BasePool := (.leaf ⟨((5085, -870, -2790), (-2490,
    -4221, -3222), (-1530, 3978, -4029)), 0, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0217 : BasePool := (.node gPool2p6_pool6_part_0215
    gPool2p6_pool6_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0218 : BasePool := (.node gPool2p6_pool6_part_0214
    gPool2p6_pool6_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0219 : BasePool := (.node gPool2p6_pool6_part_0211
    gPool2p6_pool6_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0220 : BasePool := (.node gPool2p6_pool6_part_0204
    gPool2p6_pool6_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0221 : BasePool := (.leaf ⟨((-3315, -4590, -1530), (3510,
    -1005, -4590), (3330, -3510,
    3315)), 0, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0222 : BasePool := (.leaf ⟨((-935, -4420, -3740), (-3196,
    3553, -3400), (4828, 1496,
    -2975)), 3, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0223 : BasePool := (.node gPool2p6_pool6_part_0221
    gPool2p6_pool6_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0224 : BasePool := (.leaf ⟨((-5815, 80, -760), (-560,
    -4415,
    3820), (-520, 3860,
    4385)), 1, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0225 : BasePool := (.leaf ⟨((2135, 4760, 2680), (-5320,
    2465,
    -140), (-1240, -2380, 5215)),
    2, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0226 : BasePool := (.node gPool2p6_pool6_part_0224
    gPool2p6_pool6_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0227 : BasePool := (.node gPool2p6_pool6_part_0223
    gPool2p6_pool6_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0228 : BasePool := (.leaf ⟨((415, -5660, -1480), (-1820,
    -1535, 5360), (-5560, 80,
    -1865)), 2, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0229 : BasePool := (.leaf ⟨((-2945, 4060, -3040), (1060,
    -2945, -4960), (-4960, -3040,
    745)), 2, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0230 : BasePool := (.node gPool2p6_pool6_part_0228
    gPool2p6_pool6_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0231 : BasePool := (.leaf ⟨((-3425, 760, 4700), (-4760,
    -425,
    -3400), (-100, -5800,
    865)), 2, 0, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0232 : BasePool := (.leaf ⟨((-3145, 1040, 4840), (1360,
    5695,
    -340), (-4760, 940, -3295)),
    2, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0233 : BasePool := (.node gPool2p6_pool6_part_0231
    gPool2p6_pool6_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0234 : BasePool := (.node gPool2p6_pool6_part_0230
    gPool2p6_pool6_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0235 : BasePool := (.node gPool2p6_pool6_part_0227
    gPool2p6_pool6_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0236 : BasePool := (.leaf ⟨((-3175, 2740, 4100), (-3260,
    -4825, 700),
    (3700, -1900, 4135)), 3, 0, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0237 : BasePool := (.leaf ⟨((5185, -340, -2720), (-980,
    -5665,
    -1160), (-2560,
    1480, -5065)), 3, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0238 : BasePool := (.node gPool2p6_pool6_part_0236
    gPool2p6_pool6_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0239 : BasePool := (.leaf ⟨((-3935, 4340, 280), (2380,
    2465,
    -4760), (-3640,
    -3080, -3415)), 3, 0, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0240 : BasePool := (.leaf ⟨((-3145, -3440, 3560), (-1360,
    -3455, -4540), (4760,
    -3260, 1055)), 3, 0, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0241 : BasePool := (.node gPool2p6_pool6_part_0239
    gPool2p6_pool6_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0242 : BasePool := (.node gPool2p6_pool6_part_0238
    gPool2p6_pool6_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0243 : BasePool := (.leaf ⟨((2905, 3740, -3460), (-2060,
    4505,
    3140), (4660, -340, 3545)), 4, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0244 : BasePool := (.leaf ⟨((-665, -1540, -5620), (-4180,
    -3815, 1540),
    (-4060, 4180, -665)), 4, 0, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0245 : BasePool := (.node gPool2p6_pool6_part_0243
    gPool2p6_pool6_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0246 : BasePool := (.leaf ⟨((-5815, -560, 520), (80, -4415,
    -3860),
    (760, -3820, 4385)), 4, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0247 : BasePool := (.leaf ⟨((-45, 2490, 5310), (5514, 1827,
    -810), (-1998,
    4986, -2355)), 0, 1, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0248 : BasePool := (.node gPool2p6_pool6_part_0246
    gPool2p6_pool6_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0249 : BasePool := (.node gPool2p6_pool6_part_0245
    gPool2p6_pool6_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0250 : BasePool := (.node gPool2p6_pool6_part_0242
    gPool2p6_pool6_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0251 : BasePool := (.node gPool2p6_pool6_part_0235
    gPool2p6_pool6_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0252 : BasePool := (.node gPool2p6_pool6_part_0220
    gPool2p6_pool6_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0253 : BasePool := (.node gPool2p6_pool6_part_0189
    gPool2p6_pool6_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0254 : BasePool := (.node gPool2p6_pool6_part_0126
    gPool2p6_pool6_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0255 : BasePool := (.leaf ⟨((3747, -954, -4410), (-2790,
    -4995, -1290), (-3546, 2922, -3645)), 0, 1, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0256 : BasePool := (.leaf ⟨((-333, 2250, 5406), (-1206,
    -5325,
    2142), (5730, -990, 765)), 0, 2, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0257 : BasePool := (.node gPool2p6_pool6_part_0255
    gPool2p6_pool6_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0258 : BasePool := (.leaf ⟨((2835, -3690, -3570), (1638,
    4515,
    -3366), (4866, 630, 3213)), 0, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0259 : BasePool := (.leaf ⟨((4131,
    -3570, -2142), (210, -2835, 5130), (-4158, -3690, -1869)), 0, 2, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0260 : BasePool := (.node gPool2p6_pool6_part_0258
    gPool2p6_pool6_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0261 : BasePool := (.node gPool2p6_pool6_part_0257
    gPool2p6_pool6_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0262 : BasePool := (.leaf ⟨((-1437, 5310, 2034), (4734,
    -45,
    3462), (3150, 2490, -4275)), 0, 2, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0263 : BasePool := (.leaf ⟨((1155, 4410, 3690), (4662,
    1485,
    -3234), (-3366, 3570, -3213)), 0, 2, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0264 : BasePool := (.node gPool2p6_pool6_part_0262
    gPool2p6_pool6_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0265 : BasePool := (.leaf ⟨((2403, -5310, 654), (-5346,
    -2355,
    522), (-210, -810, -5805)), 0, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0266 : BasePool := (.leaf ⟨((-3315, 4590, 1530), (-4302,
    -3645, 1614), (2214, -210, 5427)), 0, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0267 : BasePool := (.node gPool2p6_pool6_part_0265
    gPool2p6_pool6_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0268 : BasePool := (.node gPool2p6_pool6_part_0264
    gPool2p6_pool6_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0269 : BasePool := (.node gPool2p6_pool6_part_0261
    gPool2p6_pool6_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0270 : BasePool := (.leaf ⟨((45, -2490, 5310), (-3462,
    4275,
    2034), (-4734, -3150, -1437)), 0, 2,
    16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0271 : BasePool := (.leaf ⟨((2733, 990, -5094), (3006,
    -4995,
    642), (-4230, -2910, -2835)), 0, 3, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0272 : BasePool := (.node gPool2p6_pool6_part_0270
    gPool2p6_pool6_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0273 : BasePool := (.leaf ⟨((1965, 2790, -4770), (1962,
    -5085,
    -2166), (-5166, -870, -2637)), 0, 3,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0274 : BasePool := (.leaf ⟨((-3651, 810, 4518), (4230,
    2835,
    2910), (-1782, 5070, -2349)), 0, 3, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0275 : BasePool := (.node gPool2p6_pool6_part_0273
    gPool2p6_pool6_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0276 : BasePool := (.node gPool2p6_pool6_part_0272
    gPool2p6_pool6_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0277 : BasePool := (.leaf ⟨((1683, 5406, -1530), (2910,
    -2205,
    -4590), (-4806, 558, -3315)),
    0, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0278 : BasePool := (.leaf ⟨((2355, 810, -5310), (4986,
    1827,
    2490), (1998, -5514, 45)), 0, 4, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0279 : BasePool := (.node gPool2p6_pool6_part_0277
    gPool2p6_pool6_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0280 : BasePool := (.leaf ⟨((-4275, 3150, 2490), (-2034,
    1437,
    -5310), (-3462, -4734, 45)), 0, 4,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0281 : BasePool := (.leaf ⟨((-1341, 4638, 3330), (3138,
    -2259,
    4410), (4770, 2790, -1965)), 0, 4, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0282 : BasePool := (.node gPool2p6_pool6_part_0280
    gPool2p6_pool6_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0283 : BasePool := (.node gPool2p6_pool6_part_0279
    gPool2p6_pool6_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0284 : BasePool := (.node gPool2p6_pool6_part_0276
    gPool2p6_pool6_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0285 : BasePool := (.node gPool2p6_pool6_part_0269
    gPool2p6_pool6_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0286 : BasePool := (.leaf ⟨((1485, 4662, -3234), (4410,
    1155,
    3690), (3570,
    -3366, -3213)), 0, 5, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0287 : BasePool := (.leaf ⟨((-1965, -18, 5526), (-5490,
    675,
    -1950), (-630, -5826,
    -243)), 0, 5, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0288 : BasePool := (.node gPool2p6_pool6_part_0286
    gPool2p6_pool6_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0289 : BasePool := (.leaf ⟨((3645, 2922, 3546), (-1290,
    4995,
    -2790), (-4410, 954,
    3747)), 0, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0290 : BasePool := (.leaf ⟨((-765, 4230, 3990), (1530,
    4029,
    -3978), (-5610, 522, -1629)),
    0, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0291 : BasePool := (.node gPool2p6_pool6_part_0289
    gPool2p6_pool6_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0292 : BasePool := (.node gPool2p6_pool6_part_0288
    gPool2p6_pool6_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0293 : BasePool := (.leaf ⟨((4515, -1638, -3366), (3690,
    2835,
    3570), (630, -4866,
    3213)), 0, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0294 : BasePool := (.leaf ⟨((1395, 5082, 2574), (5610,
    -765,
    -1530), (-990, 2826, -5043)),
    0, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0295 : BasePool := (.node gPool2p6_pool6_part_0293
    gPool2p6_pool6_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0296 : BasePool := (.leaf ⟨((-1005, 54, 5778), (-3510,
    4653,
    -654), (-4590, -3570, -765)),
    0, 6, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0297 : BasePool := (.leaf ⟨((-765, -3990, -4230), (5610,
    -1629, 522), (-1530, -3978, 4029)), 0, 6,
    18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0298 : BasePool := (.node gPool2p6_pool6_part_0296
    gPool2p6_pool6_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0299 : BasePool := (.node gPool2p6_pool6_part_0295
    gPool2p6_pool6_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0300 : BasePool := (.node gPool2p6_pool6_part_0292
    gPool2p6_pool6_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0301 : BasePool := (.leaf ⟨((1559, -5488, -1360), (-2800,
    -1975, 4760), (-4912,
    -616, -3145)), 1, 1, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0302 : BasePool := (.leaf ⟨((-2273, -2564, -4760), (964,
    -5273, 2380), (-5320, 140,
    2465)), 1, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0303 : BasePool := (.node gPool2p6_pool6_part_0301
    gPool2p6_pool6_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0304 : BasePool := (.leaf ⟨((-5119, -892, 2720), (-1180,
    5735,
    -340), (-2608, -844,
    -5185)), 1, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0305 : BasePool := (.leaf ⟨((599, 632, -5800), (5560, 1705,
    760), (1768, -5576, -425)), 1,
    1, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0306 : BasePool := (.node gPool2p6_pool6_part_0304
    gPool2p6_pool6_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0307 : BasePool := (.node gPool2p6_pool6_part_0303
    gPool2p6_pool6_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0308 : BasePool := (.leaf ⟨((-1433, 5380, -1844), (-5660,
    -1535, -80), (-556, 1760,
    5567)), 1, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0309 : BasePool := (.leaf ⟨((-985, -4540, -3580), (5764,
    -1055, -248), (-452, -3560, 4639)),
    1, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0310 : BasePool := (.node gPool2p6_pool6_part_0308
    gPool2p6_pool6_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0311 : BasePool := (.leaf ⟨((2777, -3460, 3836), (-4900,
    -385,
    3200), (-1636, -4720,
    -3073)), 1, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0312 : BasePool := (.leaf ⟨((-3295, -4840, -340), (3608,
    -2719, 3740), (-3244, 1892,
    4505)), 1, 4, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0313 : BasePool := (.node gPool2p6_pool6_part_0311
    gPool2p6_pool6_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0314 : BasePool := (.node gPool2p6_pool6_part_0310
    gPool2p6_pool6_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0315 : BasePool := (.node gPool2p6_pool6_part_0307
    gPool2p6_pool6_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0316 : BasePool := (.node gPool2p6_pool6_part_0300
    gPool2p6_pool6_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0317 : BasePool := (.node gPool2p6_pool6_part_0285
    gPool2p6_pool6_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0318 : BasePool := (.leaf ⟨((5735, -1180, -340),
    (-892, -5119, 2720), (-844, -2608, -5185)), 1, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0319 : BasePool := (.leaf ⟨((1855, -4940, 2560),
    (-5228, -2471, -980), (1904, -1972, -5185)), 1, 4, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0320 : BasePool := (.node gPool2p6_pool6_part_0318
    gPool2p6_pool6_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0321 : BasePool := (.leaf ⟨((-2215, -5380,
    740), (4132, -1151, 4000), (-3524, 2032, 4225)), 1, 4, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0322 : BasePool := (.leaf ⟨((191, -5488, 2060),
    (3040, 1855, 4660), (-5012, 916, 2905)), 1, 4, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0323 : BasePool := (.node gPool2p6_pool6_part_0321
    gPool2p6_pool6_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0324 : BasePool := (.node gPool2p6_pool6_part_0320
    gPool2p6_pool6_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0325 : BasePool := (.leaf ⟨((-95, 4660,
    -3560), (-5492, -1319, -1580), (-2056, 3308, 4385)), 1, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0326 : BasePool := (.leaf ⟨((4135, 700,
    -4100), (4100, 287, 4184), (700, -5816, -287)), 1, 6, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0327 : BasePool := (.node gPool2p6_pool6_part_0325
    gPool2p6_pool6_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0328 : BasePool := (.leaf ⟨((-1055, -3524,
    -4568), (-3140, -3545, 3460), (-4840, 3068, -1249)), 1, 6, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0329 : BasePool := (.leaf ⟨((1025, -1276,
    -5632), (-3740, -4505, 340), (-4400, 3532, -1601)), 1, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0330 : BasePool := (.node gPool2p6_pool6_part_0328
    gPool2p6_pool6_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0331 : BasePool := (.node gPool2p6_pool6_part_0327
    gPool2p6_pool6_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0332 : BasePool := (.node gPool2p6_pool6_part_0324
    gPool2p6_pool6_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0333 : BasePool := (.leaf ⟨((1825, 2068, 5176), (-1900,
    5351,
    -1468), (-5240, -1220, 2335)), 1, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0334 : BasePool := (.leaf ⟨((385, 3460, 4720), (-4900,
    2777,
    -1636), (-3200, -3836, 3073)), 1, 6, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0335 : BasePool := (.node gPool2p6_pool6_part_0333
    gPool2p6_pool6_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0336 : BasePool := (.leaf ⟨((3743, -3976, 2140), (1976,
    -1057,
    -5420), (4060, 4180, 665)), 2, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0337 : BasePool := (.leaf ⟨((4447, -2804, 2600), (-1396,
    -4903, -2900), (3560, 1580, -4385)), 2, 1, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0338 : BasePool := (.node gPool2p6_pool6_part_0336
    gPool2p6_pool6_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0339 : BasePool := (.node gPool2p6_pool6_part_0335
    gPool2p6_pool6_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0340 : BasePool := (.leaf ⟨((3895, 2560, 3560), (-4352,
    2839,
    2720), (-536, -4448, 3785)), 2, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0341 : BasePool := (.leaf ⟨((-4009, 2888, 3160), (4280,
    2615,
    3040), (88, 4384, -3895)), 2, 1, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0342 : BasePool := (.node gPool2p6_pool6_part_0340
    gPool2p6_pool6_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0343 : BasePool := (.leaf ⟨((1831, -5420, 1292), (5492,
    1985,
    544), (-940, 1040, 5695)), 2, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0344 : BasePool := (.leaf ⟨((-4553, -2720, 2504), (-3040,
    5015, -80), (-2104, -1360, -5303)), 2, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0345 : BasePool := (.node gPool2p6_pool6_part_0343
    gPool2p6_pool6_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0346 : BasePool := (.node gPool2p6_pool6_part_0342
    gPool2p6_pool6_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0347 : BasePool := (.node gPool2p6_pool6_part_0339
    gPool2p6_pool6_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0348 : BasePool := (.node gPool2p6_pool6_part_0332
    gPool2p6_pool6_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0349 : BasePool := (.leaf ⟨((3383, 2720, -3944), (-1760,
    -3785, -4120), (-4456, 3560,
    -1367)), 2, 3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0350 : BasePool := (.leaf ⟨((-487, 1220, 5716), (-5380,
    -2335,
    40), (2284, -5240, 1313)),
    2, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0351 : BasePool := (.node gPool2p6_pool6_part_0349
    gPool2p6_pool6_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0352 : BasePool := (.leaf ⟨((703, 3700, 4496), (-1900,
    -4135,
    3700), (5504, -1900, 703)),
    2, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0353 : BasePool := (.leaf ⟨((5695, 1396, 128), (340, -1895,
    5540), (1360, -5372, -1921)), 2, 5, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0354 : BasePool := (.node gPool2p6_pool6_part_0352
    gPool2p6_pool6_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0355 : BasePool := (.node gPool2p6_pool6_part_0351
    gPool2p6_pool6_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0356 : BasePool := (.leaf ⟨((-5785, 740, -620), (220,
    -2657,
    -5224), (-940, -5176, 2593)), 2,
    6, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0357 : BasePool := (.leaf ⟨((3295, -340, 4840), (4372,
    -2329,
    -3140), (2104, 5372, -1055)), 3, 1, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0358 : BasePool := (.node gPool2p6_pool6_part_0356
    gPool2p6_pool6_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0359 : BasePool := (.leaf ⟨((4063, -4216, 340), (-1816,
    -1313,
    5420), (-3820, -3860, -2215)), 3, 1,
    10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0360 : BasePool := (.leaf ⟨((3745, -1240, -4340), (-2728,
    3871, -3460), (3596, 4228, 1895)), 3, 1, 16,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0361 : BasePool := (.node gPool2p6_pool6_part_0359
    gPool2p6_pool6_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0362 : BasePool := (.node gPool2p6_pool6_part_0358
    gPool2p6_pool6_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0363 : BasePool := (.node gPool2p6_pool6_part_0355
    gPool2p6_pool6_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0364 : BasePool := (.leaf ⟨((-665, -2140, -5420), (2876,
    -4865, 1568), (-5068,
    -2480, 1601)), 3, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0365 : BasePool := (.leaf ⟨((3745, -1240, -4340), (4216,
    2975,
    2788), (1612, -4900,
    2791)), 3, 2, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0366 : BasePool := (.node gPool2p6_pool6_part_0364
    gPool2p6_pool6_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0367 : BasePool := (.leaf ⟨((3671, -3560, -2872), (4328,
    3895,
    704), (1480, -2560,
    5065)), 3, 2, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0368 : BasePool := (.leaf ⟨((2719, -220, -5192), (4708,
    2585,
    2356), (2200, -5260, 1375)),
    3, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0369 : BasePool := (.node gPool2p6_pool6_part_0367
    gPool2p6_pool6_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0370 : BasePool := (.node gPool2p6_pool6_part_0366
    gPool2p6_pool6_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0371 : BasePool := (.leaf ⟨((935, 5260, 2420), (5644,
    -1375,
    808), (1292, 2200,
    -5281)), 3, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0372 : BasePool := (.leaf ⟨((3815, -2420, 3740), (-308,
    4769,
    3400), (-4444, -2408,
    2975)), 3, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0373 : BasePool := (.node gPool2p6_pool6_part_0371
    gPool2p6_pool6_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0374 : BasePool := (.leaf ⟨((-1025, 5456, -1892), (1760,
    -1535, -5380), (-5500,
    -1508, -1369)), 3, 5, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0375 : BasePool := (.leaf ⟨((-2975, 476, 5032), (-740,
    5735,
    -980), (-5000, -1132,
    -2849)), 3, 6, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0376 : BasePool := (.node gPool2p6_pool6_part_0374
    gPool2p6_pool6_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0377 : BasePool := (.node gPool2p6_pool6_part_0373
    gPool2p6_pool6_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0378 : BasePool := (.node gPool2p6_pool6_part_0370
    gPool2p6_pool6_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0379 : BasePool := (.node gPool2p6_pool6_part_0363
    gPool2p6_pool6_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0380 : BasePool := (.node gPool2p6_pool6_part_0348
    gPool2p6_pool6_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0381 : BasePool := (.node gPool2p6_pool6_part_0317
    gPool2p6_pool6_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0382 : BasePool := (.leaf ⟨((935, 340,
    5780), (-5260, 2497, 704), (-2420, -5296, 703)), 3, 6, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0383 : BasePool := (.leaf ⟨((-65, -1312, 5716),
    (-5680, -1409, -388), (1460, -5540, -1255)), 3, 6, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0384 : BasePool := (.node gPool2p6_pool6_part_0382
    gPool2p6_pool6_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0385 : BasePool := (.leaf ⟨((-5015, -544,
    2992), (-3040, 745, -4960), (80, -5792, -919)), 3, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0386 : BasePool := (.leaf ⟨((425, 1768, 5576),
    (5800, 599, -632), (-760, 5560, -1705)), 3, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0387 : BasePool := (.node gPool2p6_pool6_part_0385
    gPool2p6_pool6_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0388 : BasePool := (.node gPool2p6_pool6_part_0384
    gPool2p6_pool6_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0389 : BasePool := (.leaf ⟨((833, 5644,
    1360), (-5356, 217, 2380), (2240, -1580, 5185)), 4, 1, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0390 : BasePool := (.leaf ⟨((-1063, -5684, -980),
    (-5684, 863, 1160), (-980, 1160, -5665)), 4, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0391 : BasePool := (.node gPool2p6_pool6_part_0389
    gPool2p6_pool6_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0392 : BasePool := (.leaf ⟨((-665, -5620, -1540),
    (908, -1631, 5560), (-5756, 392, 1055)), 4, 1, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0393 : BasePool := (.leaf ⟨((-5287, 1900, 1684), (-340,
    -4385, 3880), (2516, 3400, 4063)), 4, 2, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0394 : BasePool := (.node gPool2p6_pool6_part_0392
    gPool2p6_pool6_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0395 : BasePool := (.node gPool2p6_pool6_part_0391
    gPool2p6_pool6_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0396 : BasePool := (.node gPool2p6_pool6_part_0388
    gPool2p6_pool6_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0397 : BasePool := (.leaf ⟨((-4553,
    2720, 2504), (3040, 5015, 80), (-2104, 1360, -5303)), 4, 3, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0398 : BasePool := (.leaf ⟨((1151, 5380,
    2032), (-4132, 2215, -3524), (-4000, -740, 4225)), 4, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0399 : BasePool := (.node gPool2p6_pool6_part_0397
    gPool2p6_pool6_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0400 : BasePool := (.leaf ⟨((2999,
    -3560, 3568), (-1768, 3145, 4624), (-4720, -3440, 535)), 4, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0401 : BasePool := (.leaf ⟨((2839, 5120,
    -352), (-4352, 2615, 2936), (2720, -1160, 5065)), 4, 3, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0402 : BasePool := (.node gPool2p6_pool6_part_0400
    gPool2p6_pool6_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0403 : BasePool := (.node gPool2p6_pool6_part_0399
    gPool2p6_pool6_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0404 : BasePool := (.leaf ⟨((-385, -5600, -1700), (5840,
    -257,
    -476), (380, -1724, 5593)), 4, 5, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0405 : BasePool := (.leaf ⟨((2615,
    5248, 136), (320, -311, 5848), (5240, -2600, -425)), 4, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0406 : BasePool := (.node gPool2p6_pool6_part_0404
    gPool2p6_pool6_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0407 : BasePool := (.leaf ⟨((1705,
    3992, 3944), (-2840, 4169, -2992), (-4840, -1040, 3145)), 4, 6, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0408 : BasePool := (.leaf ⟨((-5185, 2380,
    1360), (1580, 217, 5644), (2240, 5356, -833)), 4, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0409 : BasePool := (.node gPool2p6_pool6_part_0407
    gPool2p6_pool6_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0410 : BasePool := (.node gPool2p6_pool6_part_0406
    gPool2p6_pool6_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0411 : BasePool := (.node gPool2p6_pool6_part_0403
    gPool2p6_pool6_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0412 : BasePool := (.node gPool2p6_pool6_part_0396
    gPool2p6_pool6_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0413 : BasePool := (.leaf ⟨((-665, -5620, -1540), (-5780,
    833,
    -544), (740, 1456, -5633)), 4, 6, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0414 : BasePool := (.leaf ⟨((345, 4140, -4140), (4140,
    -3105,
    -2760), (-4140, -2760, -3105)), 0, 0, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0415 : BasePool := (.node gPool2p6_pool6_part_0413
    gPool2p6_pool6_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0416 : BasePool := (.leaf ⟨((-3519, 0, -4692), (-2208,
    -5175,
    1656), (-4140, 2760, 3105)), 0, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0417 : BasePool := (.leaf ⟨((-3213, 1734, 4590), (3366,
    -3213,
    3570), (3570, 4590, 765)), 0, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0418 : BasePool := (.node gPool2p6_pool6_part_0416
    gPool2p6_pool6_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0419 : BasePool := (.node gPool2p6_pool6_part_0415
    gPool2p6_pool6_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0420 : BasePool := (.leaf ⟨((4995, 990, 2910), (-1290,
    5715,
    270), (-2790, -870, 5085)), 0, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0421 : BasePool := (.leaf ⟨((-4531, -1150, 3542), (-1610,
    5635, -230), (-3358, -1150, -4669)), 1, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0422 : BasePool := (.node gPool2p6_pool6_part_0420
    gPool2p6_pool6_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0423 : BasePool := (.leaf ⟨((-2975, -1700, -4760), (476,
    -5593, 1700), (-5032, 476, 2975)), 1, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0424 : BasePool := (.leaf ⟨((-3145, 3944, -2992), (4760,
    3383,
    -544), (1360, -2720, -5015)), 1, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0425 : BasePool := (.node gPool2p6_pool6_part_0423
    gPool2p6_pool6_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0426 : BasePool := (.node gPool2p6_pool6_part_0422
    gPool2p6_pool6_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0427 : BasePool := (.node gPool2p6_pool6_part_0419
    gPool2p6_pool6_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0428 : BasePool := (.leaf ⟨((-4131, 3570, 2142), (-2142,
    765,
    -5406), (-3570, -4590, 765)), 0, 2,
    0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0429 : BasePool := (.leaf ⟨((-1683, -306, 5610), (5406,
    -1683,
    1530), (1530, 5610, 765)), 0, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0430 : BasePool := (.node gPool2p6_pool6_part_0428
    gPool2p6_pool6_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0431 : BasePool := (.leaf ⟨((-765, -5610, 1530), (990,
    1395,
    5610), (-5730, 990, 765)), 0, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0432 : BasePool := (.leaf ⟨((3565, 4370, -1610), (1610,
    -3059,
    -4738), (-4370, 2438, -3059)), 3, 6, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0433 : BasePool := (.node gPool2p6_pool6_part_0431
    gPool2p6_pool6_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0434 : BasePool := (.node gPool2p6_pool6_part_0430
    gPool2p6_pool6_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0435 : BasePool := (.leaf ⟨((-2975, -3740, 3400), (-2788,
    4505, 2516), (-4216, -340, -4063)), 1, 2,
    0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0436 : BasePool := (.leaf ⟨((4865, 2480, 2140), (1360,
    -5015,
    2720), (2980, -1760, -4735)), 2, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0437 : BasePool := (.node gPool2p6_pool6_part_0435
    gPool2p6_pool6_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0438 : BasePool := (.leaf ⟨((-2585, 3580, 3860), (4340,
    -985,
    3820), (2980, 4540, -2215)), 2, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0439 : BasePool := (.leaf ⟨((5805, 210, -810), (-654,
    -2403,
    -5310), (-522, 5346, -2355)), 0, 4, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0440 : BasePool := (.node gPool2p6_pool6_part_0438
    gPool2p6_pool6_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0441 : BasePool := (.node gPool2p6_pool6_part_0437
    gPool2p6_pool6_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0442 : BasePool := (.node gPool2p6_pool6_part_0434
    gPool2p6_pool6_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0443 : BasePool := (.node gPool2p6_pool6_part_0427
    gPool2p6_pool6_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0444 : BasePool := (.node gPool2p6_pool6_part_0412
    gPool2p6_pool6_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0445 : BasePool := (.leaf ⟨((-425, -4760, 3400), (-3400,
    2975,
    3740), (-4760,
    -1700, -2975)), 1, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0446 : BasePool := (.leaf ⟨((-5185, -1360, 2380), (-2720,
    1921, -4828), (340,
    -5372, -2329)), 2, 6, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0447 : BasePool := (.node gPool2p6_pool6_part_0445
    gPool2p6_pool6_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0448 : BasePool := (.leaf ⟨((3553, -4420, -1496), (3196,
    935,
    4828), (-3400,
    -3740, 2975)), 3, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0449 : BasePool := (.leaf ⟨((-3213, 4590, -1734), (-1566,
    1005, 5562), (4650, 3510,
    675)), 0, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0450 : BasePool := (.node gPool2p6_pool6_part_0448
    gPool2p6_pool6_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0451 : BasePool := (.node gPool2p6_pool6_part_0447
    gPool2p6_pool6_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0452 : BasePool := (.leaf ⟨((-765, 4590, -3570), (5778,
    1005,
    54), (654,
    -3510, -4653)), 0, 2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0453 : BasePool := (.leaf ⟨((-3213, 630, 4866), (3366,
    4515,
    1638), (-3570, 3690,
    -2835)), 0, 2, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0454 : BasePool := (.node gPool2p6_pool6_part_0452
    gPool2p6_pool6_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0455 : BasePool := (.leaf ⟨((1155, 4662, -3366), (-4410,
    -1485, -3570), (-3690,
    3234, 3213)), 0, 6, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0456 : BasePool := (.leaf ⟨((2879, 4960, -1228), (-5072,
    2945,
    4), (620, 1060, 5735)),
    3, 2, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0457 : BasePool := (.node gPool2p6_pool6_part_0455
    gPool2p6_pool6_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0458 : BasePool := (.node gPool2p6_pool6_part_0454
    gPool2p6_pool6_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0459 : BasePool := (.node gPool2p6_pool6_part_0451
    gPool2p6_pool6_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0460 : BasePool := (.leaf ⟨((3647, 940, 4496), (4340,
    -2585,
    -2980), (1504,
    5180, -2303)), 3, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0461 : BasePool := (.leaf ⟨((-4199, -2380, -3332), (-532,
    -4415, 3824), (-4060,
    3040, 2945)), 3, 2, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0462 : BasePool := (.node gPool2p6_pool6_part_0460
    gPool2p6_pool6_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0463 : BasePool := (.leaf ⟨((-1895, 4340, -3460), (-3052,
    2239, 4480),
    (4636, 3248, 1535)), 4, 1, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0464 : BasePool := (.leaf ⟨((3745, -1240, 4340), (-2728,
    3871,
    3460), (-3596,
    -4228, 1895)), 4, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0465 : BasePool := (.node gPool2p6_pool6_part_0463
    gPool2p6_pool6_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0466 : BasePool := (.node gPool2p6_pool6_part_0462
    gPool2p6_pool6_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0467 : BasePool := (.leaf ⟨((-4865, 1568, 2876), (-2480,
    1601,
    -5068), (-2140, -5420, -665)), 4, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0468 : BasePool := (.leaf ⟨((-4301, -3910, -782), (782,
    -1955,
    5474), (-3910, 3910, 1955)), 3, 3, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0469 : BasePool := (.node gPool2p6_pool6_part_0467
    gPool2p6_pool6_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0470 : BasePool := (.leaf ⟨((345, -4140, -4140), (5796,
    -345,
    828), (-828, -4140, 4071)), 0, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0471 : BasePool := (.leaf ⟨((-3565, -2530, -3910), (4370,
    -115, -3910),
    (1610, -5290, 1955)), 1, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0472 : BasePool := (.node gPool2p6_pool6_part_0470
    gPool2p6_pool6_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0473 : BasePool := (.node gPool2p6_pool6_part_0469
    gPool2p6_pool6_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0474 : BasePool := (.node gPool2p6_pool6_part_0466
    gPool2p6_pool6_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0475 : BasePool := (.node gPool2p6_pool6_part_0459
    gPool2p6_pool6_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0476 : BasePool := (.leaf ⟨((115, -1150,
    -5750), (1150, -5635, 1150), (-5750, -1150, 115)), 3, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0477 : BasePool := (.leaf ⟨((-2975, -1700,
    -4760), (3740, 2975, -3400), (3400, -4760, -425)), 1, 0, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0478 : BasePool := (.node gPool2p6_pool6_part_0476
    gPool2p6_pool6_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0479 : BasePool := (.leaf ⟨((-2975,
    -4760, -1700), (3400, -425, -4760), (3740, -3400, 2975)), 1, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0480 : BasePool := (.leaf ⟨((3427, 3910,
    2714), (-1886, -1955, 5198), (4370, -3910, 115)), 2, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0481 : BasePool := (.node gPool2p6_pool6_part_0479
    gPool2p6_pool6_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0482 : BasePool := (.node gPool2p6_pool6_part_0478
    gPool2p6_pool6_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0483 : BasePool := (.leaf ⟨((989,
    -5750, -598), (2530, -115, 5290), (-5198, -1150, 2461)), 3, 2, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0484 : BasePool := (.leaf ⟨((-5185, 2380,
    -1360), (-2380, -2465, 4760), (1360, 4760, 3145)), 3, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0485 : BasePool := (.node gPool2p6_pool6_part_0483
    gPool2p6_pool6_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0486 : BasePool := (.leaf ⟨((2093, 5474,
    230), (-5290, 1955, 1610), (1426, -782, 5635)), 1, 1, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0487 : BasePool := (.leaf ⟨((2905, 2060, 4660),
    (3740, -4505, -340), (3460, 3140, -3545)), 3, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0488 : BasePool := (.node gPool2p6_pool6_part_0486
    gPool2p6_pool6_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0489 : BasePool := (.node gPool2p6_pool6_part_0485
    gPool2p6_pool6_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0490 : BasePool := (.node gPool2p6_pool6_part_0482
    gPool2p6_pool6_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0491 : BasePool := (.leaf ⟨((765, -5610, 1530), (1530,
    1683,
    5406), (-5610, -306, 1683)), 0, 6, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0492 : BasePool := (.leaf ⟨((-2355,
    2790, 4590), (-5310, -1965, -1530), (810, -4770, 3315)), 0, 0, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0493 : BasePool := (.node gPool2p6_pool6_part_0491
    gPool2p6_pool6_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0494 : BasePool := (.leaf ⟨((2403,
    5346, -210), (-5310, 2355, -810), (-654, 522, 5805)), 0, 4, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0495 : BasePool := (.leaf ⟨((3315, -4590,
    1530), (-3330, -819, 4758), (-3510, -3558, -3069)), 0, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0496 : BasePool := (.node gPool2p6_pool6_part_0494
    gPool2p6_pool6_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0497 : BasePool := (.node gPool2p6_pool6_part_0493
    gPool2p6_pool6_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0498 : BasePool := (.leaf ⟨((1965, 5490, 630), (4410,
    -1155,
    -3690), (-3330, 1710, -4515)), 0, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0499 : BasePool := (.leaf ⟨((2835,
    4230, 2910), (3570, 765, -4590), (-3690, 3990, -2205)), 0, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0500 : BasePool := (.node gPool2p6_pool6_part_0498
    gPool2p6_pool6_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0501 : BasePool := (.leaf ⟨((-115,
    4370, -3910), (5750, 851, 782), (1150, -3818, -4301)), 1, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0502 : BasePool := (.leaf ⟨((3383, 3944,
    2720), (-4760, 3145, 1360), (-544, -2992, 5015)), 1, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0503 : BasePool := (.node gPool2p6_pool6_part_0501
    gPool2p6_pool6_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0504 : BasePool := (.node gPool2p6_pool6_part_0500
    gPool2p6_pool6_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0505 : BasePool := (.node gPool2p6_pool6_part_0497
    gPool2p6_pool6_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0506 : BasePool := (.node gPool2p6_pool6_part_0490
    gPool2p6_pool6_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0507 : BasePool := (.node gPool2p6_pool6_part_0475
    gPool2p6_pool6_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0508 : BasePool := (.node gPool2p6_pool6_part_0444
    gPool2p6_pool6_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0509 : BasePool := (.node gPool2p6_pool6_part_0381
    gPool2p6_pool6_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p6_pool6_part_0510 : BasePool := (.node gPool2p6_pool6_part_0254
    gPool2p6_pool6_part_0509)

/-- Generated certificate root. -/
noncomputable def pool6 : BasePool := gPool2p6_pool6_part_0510

theorem pool6_ok : poolValid 17 23 dirs17 dirs23 pool6 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
