/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p39 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool39` for the quad geo pool2p39 case. -/
noncomputable abbrev gPool2p39_pool39_part_0000 : BasePool := (.leaf ⟨((989, -5750, 598), (2530,
    -115,
    -5290), (5198, 1150, 2461)), 4, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0001 : BasePool := (.leaf ⟨((1865, 5360, -1480), (80,
    1535,
    5660),
    (5560, -1820, 415)), 1, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0002 : BasePool := (.node gPool2p39_pool39_part_0000
    gPool2p39_pool39_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0003 : BasePool := (.leaf ⟨((5015, 2720, 1360), (1760,
    -4735, 2980),
    (2480, -2140, -4865)), 2, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0004 : BasePool := (.leaf ⟨((-3145, -3440, -3560),
    (-1360,
    -3455, 4540),
    (-4760, 3260, 1055)), 4, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0005 : BasePool := (.node gPool2p39_pool39_part_0003
    gPool2p39_pool39_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0006 : BasePool := (.node gPool2p39_pool39_part_0002
    gPool2p39_pool39_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0007 : BasePool := (.leaf ⟨((1155, -4410, 3690), (-1926,
    -3843, -3990), (5418, -426, -2205)), 0, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0008 : BasePool := (.leaf ⟨((5571, 1722, -630), (-1722,
    4221,
    -3690), (-630, 3690, 4515)), 0, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0009 : BasePool := (.node gPool2p39_pool39_part_0007
    gPool2p39_pool39_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0010 : BasePool := (.leaf ⟨((-5471, 1972, 760), (2060,
    4505,
    3140), (472, 3196, -4895)), 1, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0011 : BasePool := (.leaf ⟨((767, -5680, 1244), (5120,
    65,
    -2860),
    (2756, 1460, 4967)), 1, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0012 : BasePool := (.node gPool2p39_pool39_part_0010
    gPool2p39_pool39_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0013 : BasePool := (.node gPool2p39_pool39_part_0009
    gPool2p39_pool39_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0014 : BasePool := (.node gPool2p39_pool39_part_0006
    gPool2p39_pool39_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0015 : BasePool := (.leaf ⟨((-551, -2900, 5068),
    (-5332, -1825, -1624), (2380, -4760, -2465)), 1, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0016 : BasePool := (.leaf ⟨((-4711, -3052, 1700),
    (-2900, 1825, -4760), (1948, -4664, -2975)), 1, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0017 : BasePool := (.node gPool2p39_pool39_part_0015
    gPool2p39_pool39_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0018 : BasePool := (.leaf ⟨((-4825, -1900,
    -2740), (-3028, 479, 5000), (-1396, 5528, -1375)), 1, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0019 : BasePool := (.leaf ⟨((1225, -4760,
    3200), (5224, -425, -2632), (2368, 3400, 4151)), 2, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0020 : BasePool := (.node gPool2p39_pool39_part_0018
    gPool2p39_pool39_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0021 : BasePool := (.node gPool2p39_pool39_part_0017
    gPool2p39_pool39_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0022 : BasePool := (.leaf ⟨((-1601, 5068, 2480), (-5420,
    -665, -2140), (-1568, -2876, 4865)), 2, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0023 : BasePool := (.leaf ⟨((767, 1244, 5680), (2756,
    4967,
    -1460), (-5120, 2860, 65)), 2, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0024 : BasePool := (.node gPool2p39_pool39_part_0022
    gPool2p39_pool39_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0025 : BasePool := (.leaf ⟨((-865, 5800, 100), (-5800,
    -863,
    -116), (-100, -116, 5863)), 4, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0026 : BasePool := (.leaf ⟨((5015,
    928, 2896), (2720, 1129, -5072), (-1360, 5680, 535)), 4, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0027 : BasePool := (.node gPool2p39_pool39_part_0025
    gPool2p39_pool39_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0028 : BasePool := (.node gPool2p39_pool39_part_0024
    gPool2p39_pool39_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0029 : BasePool := (.node gPool2p39_pool39_part_0021
    gPool2p39_pool39_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0030 : BasePool := (.node gPool2p39_pool39_part_0014
    gPool2p39_pool39_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0031 : BasePool := (.leaf ⟨((-2215, 3860, -3820), (-2980,
    2585, 4340), (4540, 3580, 985)), 1, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0032 : BasePool := (.leaf ⟨((765, -4590, 3570), (3990,
    -2205, -3690), (4230, 2910, 2835)), 0, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0033 : BasePool := (.node gPool2p39_pool39_part_0031
    gPool2p39_pool39_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0034 : BasePool := (.leaf ⟨((-425, 2632, 5224), (-3400,
    4151, -2368), (-4760, -3200, 1225)), 1, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0035 : BasePool := (.leaf ⟨((-793, 5500, 1876), (-4900,
    385,
    -3200), (-3124, -2000, 4543)), 4, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0036 : BasePool := (.node gPool2p39_pool39_part_0034
    gPool2p39_pool39_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0037 : BasePool := (.node gPool2p39_pool39_part_0033
    gPool2p39_pool39_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0038 : BasePool := (.leaf ⟨((-5849, 340, 268), (268,
    5695,
    -1376), (-340, -1360, -5695)), 1, 2, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0039 : BasePool := (.leaf ⟨((-1375, 2740, -5000), (5260,
    -1375, -2200), (-2200, -5000, -2135)), 4, 0, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0040 : BasePool := (.node gPool2p39_pool39_part_0038
    gPool2p39_pool39_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0041 : BasePool := (.leaf ⟨((5229, -1290, -2322), (-1290,
    -5715, 270), (-2322, 270, -5379)), 0, 3,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0042 : BasePool := (.leaf ⟨((-4895, 1540, -2840), (1276,
    -3815, -4268), (-2968, -4180, 2849)), 1, 3, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0043 : BasePool := (.node gPool2p39_pool39_part_0041
    gPool2p39_pool39_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0044 : BasePool := (.node gPool2p39_pool39_part_0040
    gPool2p39_pool39_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0045 : BasePool := (.node gPool2p39_pool39_part_0037
    gPool2p39_pool39_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0046 : BasePool := (.leaf ⟨((-1535, 4576, -3332), (-5360,
    -65, 2380), (1820, 3668,
    4199)), 1, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0047 : BasePool := (.leaf ⟨((4265, 3560, 1880), (-1880,
    4183, -3656), (-3560, 2056, 4183)),
    1, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0048 : BasePool := (.node gPool2p39_pool39_part_0046
    gPool2p39_pool39_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0049 : BasePool := (.leaf ⟨((-3127, -1480, -4736), (1480,
    5065, -2560), (4736, -2560,
    -2327)), 2, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0050 : BasePool := (.leaf ⟨((-1313, -2284, 5240), (5716,
    -487, 1220), (-40, 5380, 2335)),
    4, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0051 : BasePool := (.node gPool2p39_pool39_part_0049
    gPool2p39_pool39_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0052 : BasePool := (.node gPool2p39_pool39_part_0048
    gPool2p39_pool39_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0053 : BasePool := (.leaf ⟨((1921, 2720, -4828), (1328,
    4735, 3196), (5380, -2140,
    935)), 4, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0054 : BasePool := (.leaf ⟨((1855, 1904, 5228), (-2560,
    5185, -980), (-4940, -1972, 2471)),
    4, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0055 : BasePool := (.node gPool2p39_pool39_part_0053
    gPool2p39_pool39_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0056 : BasePool := (.leaf ⟨((935, 5780, -340), (-2420,
    703,
    5296), (5260, -704, 2497)), 1,
    6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0057 : BasePool := (.leaf ⟨((-4415, -3728, -1004),
    (-2720,
    1921, 4828), (-2740, 4100, -3175)), 1, 5,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0058 : BasePool := (.node gPool2p39_pool39_part_0056
    gPool2p39_pool39_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0059 : BasePool := (.node gPool2p39_pool39_part_0055
    gPool2p39_pool39_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0060 : BasePool := (.node gPool2p39_pool39_part_0052
    gPool2p39_pool39_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0061 : BasePool := (.node gPool2p39_pool39_part_0045
    gPool2p39_pool39_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0062 : BasePool := (.node gPool2p39_pool39_part_0030
    gPool2p39_pool39_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0063 : BasePool := (.leaf ⟨((2905, -3460, 3740), (4660,
    3545,
    -340), (-2060, 3140, 4505)), 4, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0064 : BasePool := (.leaf ⟨((-4711, 1700, 3052), (1948,
    -2975, 4664),
    (2900, 4760, 1825)), 2, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0065 : BasePool := (.node gPool2p39_pool39_part_0063
    gPool2p39_pool39_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0066 : BasePool := (.leaf ⟨((-4385, 2900, 2600), (1580,
    4903, -2804),
    (-3560, -1396, -4447)), 4, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0067 : BasePool := (.leaf ⟨((-793, 4900, 3124), (-5500,
    385,
    -2000),
    (-1876, -3200, 4543)), 4, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0068 : BasePool := (.node gPool2p39_pool39_part_0066
    gPool2p39_pool39_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0069 : BasePool := (.node gPool2p39_pool39_part_0065
    gPool2p39_pool39_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0070 : BasePool := (.leaf ⟨((3455, 3260, 3440), (4540,
    -1055, -3560), (-1360, 4760, -3145)), 1, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0071 : BasePool := (.leaf ⟨((5185, 1460, 2320), (2380,
    65,
    -5360), (-1360, 5680, -535)), 3, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0072 : BasePool := (.node gPool2p39_pool39_part_0070
    gPool2p39_pool39_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0073 : BasePool := (.leaf ⟨((-2945, 3040, -4060), (4960,
    745, -3040), (-1060, -4960, -2945)), 2, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0074 : BasePool := (.leaf ⟨((-1225, -4760, -3200),
    (-1240,
    -2975, 4900), (-5600, 1700, -385)), 4, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0075 : BasePool := (.node gPool2p39_pool39_part_0073
    gPool2p39_pool39_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0076 : BasePool := (.node gPool2p39_pool39_part_0072
    gPool2p39_pool39_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0077 : BasePool := (.node gPool2p39_pool39_part_0069
    gPool2p39_pool39_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0078 : BasePool := (.leaf ⟨((-5015,
    -2480, -1760), (-1360, 4865, -2980), (2720, -2140, -4735)), 1, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0079 : BasePool := (.leaf ⟨((3785, 40,
    4480), (-4120, 2335, 3460), (-1760, -5380, 1535)), 4, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0080 : BasePool := (.node gPool2p39_pool39_part_0078
    gPool2p39_pool39_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0081 : BasePool := (.leaf ⟨((2397,
    -270, 5346), (-2754, -5085, 978), (4590, -2910, -2205)), 0, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0082 : BasePool := (.leaf ⟨((-2205, -4590,
    -2910), (558, -3315, 4806), (-5406, 1530, 1683)), 0, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0083 : BasePool := (.node gPool2p39_pool39_part_0081
    gPool2p39_pool39_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0084 : BasePool := (.node gPool2p39_pool39_part_0080
    gPool2p39_pool39_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0085 : BasePool := (.leaf ⟨((2355,
    -522, -5346), (810, 5805, -210), (5310, -654, 2403)), 0, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0086 : BasePool := (.leaf ⟨((1005, 3510,
    -4590), (-54, -4653, -3570), (-5778, 654, -765)), 0, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0087 : BasePool := (.node gPool2p39_pool39_part_0085
    gPool2p39_pool39_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0088 : BasePool := (.leaf ⟨((-5695, -340,
    -1360), (-1396, 1895, 5372), (128, 5540, -1921)), 1, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0089 : BasePool := (.leaf ⟨((5023, 2980, -536),
    (-740, 2215, 5380), (2936, -4540, 2273)), 1, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0090 : BasePool := (.node gPool2p39_pool39_part_0088
    gPool2p39_pool39_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0091 : BasePool := (.node gPool2p39_pool39_part_0087
    gPool2p39_pool39_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0092 : BasePool := (.node gPool2p39_pool39_part_0084
    gPool2p39_pool39_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0093 : BasePool := (.node gPool2p39_pool39_part_0077
    gPool2p39_pool39_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0094 : BasePool := (.leaf ⟨((5855, -340, -40), (236,
    4505,
    -3748), (248, 3740, 4511)), 1, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0095 : BasePool := (.leaf ⟨((-3553, -3400, -3196), (760,
    -4385, 3820), (-4604, 1900, 3097)), 1, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0096 : BasePool := (.node gPool2p39_pool39_part_0094
    gPool2p39_pool39_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0097 : BasePool := (.leaf ⟨((479, -1900, 5528), (-3028,
    -4825, -1396), (5000, -2740, -1375)), 1, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0098 : BasePool := (.leaf ⟨((-2849, -4268, -2840), (4180,
    -3815, 1540), (-2968, -1276, 4895)), 1, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0099 : BasePool := (.node gPool2p39_pool39_part_0097
    gPool2p39_pool39_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0100 : BasePool := (.node gPool2p39_pool39_part_0096
    gPool2p39_pool39_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0101 : BasePool := (.leaf ⟨((5735, 1220, 140), (-1148,
    5089,
    2680), (436, -2648, 5215)), 1, 4, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0102 : BasePool := (.leaf ⟨((1985, 5420, 1040), (-5492,
    1831, 940), (544, -1292, 5695)), 1, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0103 : BasePool := (.node gPool2p39_pool39_part_0101
    gPool2p39_pool39_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0104 : BasePool := (.leaf ⟨((4505, -340, 3740), (3532,
    -1601, -4400), (1276, 5632, -1025)), 1, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0105 : BasePool := (.leaf ⟨((5527, -1136, 1600), (1936,
    2377, -5000), (320, 5240, 2615)), 1, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0106 : BasePool := (.node gPool2p39_pool39_part_0104
    gPool2p39_pool39_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0107 : BasePool := (.node gPool2p39_pool39_part_0103
    gPool2p39_pool39_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0108 : BasePool := (.node gPool2p39_pool39_part_0100
    gPool2p39_pool39_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0109 : BasePool := (.leaf ⟨((4097, -3196, 2720), (4196,
    3047, -2740), (80, 3860, 4415)), 1, 4, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0110 : BasePool := (.leaf ⟨((2399, -2632, -4660), (1720,
    5215, -2060), (5068, -524, 2905)), 1, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0111 : BasePool := (.node gPool2p39_pool39_part_0109
    gPool2p39_pool39_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0112 : BasePool := (.leaf ⟨((2303, -604, 5360), (-3004,
    4697, 1820), (-4480, -3460, 1535)), 1, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0113 : BasePool := (.leaf ⟨((3935, -3304, 2828), (3640,
    415,
    -4580), (2380, 4828, 2329)), 1, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0114 : BasePool := (.node gPool2p39_pool39_part_0112
    gPool2p39_pool39_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0115 : BasePool := (.node gPool2p39_pool39_part_0111
    gPool2p39_pool39_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0116 : BasePool := (.leaf ⟨((2945, 4868, 1424), (-1060,
    2201, -5332), (-4960, 2420, 1985)), 1, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0117 : BasePool := (.leaf ⟨((-5855, -236, -248), (340,
    -4505, -3740), (-40, -3748, 4511)), 1, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0118 : BasePool := (.node gPool2p39_pool39_part_0116
    gPool2p39_pool39_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0119 : BasePool := (.leaf ⟨((-4375, -1216, -3712), (2240,
    3785, -3880), (3200, -4312, -2359)), 1, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0120 : BasePool := (.leaf ⟨((-665, -2876, 5068), (-2140,
    4865, 2480), (-5420, -1568, -1601)), 1, 6, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0121 : BasePool := (.node gPool2p39_pool39_part_0119
    gPool2p39_pool39_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0122 : BasePool := (.node gPool2p39_pool39_part_0118
    gPool2p39_pool39_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0123 : BasePool := (.node gPool2p39_pool39_part_0115
    gPool2p39_pool39_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0124 : BasePool := (.node gPool2p39_pool39_part_0108
    gPool2p39_pool39_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0125 : BasePool := (.node gPool2p39_pool39_part_0093
    gPool2p39_pool39_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0126 : BasePool := (.node gPool2p39_pool39_part_0062
    gPool2p39_pool39_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0127 : BasePool := (.leaf ⟨((4135, -788, 4084), (-3020,
    3391, 3712), (-2860, -4720, 1985)), 1, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0128 : BasePool := (.leaf ⟨((-289, -952, -5780), (-5320,
    2465,
    -140), (2452, 5236, -985)), 2, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0129 : BasePool := (.node gPool2p39_pool39_part_0127
    gPool2p39_pool39_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0130 : BasePool := (.leaf ⟨((-1601, -1568, 5420), (-2480,
    -4865,
    -2140), (5068, -2876, 665)), 2, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0131 : BasePool := (.leaf ⟨((-1367, 4120, 3944), (3560,
    3785, -2720),
    (-4456, 1760, -3383)), 2, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0132 : BasePool := (.node gPool2p39_pool39_part_0130
    gPool2p39_pool39_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0133 : BasePool := (.node gPool2p39_pool39_part_0129
    gPool2p39_pool39_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0134 : BasePool := (.leaf ⟨((-4249, -2980, -2732),
    (-3268,
    4865, -224), (2380, 1360, -5185)), 2, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0135 : BasePool := (.leaf ⟨((1319, -4660, -3308), (-5492,
    -95,
    -2056), (1580, 3560, -4385)), 2, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0136 : BasePool := (.node gPool2p39_pool39_part_0134
    gPool2p39_pool39_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0137 : BasePool := (.leaf ⟨((3839, 4400, -548), (352,
    -1025,
    -5764), (-4420, 3740, -935)), 2, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0138 : BasePool := (.leaf ⟨((-935, -3740, -4420), (2756,
    -4225,
    2992), (-5092, -1600, 2431)), 2, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0139 : BasePool := (.node gPool2p39_pool39_part_0137
    gPool2p39_pool39_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0140 : BasePool := (.node gPool2p39_pool39_part_0136
    gPool2p39_pool39_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0141 : BasePool := (.node gPool2p39_pool39_part_0133
    gPool2p39_pool39_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0142 : BasePool := (.leaf ⟨((-3481, -4540,
    -1292), (4708, -3455, -544), (-340, -1360, 5695)), 2, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0143 : BasePool := (.leaf ⟨((-5471, 760, -1972),
    (-472, 4895, 3196), (2060, 3140, -4505)), 2, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0144 : BasePool := (.node gPool2p39_pool39_part_0142
    gPool2p39_pool39_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0145 : BasePool := (.leaf ⟨((1759, 3820, 4088),
    (-5588, 985, 1484), (280, -4340, 3935)), 2, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0146 : BasePool := (.leaf ⟨((2999, 3560, 3568), (1768,
    3145, -4624), (-4720, 3440, 535)), 2, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0147 : BasePool := (.node gPool2p39_pool39_part_0145
    gPool2p39_pool39_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0148 : BasePool := (.node gPool2p39_pool39_part_0144
    gPool2p39_pool39_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0149 : BasePool := (.leaf ⟨((-2471, -980, 5228),
    (-1972, -5185, -1904), (4940, -2560, 1855)), 2, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0150 : BasePool := (.leaf ⟨((5503, -1820, 896), (-700,
    -4135, -4100), (1904, 3740, -4097)), 2, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0151 : BasePool := (.node gPool2p39_pool39_part_0149
    gPool2p39_pool39_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0152 : BasePool := (.leaf ⟨((5287, -2060, 1484),
    (2380, 5215, -1240), (-884, 1720, 5537)), 2, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0153 : BasePool := (.leaf ⟨((-2777, 1636, -4900),
    (-3836, 3073, 3200), (3460, 4720, -385)), 2, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0154 : BasePool := (.node gPool2p39_pool39_part_0152
    gPool2p39_pool39_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0155 : BasePool := (.node gPool2p39_pool39_part_0151
    gPool2p39_pool39_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0156 : BasePool := (.node gPool2p39_pool39_part_0148
    gPool2p39_pool39_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0157 : BasePool := (.node gPool2p39_pool39_part_0141
    gPool2p39_pool39_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0158 : BasePool := (.leaf ⟨((3383, 4256, 2200), (544,
    -3017,
    5000), (4760, -2680, -2135)), 2, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0159 : BasePool := (.leaf ⟨((665,
    740, -5780), (-1540, 5633, 544), (5620, 1456, 833)), 2, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0160 : BasePool := (.node gPool2p39_pool39_part_0158
    gPool2p39_pool39_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0161 : BasePool := (.leaf ⟨((-425,
    -5576, -1768), (-5240, -425, 2600), (-2600, 1768, -4951)), 2, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0162 : BasePool := (.leaf ⟨((1895, 5372,
    1396), (5540, -1921, -128), (340, 1360, -5695)), 2, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0163 : BasePool := (.node gPool2p39_pool39_part_0161
    gPool2p39_pool39_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0164 : BasePool := (.node gPool2p39_pool39_part_0160
    gPool2p39_pool39_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0165 : BasePool := (.leaf ⟨((-3455, 544, -4708), (-1360,
    -5695, 340), (-4540, 1292, 3481)), 2, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0166 : BasePool := (.leaf ⟨((-1985, 4912, 2516), (-5120,
    -641, -2788), (-2060, -3140, 4505)), 2, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0167 : BasePool := (.node gPool2p39_pool39_part_0165
    gPool2p39_pool39_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0168 : BasePool := (.leaf ⟨((4385, -760, 3820), (3400,
    3553,
    -3196), (-1900, 4604, 3097)), 2, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0169 : BasePool := (.leaf ⟨((-3455, 796, -4672), (-4540,
    -2215, 2980), (-1360, 5372, 1921)), 2, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0170 : BasePool := (.node gPool2p39_pool39_part_0168
    gPool2p39_pool39_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0171 : BasePool := (.node gPool2p39_pool39_part_0167
    gPool2p39_pool39_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0172 : BasePool := (.node gPool2p39_pool39_part_0164
    gPool2p39_pool39_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0173 : BasePool := (.leaf ⟨((-1705, -5176, -2168), (5560,
    -1865, 80), (-760, -2032, 5449)), 2, 5,
    7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0174 : BasePool := (.leaf ⟨((5815, 520, 560), (520, 457,
    -5824), (-560, 5824, 407)), 2, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0175 : BasePool := (.node gPool2p39_pool39_part_0173
    gPool2p39_pool39_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0176 : BasePool := (.leaf ⟨((5015, -928, 2896), (-2720,
    1129, 5072), (-1360, -5680, 535)), 2, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0177 : BasePool := (.leaf ⟨((-2465, 1624, -5068), (-4760,
    1825, 2900), (2380, 5332, 551)), 2, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0178 : BasePool := (.node gPool2p39_pool39_part_0176
    gPool2p39_pool39_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0179 : BasePool := (.node gPool2p39_pool39_part_0175
    gPool2p39_pool39_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0180 : BasePool := (.leaf ⟨((-425, -1064, -5752), (-4760,
    3415, -280), (3400, 4648, -1111)), 2, 5,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0181 : BasePool := (.leaf ⟨((-2465, 3304, 4172), (-4760,
    -3425, -100), (2380, -3428, 4121)), 2, 5, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0182 : BasePool := (.node gPool2p39_pool39_part_0180
    gPool2p39_pool39_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0183 : BasePool := (.leaf ⟨((5735, -1180, 340), (1060,
    3937,
    -4216), (620, 4184, 4063)), 2, 6, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0184 : BasePool := (.leaf ⟨((-1055, -5372, -2104),
    (-3140,
    2329, -4372), (4840, 340, -3295)), 2, 6, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0185 : BasePool := (.node gPool2p39_pool39_part_0183
    gPool2p39_pool39_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0186 : BasePool := (.node gPool2p39_pool39_part_0182
    gPool2p39_pool39_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0187 : BasePool := (.node gPool2p39_pool39_part_0179
    gPool2p39_pool39_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0188 : BasePool := (.node gPool2p39_pool39_part_0172
    gPool2p39_pool39_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0189 : BasePool := (.node gPool2p39_pool39_part_0157
    gPool2p39_pool39_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0190 : BasePool := (.leaf ⟨((5815, 136, 752), (760, -425,
    -5800),
    (-80, 5848, -439)), 2, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0191 : BasePool := (.leaf ⟨((1055, -124, -5768), (-3260,
    4825, -700), (4760,
    3332, 799)), 2, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0192 : BasePool := (.node gPool2p39_pool39_part_0190
    gPool2p39_pool39_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0193 : BasePool := (.leaf ⟨((-3905, 3052, -3136), (-4340,
    -3239, 2252), (-560,
    3820, 4415)), 2, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0194 : BasePool := (.leaf ⟨((-2665, 1040, -5120), (1040,
    -5527, -1664), (-5120, -1664,
    2327)), 2, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0195 : BasePool := (.node gPool2p39_pool39_part_0193
    gPool2p39_pool39_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0196 : BasePool := (.node gPool2p39_pool39_part_0192
    gPool2p39_pool39_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0197 : BasePool := (.leaf ⟨((5735, -844, 892), (340,
    5185,
    2720), (-1180,
    -2608, 5119)), 2, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0198 : BasePool := (.leaf ⟨((2465, -952, 5236), (-3080,
    -4961, 548), (4340, -2980,
    -2585)), 2, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0199 : BasePool := (.node gPool2p39_pool39_part_0197
    gPool2p39_pool39_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0200 : BasePool := (.leaf ⟨((935, 5588, 1516), (-5780,
    991,
    -88), (-340, -1480,
    5665)), 2, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0201 : BasePool := (.leaf ⟨((-2975, 4444, 2408), (3740,
    3815, -2420), (-3400, 308, -4769)),
    2, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0202 : BasePool := (.node gPool2p39_pool39_part_0200
    gPool2p39_pool39_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0203 : BasePool := (.node gPool2p39_pool39_part_0199
    gPool2p39_pool39_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0204 : BasePool := (.node gPool2p39_pool39_part_0196
    gPool2p39_pool39_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0205 : BasePool := (.leaf ⟨((-425, -4088, 4184), (-3400,
    -3241, -3512),
    (4760, -2680, -2135)), 2, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0206 : BasePool := (.leaf ⟨((-4513, -584, -3700), (-2216,
    5087, 1900),
    (3020, 2860, -4135)), 3, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0207 : BasePool := (.node gPool2p39_pool39_part_0205
    gPool2p39_pool39_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0208 : BasePool := (.leaf ⟨((-793, 1876, -5500), (-3124,
    4543, 2000),
    (4900, 3200, 385)), 3, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0209 : BasePool := (.leaf ⟨((-5159, 980, -2612), (1388,
    5665, -616), (2420,
    -1160, -5215)), 3, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0210 : BasePool := (.node gPool2p39_pool39_part_0208
    gPool2p39_pool39_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0211 : BasePool := (.node gPool2p39_pool39_part_0207
    gPool2p39_pool39_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0212 : BasePool := (.leaf ⟨((-1921, 1360, 5372), (-4672,
    -3455,
    -796), (2980, -4540, 2215)), 3, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0213 : BasePool := (.leaf ⟨((-3895, 3040, -3160), (4384,
    2615, -2888),
    (-88, -4280, -4009)), 3, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0214 : BasePool := (.node gPool2p39_pool39_part_0212
    gPool2p39_pool39_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0215 : BasePool := (.leaf ⟨((-2777, 2420, 4564), (-140,
    -5215,
    2680), (5164, 1160, 2527)), 3, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0216 : BasePool := (.leaf ⟨((2431, -4420, 2992), (5092,
    935,
    -2756),
    (1600, 3740, 4225)), 3, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0217 : BasePool := (.node gPool2p39_pool39_part_0215
    gPool2p39_pool39_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0218 : BasePool := (.node gPool2p39_pool39_part_0214
    gPool2p39_pool39_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0219 : BasePool := (.node gPool2p39_pool39_part_0211
    gPool2p39_pool39_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0220 : BasePool := (.node gPool2p39_pool39_part_0204
    gPool2p39_pool39_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0221 : BasePool := (.leaf ⟨((-3607, -80,
    -4624), (-4400, 1865, 3400), (1424, 5560, -1207)), 3, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0222 : BasePool := (.leaf ⟨((-3391, -3020,
    -3712), (-788, -4135, 4084), (-4720, 2860, 1985)), 3, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0223 : BasePool := (.node gPool2p39_pool39_part_0221
    gPool2p39_pool39_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0224 : BasePool := (.leaf ⟨((-5695,
    -1040, -940), (-544, -1985, 5492), (-1292, 5420, 1831)), 3, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0225 : BasePool := (.leaf ⟨((-289, 952,
    5780), (-5000, 2975, -740), (-3052, -4964, 665)), 3, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0226 : BasePool := (.node gPool2p39_pool39_part_0224
    gPool2p39_pool39_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0227 : BasePool := (.node gPool2p39_pool39_part_0223
    gPool2p39_pool39_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0228 : BasePool := (.leaf ⟨((4639,
    -952, 3460), (3400, 2975, -3740), (-1148, 4964, 2905)), 3, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0229 : BasePool := (.leaf ⟨((2377, -1936,
    -5000), (1136, 5527, -1600), (5240, -320, 2615)), 3, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0230 : BasePool := (.node gPool2p39_pool39_part_0228
    gPool2p39_pool39_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0231 : BasePool := (.leaf ⟨((-4961, 548,
    -3080), (-2980, -2585, 4340), (-952, 5236, 2465)), 3, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0232 : BasePool := (.leaf ⟨((799, -2632, -5180),
    (4760, 3295, -940), (3332, -4076, 2585)), 3, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0233 : BasePool := (.node gPool2p39_pool39_part_0231
    gPool2p39_pool39_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0234 : BasePool := (.node gPool2p39_pool39_part_0230
    gPool2p39_pool39_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0235 : BasePool := (.node gPool2p39_pool39_part_0227
    gPool2p39_pool39_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0236 : BasePool := (.leaf ⟨((3745, 3596, 2728), (4340,
    -1895, -3460), (-1240, 4228, -3871)), 3, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0237 : BasePool := (.leaf ⟨((-65, 1460, 5680), (2860,
    4967,
    -1244), (-5120, 2756, -767)), 3, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0238 : BasePool := (.node gPool2p39_pool39_part_0236
    gPool2p39_pool39_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0239 : BasePool := (.leaf ⟨((-1255, 388, -5716), (5540,
    -1409, -1312), (-1460, -5680, -65)), 3, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0240 : BasePool := (.leaf ⟨((-1855, 916, -5488), (4660,
    -2905, -2060), (-3040, -5012, 191)), 3, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0241 : BasePool := (.node gPool2p39_pool39_part_0239
    gPool2p39_pool39_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0242 : BasePool := (.node gPool2p39_pool39_part_0238
    gPool2p39_pool39_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0243 : BasePool := (.leaf ⟨((-5537, 884, -1720), (1484,
    5287, -2060), (1240, -2380, -5215)), 4, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0244 : BasePool := (.leaf ⟨((1943, -1376, -5360), (-5024,
    1943, -2320), (2320, 5360, -535)), 4, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0245 : BasePool := (.node gPool2p39_pool39_part_0243
    gPool2p39_pool39_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0246 : BasePool := (.leaf ⟨((2903, 3304, 3880), (5096,
    -1847, -2240), (-40, 4480, -3785)), 4, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0247 : BasePool := (.leaf ⟨((3967, 2720, 3356), (2320,
    -5185, 1460), (3644, 340, -4583)), 4, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0248 : BasePool := (.node gPool2p39_pool39_part_0246
    gPool2p39_pool39_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0249 : BasePool := (.node gPool2p39_pool39_part_0245
    gPool2p39_pool39_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0250 : BasePool := (.node gPool2p39_pool39_part_0242
    gPool2p39_pool39_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0251 : BasePool := (.node gPool2p39_pool39_part_0235
    gPool2p39_pool39_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0252 : BasePool := (.node gPool2p39_pool39_part_0220
    gPool2p39_pool39_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0253 : BasePool := (.node gPool2p39_pool39_part_0189
    gPool2p39_pool39_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0254 : BasePool := (.node gPool2p39_pool39_part_0126
    gPool2p39_pool39_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0255 : BasePool := (.leaf ⟨((1055, -4760, -3260), (1496,
    -2975,
    4828), (-5572, -1700, 679)), 4, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0256 : BasePool := (.leaf ⟨((1111, -280, -5752), (4648,
    -3415, 1064),
    (-3400, -4760, -425)), 4, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0257 : BasePool := (.node gPool2p39_pool39_part_0255
    gPool2p39_pool39_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0258 : BasePool := (.leaf ⟨((73, 80, 5864), (5840, 535,
    -80),
    (-536, 5840, -73)), 4, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0259 : BasePool := (.leaf ⟨((-487, 5380, 2284), (1220,
    2335,
    -5240), (-5716,
    40, -1313)), 4, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0260 : BasePool := (.node gPool2p39_pool39_part_0258
    gPool2p39_pool39_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0261 : BasePool := (.node gPool2p39_pool39_part_0257
    gPool2p39_pool39_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0262 : BasePool := (.leaf ⟨((3097, -3820, -3196), (-1900,
    -4385,
    3400), (-4604, -760, -3553)), 4, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0263 : BasePool := (.leaf ⟨((511, -2560, 5252), (5552,
    1855,
    364),
    (-1820, 4940, 2585)), 4, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0264 : BasePool := (.node gPool2p39_pool39_part_0262
    gPool2p39_pool39_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0265 : BasePool := (.leaf ⟨((-2663, -3460, -3916), (3260,
    2335,
    -4280), (4084, -4120, 863)), 4, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0266 : BasePool := (.leaf ⟨((2975, -740, -5000), (-476,
    5735, -1132),
    (5032, 980, 2849)), 4, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0267 : BasePool := (.node gPool2p39_pool39_part_0265
    gPool2p39_pool39_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0268 : BasePool := (.node gPool2p39_pool39_part_0264
    gPool2p39_pool39_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0269 : BasePool := (.node gPool2p39_pool39_part_0261
    gPool2p39_pool39_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0270 : BasePool := (.leaf ⟨((-289, 952, -5780), (5320,
    2465, 140), (2452, -5236, -985)), 4, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0271 : BasePool := (.leaf ⟨((3239, 1348, -4700), (-3140,
    4895,
    -760), (3748, 2936, 3425)), 4, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0272 : BasePool := (.node gPool2p39_pool39_part_0270
    gPool2p39_pool39_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0273 : BasePool := (.leaf ⟨((3073, 3836, 3200), (-1636,
    -2777,
    4900), (4720, -3460, -385)), 4, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0274 : BasePool := (.leaf ⟨((-1535, 80, 5660), (-4672,
    -3329, -1220),
    (3196, -4828, 935)), 4, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0275 : BasePool := (.node gPool2p39_pool39_part_0273
    gPool2p39_pool39_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0276 : BasePool := (.node gPool2p39_pool39_part_0272
    gPool2p39_pool39_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0277 : BasePool := (.leaf ⟨((-2329, -2228, 4900), (2380,
    -5215, -1240), (4828, 1496, 2975)), 4, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0278 : BasePool := (.leaf ⟨((-2023, 964, -5420), (4964,
    -2177,
    -2240), (-2380, -5360, -65)), 4, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0279 : BasePool := (.node gPool2p39_pool39_part_0277
    gPool2p39_pool39_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0280 : BasePool := (.leaf ⟨((4135, 3740, 1820), (-4100,
    4097, 896), (-700, -1904, 5503)), 4, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0281 : BasePool := (.leaf ⟨((-865, 1948, 5464), (4580,
    -3161,
    1852), (3560, 4540, -1055)), 4, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0282 : BasePool := (.node gPool2p39_pool39_part_0280
    gPool2p39_pool39_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0283 : BasePool := (.node gPool2p39_pool39_part_0279
    gPool2p39_pool39_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0284 : BasePool := (.node gPool2p39_pool39_part_0276
    gPool2p39_pool39_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0285 : BasePool := (.node gPool2p39_pool39_part_0269
    gPool2p39_pool39_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0286 : BasePool := (.leaf ⟨((985,
    -3580, -4540), (-5660, -1537, -16), (-1180, 4384, -3713)), 4, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0287 : BasePool := (.leaf ⟨((-535, -80,
    -5840), (-5840, -73, 536), (-80, 5864, -73)), 4, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0288 : BasePool := (.node gPool2p39_pool39_part_0286
    gPool2p39_pool39_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0289 : BasePool := (.leaf ⟨((865, -5596,
    -1528), (5540, 1255, -1460), (1720, -1228, 5471)), 4, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0290 : BasePool := (.leaf ⟨((-415, 3640, -4580),
    (5560, -1183, -1444), (-1820, -4444, -3367)), 4, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0291 : BasePool := (.node gPool2p39_pool39_part_0289
    gPool2p39_pool39_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0292 : BasePool := (.node gPool2p39_pool39_part_0288
    gPool2p39_pool39_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0293 : BasePool := (.leaf ⟨((-425,
    4088, 4184), (3400, -3241, 3512), (4760, 2680, -2135)), 4, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0294 : BasePool := (.leaf ⟨((-5185, -224,
    -2732), (-1360, -4865, 2980), (-2380, 3268, 4249)), 4, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0295 : BasePool := (.node gPool2p39_pool39_part_0293
    gPool2p39_pool39_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0296 : BasePool := (.leaf ⟨((2975,
    -1496, 4828), (-1240, 5215, 2380), (-4900, -2228, 2329)), 4, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0297 : BasePool := (.leaf ⟨((-865, 3400,
    -4700), (3400, -3553, -3196), (-4700, -3196, -1447)), 4, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0298 : BasePool := (.node gPool2p39_pool39_part_0296
    gPool2p39_pool39_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0299 : BasePool := (.node gPool2p39_pool39_part_0295
    gPool2p39_pool39_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0300 : BasePool := (.node gPool2p39_pool39_part_0292
    gPool2p39_pool39_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0301 : BasePool := (.leaf ⟨((-2615, -3400, -4000),
    (-1720,
    4777, -2936), (4960, -136, -3127)), 4, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0302 : BasePool := (.leaf ⟨((425, 5848, 136), (5800,
    -439,
    752), (760, 80, -5815)), 4, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0303 : BasePool := (.node gPool2p39_pool39_part_0301
    gPool2p39_pool39_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0304 : BasePool := (.leaf ⟨((-535, -5840, -80), (-80,
    -73,
    5864), (-5840, 536, -73)), 4, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0305 : BasePool := (.leaf ⟨((65,
    -5420, -2240), (2380, -2023, 4964), (-5360, -964, 2177)), 4, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0306 : BasePool := (.node gPool2p39_pool39_part_0304
    gPool2p39_pool39_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0307 : BasePool := (.node gPool2p39_pool39_part_0303
    gPool2p39_pool39_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0308 : BasePool := (.leaf ⟨((2585, -1820, -4940), (1820,
    5473, -1064), (4940, -1064, 2977)), 4, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0309 : BasePool := (.leaf ⟨((-1207, -4624, 3400), (-1360,
    -3145, -4760), (5576, -1768, -425)), 2, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0310 : BasePool := (.node gPool2p39_pool39_part_0308
    gPool2p39_pool39_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0311 : BasePool := (.leaf ⟨((2975, -2788, 4216), (-3740,
    -4505, -340), (3400, -2516, -4063)), 2, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0312 : BasePool := (.leaf ⟨((-935, 340, -5780), (1220,
    5735,
    140), (5660, -1180, -985)), 1, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0313 : BasePool := (.node gPool2p39_pool39_part_0311
    gPool2p39_pool39_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0314 : BasePool := (.node gPool2p39_pool39_part_0310
    gPool2p39_pool39_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0315 : BasePool := (.node gPool2p39_pool39_part_0307
    gPool2p39_pool39_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0316 : BasePool := (.node gPool2p39_pool39_part_0300
    gPool2p39_pool39_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0317 : BasePool := (.node gPool2p39_pool39_part_0285
    gPool2p39_pool39_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0318 : BasePool := (.leaf ⟨((5855, -40, 340), (40, -5705,
    -1360), (340, 1360,
    -5695)), 2, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0319 : BasePool := (.leaf ⟨((-1895, 3460, -4340), (340,
    -4505, -3740), (-5540, -1460,
    1255)), 1, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0320 : BasePool := (.node gPool2p39_pool39_part_0318
    gPool2p39_pool39_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0321 : BasePool := (.leaf ⟨((1535, -4480, 3460), (-1760,
    -3785, -4120), (5380, 40,
    -2335)), 2, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0322 : BasePool := (.leaf ⟨((-2637, -2790, -4434), (3834,
    2355, -3762), (3570, -4590,
    765)), 0, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0323 : BasePool := (.node gPool2p39_pool39_part_0321
    gPool2p39_pool39_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0324 : BasePool := (.node gPool2p39_pool39_part_0320
    gPool2p39_pool39_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0325 : BasePool := (.leaf ⟨((-4125, -1638, 3834), (-3510,
    4275, -1950),
    (-2250, -3666, -3987)), 0, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0326 : BasePool := (.leaf ⟨((2377, -4400, 3064), (5360,
    1865, -1480),
    (136, 3400, 4777)), 1, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0327 : BasePool := (.node gPool2p39_pool39_part_0325
    gPool2p39_pool39_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0328 : BasePool := (.leaf ⟨((-2201, -2732, -4700), (3820,
    -4385, 760),
    (-3868, -2776, 3425)), 1, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0329 : BasePool := (.leaf ⟨((-1535, -5660, -80), (5380,
    -1433, -1844),
    (1760, -556, 5567)), 1, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0330 : BasePool := (.node gPool2p39_pool39_part_0328
    gPool2p39_pool39_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0331 : BasePool := (.node gPool2p39_pool39_part_0327
    gPool2p39_pool39_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0332 : BasePool := (.node gPool2p39_pool39_part_0324
    gPool2p39_pool39_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0333 : BasePool := (.leaf ⟨((-5015, 544, 2992), (3040,
    745, 4960), (80, 5792, -919)), 1, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0334 : BasePool := (.leaf ⟨((-865, -100, -5800), (100,
    5863,
    -116),
    (5800, -116, -863)), 1, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0335 : BasePool := (.node gPool2p39_pool39_part_0333
    gPool2p39_pool39_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0336 : BasePool := (.leaf ⟨((-4505, -908, -3644), (340,
    5569, -1808),
    (3740, -1600, -4225)), 1, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0337 : BasePool := (.leaf ⟨((2329, 2380, -4828), (2828,
    3935, 3304), (4580,
    -3640, 415)), 2, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0338 : BasePool := (.node gPool2p39_pool39_part_0336
    gPool2p39_pool39_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0339 : BasePool := (.node gPool2p39_pool39_part_0335
    gPool2p39_pool39_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0340 : BasePool := (.leaf ⟨((-2215, 5420, 340), (4748,
    2111,
    -2720),
    (-2636, -752, -5185)), 2, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0341 : BasePool := (.leaf ⟨((-2945, 4060, -3040), (-3332,
    -4199, -2380),
    (-3824, 532, 4415)), 2, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0342 : BasePool := (.node gPool2p39_pool39_part_0340
    gPool2p39_pool39_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0343 : BasePool := (.leaf ⟨((1985, 2420, 4960), (-2860,
    -4057, 3124),
    (4720, -3476, -193)), 2, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0344 : BasePool := (.leaf ⟨((-1985, -2516, -4912), (2060,
    4505, -3140),
    (5120, -2788, -641)), 2, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0345 : BasePool := (.node gPool2p39_pool39_part_0343
    gPool2p39_pool39_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0346 : BasePool := (.node gPool2p39_pool39_part_0342
    gPool2p39_pool39_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0347 : BasePool := (.node gPool2p39_pool39_part_0339
    gPool2p39_pool39_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0348 : BasePool := (.node gPool2p39_pool39_part_0332
    gPool2p39_pool39_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0349 : BasePool := (.leaf ⟨((3895, 88, -4384),
    (-3160, -4009, -2888), (-3040, 4280, -2615)), 2, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0350 : BasePool := (.leaf ⟨((-385, 380, -5840),
    (-1700, 5593, 476), (5600, 1724, -257)), 2, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0351 : BasePool := (.node gPool2p39_pool39_part_0349
    gPool2p39_pool39_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0352 : BasePool := (.leaf ⟨((5215, 616, 2612),
    (-1160, 5665, 980), (-2420, -1388, 5159)), 2, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0353 : BasePool := (.leaf ⟨((985, 3580, -4540), (5660,
    -1537, 16), (-1180, -4384, -3713)), 2, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0354 : BasePool := (.node gPool2p39_pool39_part_0352
    gPool2p39_pool39_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0355 : BasePool := (.node gPool2p39_pool39_part_0351
    gPool2p39_pool39_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0356 : BasePool := (.leaf ⟨((3047, -3860,
    3196), (2740, 4415, 2720), (-4196, 80, 4097)), 4, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0357 : BasePool := (.leaf ⟨((1727, -2000, 5236),
    (-5600, -385, 1700), (-236, -5500, -2023)), 4, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0358 : BasePool := (.node gPool2p39_pool39_part_0356
    gPool2p39_pool39_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0359 : BasePool := (.leaf ⟨((4169, -2000,
    -3608), (208, 5225, -2656), (4120, 1760, 3785)), 4, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0360 : BasePool := (.leaf ⟨((2273, 4540, -2936),
    (5380, -2215, 740), (-536, -2980, -5023)), 4, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0361 : BasePool := (.node gPool2p39_pool39_part_0359
    gPool2p39_pool39_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0362 : BasePool := (.node gPool2p39_pool39_part_0358
    gPool2p39_pool39_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0363 : BasePool := (.node gPool2p39_pool39_part_0355
    gPool2p39_pool39_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0364 : BasePool := (.leaf ⟨((1225, -1240, 5600), (296,
    -5705, -1328), (5728, 560, -1129)), 4, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0365 : BasePool := (.leaf ⟨((-2975, 2408, -4444), (-3400,
    -4769, -308), (-3740, 2420, 3815)), 4, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0366 : BasePool := (.node gPool2p39_pool39_part_0364
    gPool2p39_pool39_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0367 : BasePool := (.leaf ⟨((-4249, 940, -3932), (-3668,
    -3295, 3176), (-1700, 4760, 2975)), 4, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0368 : BasePool := (.leaf ⟨((3059, 4370, 2438), (1610,
    -3565, 4370), (4738, -1610, -3059)), 1, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0369 : BasePool := (.node gPool2p39_pool39_part_0367
    gPool2p39_pool39_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0370 : BasePool := (.node gPool2p39_pool39_part_0366
    gPool2p39_pool39_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0371 : BasePool := (.leaf ⟨((-415, -5540, -1880), (-4580,
    -865, 3560), (-3640, 1720, -4265)), 4, 0, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0372 : BasePool := (.leaf ⟨((833, -1360, -5644), (544,
    5695,
    -1292), (5780, -340, 935)), 1, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0373 : BasePool := (.node gPool2p39_pool39_part_0371
    gPool2p39_pool39_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0374 : BasePool := (.leaf ⟨((5065, 2560, 1480), (-704,
    3895,
    -4328), (-2872, 3560, 3671)), 1, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0375 : BasePool := (.leaf ⟨((2327, 5120, -1664), (-5120,
    2665, 1040), (1664, 1040, 5527)), 2, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0376 : BasePool := (.node gPool2p39_pool39_part_0374
    gPool2p39_pool39_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0377 : BasePool := (.node gPool2p39_pool39_part_0373
    gPool2p39_pool39_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0378 : BasePool := (.node gPool2p39_pool39_part_0370
    gPool2p39_pool39_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0379 : BasePool := (.node gPool2p39_pool39_part_0363
    gPool2p39_pool39_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0380 : BasePool := (.node gPool2p39_pool39_part_0348
    gPool2p39_pool39_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0381 : BasePool := (.node gPool2p39_pool39_part_0317
    gPool2p39_pool39_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0382 : BasePool := (.leaf ⟨((-3743, -1976, -4060),
    (-3976,
    -1057,
    4180), (-2140, 5420, -665)), 2, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0383 : BasePool := (.leaf ⟨((-2335, 5372, -296), (5380,
    2329, -172),
    (-40, -340, -5855)), 2, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0384 : BasePool := (.node gPool2p39_pool39_part_0382
    gPool2p39_pool39_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0385 : BasePool := (.leaf ⟨((-2881, -80, -5108), (3392,
    -4415, -1844),
    (-3820, -3860, 2215)), 4, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0386 : BasePool := (.leaf ⟨((-425, 4760, -3400), (5224,
    -1225, -2368),
    (-2632, -3200, -4151)), 4, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0387 : BasePool := (.node gPool2p39_pool39_part_0385
    gPool2p39_pool39_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0388 : BasePool := (.node gPool2p39_pool39_part_0384
    gPool2p39_pool39_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0389 : BasePool := (.leaf ⟨((5815, -520, 560), (-520,
    457,
    5824), (-560, -5824, 407)), 4, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0390 : BasePool := (.leaf ⟨((935, 3796, 4372), (-340,
    -4385,
    3880),
    (5780, -872, -479)), 4, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0391 : BasePool := (.node gPool2p39_pool39_part_0389
    gPool2p39_pool39_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0392 : BasePool := (.leaf ⟨((4669, 1150, 3358), (230,
    -5635,
    1610),
    (3542, -1150, -4531)), 1, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0393 : BasePool := (.leaf ⟨((-935, -1292, -5644), (-340,
    -5695, 1360),
    (-5780, 544, 833)), 2, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0394 : BasePool := (.node gPool2p39_pool39_part_0392
    gPool2p39_pool39_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0395 : BasePool := (.node gPool2p39_pool39_part_0391
    gPool2p39_pool39_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0396 : BasePool := (.node gPool2p39_pool39_part_0388
    gPool2p39_pool39_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0397 : BasePool := (.leaf ⟨((-535, 80, -5840), (3440,
    -4735, -380), (-4720, -3460, 385)), 2, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0398 : BasePool := (.leaf ⟨((-4505, -3740, 340), (-2060,
    2905,
    4660), (-3140, 3460, -3545)), 1, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0399 : BasePool := (.node gPool2p39_pool39_part_0397
    gPool2p39_pool39_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0400 : BasePool := (.leaf ⟨((-3645, -4410, -1290), (3798,
    -1965, -4014), (2586, -3330, 4077)), 0, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0401 : BasePool := (.leaf ⟨((-2431, -4420, -2992), (1508,
    2585, -5044), (5120, -2860, 65)), 1, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0402 : BasePool := (.node gPool2p39_pool39_part_0400
    gPool2p39_pool39_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0403 : BasePool := (.node gPool2p39_pool39_part_0399
    gPool2p39_pool39_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0404 : BasePool := (.leaf ⟨((4903, 3196, -380),
    (-2404, 4097, 3440), (2140, -2720, 4735)), 1, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0405 : BasePool := (.leaf ⟨((-5855, -248, 236), (-40,
    4511, 3748), (-340, 3740, -4505)), 2, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0406 : BasePool := (.node gPool2p39_pool39_part_0404
    gPool2p39_pool39_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0407 : BasePool := (.leaf ⟨((-5503, 700, -1904),
    (-1820, -4135, 3740), (-896, 4100, 4097)), 4, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0408 : BasePool := (.leaf ⟨((-4199, -4060, -532), (3332,
    -2945, -3824), (2380, -3040, 4415)), 4, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0409 : BasePool := (.node gPool2p39_pool39_part_0407
    gPool2p39_pool39_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0410 : BasePool := (.node gPool2p39_pool39_part_0406
    gPool2p39_pool39_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0411 : BasePool := (.node gPool2p39_pool39_part_0403
    gPool2p39_pool39_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0412 : BasePool := (.node gPool2p39_pool39_part_0396
    gPool2p39_pool39_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0413 : BasePool := (.leaf ⟨((2585, 2860, 4420), (-5044,
    -65,
    2992), (1508, -5120, 2431)), 4, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0414 : BasePool := (.leaf ⟨((3895,
    4184, -1312), (3160, -3895, -3040), (-3040, 1312, -4841)), 4, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0415 : BasePool := (.node gPool2p39_pool39_part_0413
    gPool2p39_pool39_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0416 : BasePool := (.leaf ⟨((4225, -4000, -740), (-1600,
    -2615, 5000), (-3740, -3400, -2975)), 3, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0417 : BasePool := (.leaf ⟨((-1965, -18, -5526), (-5490,
    675, 1950), (630, 5826, -243)), 0, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0418 : BasePool := (.node gPool2p39_pool39_part_0416
    gPool2p39_pool39_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0419 : BasePool := (.node gPool2p39_pool39_part_0415
    gPool2p39_pool39_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0420 : BasePool := (.leaf ⟨((2977, -4940, 1064), (4940,
    2585, -1820), (1064, 1820, 5473)), 2, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0421 : BasePool := (.leaf ⟨((425, 4760, 3400), (-1064,
    3415,
    -4648), (-5752, -280, 1111)), 2, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0422 : BasePool := (.node gPool2p39_pool39_part_0420
    gPool2p39_pool39_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0423 : BasePool := (.leaf ⟨((-457, 5576, -1760), (5176,
    1207, 2480), (2720, -1360, -5015)), 2, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0424 : BasePool := (.leaf ⟨((415,
    -5660, -1480), (5540, 857, -1724), (1880, -1276, 5407)), 2, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0425 : BasePool := (.node gPool2p39_pool39_part_0423
    gPool2p39_pool39_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0426 : BasePool := (.node gPool2p39_pool39_part_0422
    gPool2p39_pool39_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0427 : BasePool := (.node gPool2p39_pool39_part_0419
    gPool2p39_pool39_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0428 : BasePool := (.leaf ⟨((2585, 2860, -4420), (-5044,
    -65, -2992), (-1508, 5120, 2431)), 3, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0429 : BasePool := (.leaf ⟨((-1249, 4840, 3068), (4568,
    -1055, 3524), (3460, 3140, -3545)), 3, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0430 : BasePool := (.node gPool2p39_pool39_part_0428
    gPool2p39_pool39_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0431 : BasePool := (.leaf ⟨((2431, 560, 5308), (3808,
    3905,
    -2156), (-3740, 4340, 1255)), 3, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0432 : BasePool := (.leaf ⟨((2881,
    3392, 3820), (80, -4415, 3860), (5108, -1844, -2215)), 3, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0433 : BasePool := (.node gPool2p39_pool39_part_0431
    gPool2p39_pool39_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0434 : BasePool := (.node gPool2p39_pool39_part_0430
    gPool2p39_pool39_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0435 : BasePool := (.leaf ⟨((-3145, 1768, -4624), (3560,
    -2999, -3568), (-3440, -4720, 535)), 3, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0436 : BasePool := (.leaf ⟨((4301, -782, -3910), (3818,
    -851, 4370), (-1150, -5750, -115)), 3, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0437 : BasePool := (.node gPool2p39_pool39_part_0435
    gPool2p39_pool39_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0438 : BasePool := (.leaf ⟨((-2713, -3484, -3860), (4316,
    -3937, 520), (-2900, -2600, 4385)), 2, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0439 : BasePool := (.leaf ⟨((-65, 5360, 2380), (-4576,
    -1535, 3332), (3668, -1820, 4199)), 3, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0440 : BasePool := (.node gPool2p39_pool39_part_0438
    gPool2p39_pool39_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0441 : BasePool := (.node gPool2p39_pool39_part_0437
    gPool2p39_pool39_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0442 : BasePool := (.node gPool2p39_pool39_part_0434
    gPool2p39_pool39_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0443 : BasePool := (.node gPool2p39_pool39_part_0427
    gPool2p39_pool39_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0444 : BasePool := (.node gPool2p39_pool39_part_0412
    gPool2p39_pool39_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0445 : BasePool := (.leaf ⟨((5287, 2516, 340), (2516,
    -5087,
    -1480), (-340, 1480,
    -5665)), 3, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0446 : BasePool := (.leaf ⟨((415, -3304, 4828), (3640,
    3935,
    2380), (-4580, 2828, 2329)),
    3, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0447 : BasePool := (.node gPool2p39_pool39_part_0445
    gPool2p39_pool39_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0448 : BasePool := (.leaf ⟨((-3415, -3640, -3080), (280,
    -3935, 4340), (-4760, 2380, 2465)),
    2, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0449 : BasePool := (.leaf ⟨((-5661, -102, -1530), (1398,
    2061, -5310), (630, -5490, -1965)), 0, 4,
    12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0450 : BasePool := (.node gPool2p39_pool39_part_0448
    gPool2p39_pool39_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0451 : BasePool := (.node gPool2p39_pool39_part_0447
    gPool2p39_pool39_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0452 : BasePool := (.leaf ⟨((4029, 2790, 3222), (1530,
    -5085, 2490), (3978, -870,
    -4221)), 0, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0453 : BasePool := (.leaf ⟨((243, 1950, 5526), (5826,
    -675,
    -18), (630, 5490, -1965)), 0,
    3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0454 : BasePool := (.node gPool2p39_pool39_part_0452
    gPool2p39_pool39_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0455 : BasePool := (.leaf ⟨((4029, 3978, 1530), (-3222,
    4221, -2490), (-2790, 870, 5085)), 0,
    4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0456 : BasePool := (.leaf ⟨((-5017, -2140, 2156), (-700,
    4865, 3200), (-2956, 2480, -4417)), 1, 3, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0457 : BasePool := (.node gPool2p39_pool39_part_0455
    gPool2p39_pool39_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0458 : BasePool := (.node gPool2p39_pool39_part_0454
    gPool2p39_pool39_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0459 : BasePool := (.node gPool2p39_pool39_part_0451
    gPool2p39_pool39_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0460 : BasePool := (.leaf ⟨((3967, -740, -4256), (-1220,
    -5735, -140), (-4144, 980,
    -4033)), 1, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0461 : BasePool := (.leaf ⟨((-425, 760, 5800), (-5576,
    1705,
    -632), (-1768, -5560, 599)),
    1, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0462 : BasePool := (.node gPool2p39_pool39_part_0460
    gPool2p39_pool39_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0463 : BasePool := (.leaf ⟨((5185, 2320, -1460), (1088,
    -4609, -3460), (-2516, 2788,
    -4505)), 1, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0464 : BasePool := (.leaf ⟨((5759, -220, -1088), (388,
    5785,
    884), (1040, -940, 5695)),
    2, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0465 : BasePool := (.node gPool2p39_pool39_part_0463
    gPool2p39_pool39_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0466 : BasePool := (.node gPool2p39_pool39_part_0462
    gPool2p39_pool39_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0467 : BasePool := (.leaf ⟨((1225, 1240, 5600), (-296,
    -5705, 1328), (5728, -560,
    -1129)), 2, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0468 : BasePool := (.leaf ⟨((-703, 704, -5780), (5296,
    2497,
    -340), (2420, -5260, -935)),
    2, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0469 : BasePool := (.node gPool2p39_pool39_part_0467
    gPool2p39_pool39_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0470 : BasePool := (.leaf ⟨((799, -3332, 4760), (700,
    4825,
    3260), (-5768, 124, 1055)), 2,
    4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0471 : BasePool := (.leaf ⟨((-4057, 3476, -2420), (-3124,
    -193, 4960), (2860, 4720, 1985)), 2, 4, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0472 : BasePool := (.node gPool2p39_pool39_part_0470
    gPool2p39_pool39_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0473 : BasePool := (.node gPool2p39_pool39_part_0469
    gPool2p39_pool39_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0474 : BasePool := (.node gPool2p39_pool39_part_0466
    gPool2p39_pool39_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0475 : BasePool := (.node gPool2p39_pool39_part_0459
    gPool2p39_pool39_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0476 : BasePool := (.leaf ⟨((5527, -1936, 320), (1136,
    2377,
    -5240), (1600,
    5000, 2615)), 4, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0477 : BasePool := (.leaf ⟨((961, 4652, 3440), (3700,
    -3175,
    3260), (4448, 1636,
    -3455)), 4, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0478 : BasePool := (.node gPool2p39_pool39_part_0476
    gPool2p39_pool39_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0479 : BasePool := (.leaf ⟨((-5735, -620, 1060), (-1228,
    2879, -4960), (4, -5072,
    -2945)), 1, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0480 : BasePool := (.leaf ⟨((935, 3740, 4420), (2140,
    3937,
    -3784), (-5380, 2216, -737)),
    2, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0481 : BasePool := (.node gPool2p39_pool39_part_0479
    gPool2p39_pool39_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0482 : BasePool := (.node gPool2p39_pool39_part_0478
    gPool2p39_pool39_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0483 : BasePool := (.leaf ⟨((-5175, -2208, 1656), (0,
    -3519,
    -4692), (2760, -4140,
    3105)), 0, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0484 : BasePool := (.leaf ⟨((-5635, 1610, -230), (782,
    1955,
    -5474), (-1426, -5290,
    -2093)), 2, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0485 : BasePool := (.node gPool2p39_pool39_part_0483
    gPool2p39_pool39_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0486 : BasePool := (.leaf ⟨((-4265, -3560, -1880),
    (-1720,
    -865, 5540), (-3640,
    4580, -415)), 1, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0487 : BasePool := (.leaf ⟨((5785, -620, 740), (-740,
    -5735,
    980), (620, -1060,
    -5735)), 2, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0488 : BasePool := (.node gPool2p39_pool39_part_0486
    gPool2p39_pool39_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0489 : BasePool := (.node gPool2p39_pool39_part_0485
    gPool2p39_pool39_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0490 : BasePool := (.node gPool2p39_pool39_part_0482
    gPool2p39_pool39_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0491 : BasePool := (.leaf ⟨((-5665, -980, 1160), (-340,
    5185,
    2720), (-1480, 2560, -5065)), 3, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0492 : BasePool := (.leaf ⟨((-5375, 2240, 700), (2240,
    4375,
    3200),
    (700, 3200, -4865)), 3, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0493 : BasePool := (.node gPool2p39_pool39_part_0491
    gPool2p39_pool39_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0494 : BasePool := (.leaf ⟨((-3415, -3080, -3640), (4760,
    -2465,
    -2380), (-280, -4340, 3935)), 3, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0495 : BasePool := (.leaf ⟨((-5215, -2420, -1160),
    (-2060,
    1985,
    5120), (-1720, 4960, -2615)), 4, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0496 : BasePool := (.node gPool2p39_pool39_part_0494
    gPool2p39_pool39_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0497 : BasePool := (.node gPool2p39_pool39_part_0493
    gPool2p39_pool39_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0498 : BasePool := (.leaf ⟨((4275, 3150, -2490),
    (-2754, 4947, 1530), (2922, 54, 5085)), 0, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0499 : BasePool := (.leaf ⟨((4513, -3020, -2216), (3700,
    4135, 1900), (584, -2860, 5087)), 1, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0500 : BasePool := (.node gPool2p39_pool39_part_0498
    gPool2p39_pool39_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0501 : BasePool := (.leaf ⟨((-457, -5824, -520), (5824,
    -407, -560), (520, -560, 5815)), 1, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0502 : BasePool := (.leaf ⟨((3367, 4444, -1820), (-1444,
    -1183,
    -5560), (-4580, 3640, 415)), 1, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0503 : BasePool := (.node gPool2p39_pool39_part_0501
    gPool2p39_pool39_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0504 : BasePool := (.node gPool2p39_pool39_part_0500
    gPool2p39_pool39_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0505 : BasePool := (.node gPool2p39_pool39_part_0497
    gPool2p39_pool39_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0506 : BasePool := (.node gPool2p39_pool39_part_0490
    gPool2p39_pool39_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0507 : BasePool := (.node gPool2p39_pool39_part_0475
    gPool2p39_pool39_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0508 : BasePool := (.node gPool2p39_pool39_part_0444
    gPool2p39_pool39_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0509 : BasePool := (.node gPool2p39_pool39_part_0381
    gPool2p39_pool39_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39_part_0510 : BasePool := (.node gPool2p39_pool39_part_0254
    gPool2p39_pool39_part_0509)

/-- Generated certificate root. -/
noncomputable def pool39 : BasePool := gPool2p39_pool39_part_0510

theorem pool39_ok : poolValid 17 23 dirs17 dirs23 pool39 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
