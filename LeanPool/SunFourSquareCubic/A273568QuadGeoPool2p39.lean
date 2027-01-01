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
noncomputable abbrev gPool2p39_pool39Part0000 : BasePool := (.leaf ⟨((989, -5750, 598), (2530,
    -115,
    -5290), (5198, 1150, 2461)), 4, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0001 : BasePool := (.leaf ⟨((1865, 5360, -1480), (80,
    1535,
    5660),
    (5560, -1820, 415)), 1, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0002 : BasePool := (.node gPool2p39_pool39Part0000
    gPool2p39_pool39Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0003 : BasePool := (.leaf ⟨((5015, 2720, 1360), (1760,
    -4735, 2980),
    (2480, -2140, -4865)), 2, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0004 : BasePool := (.leaf ⟨((-3145, -3440, -3560),
    (-1360,
    -3455, 4540),
    (-4760, 3260, 1055)), 4, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0005 : BasePool := (.node gPool2p39_pool39Part0003
    gPool2p39_pool39Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0006 : BasePool := (.node gPool2p39_pool39Part0002
    gPool2p39_pool39Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0007 : BasePool := (.leaf ⟨((1155, -4410, 3690), (-1926,
    -3843, -3990), (5418, -426, -2205)), 0, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0008 : BasePool := (.leaf ⟨((5571, 1722, -630), (-1722,
    4221,
    -3690), (-630, 3690, 4515)), 0, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0009 : BasePool := (.node gPool2p39_pool39Part0007
    gPool2p39_pool39Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0010 : BasePool := (.leaf ⟨((-5471, 1972, 760), (2060,
    4505,
    3140), (472, 3196, -4895)), 1, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0011 : BasePool := (.leaf ⟨((767, -5680, 1244), (5120,
    65,
    -2860),
    (2756, 1460, 4967)), 1, 3, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0012 : BasePool := (.node gPool2p39_pool39Part0010
    gPool2p39_pool39Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0013 : BasePool := (.node gPool2p39_pool39Part0009
    gPool2p39_pool39Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0014 : BasePool := (.node gPool2p39_pool39Part0006
    gPool2p39_pool39Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0015 : BasePool := (.leaf ⟨((-551, -2900, 5068),
    (-5332, -1825, -1624), (2380, -4760, -2465)), 1, 3, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0016 : BasePool := (.leaf ⟨((-4711, -3052, 1700),
    (-2900, 1825, -4760), (1948, -4664, -2975)), 1, 4, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0017 : BasePool := (.node gPool2p39_pool39Part0015
    gPool2p39_pool39Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0018 : BasePool := (.leaf ⟨((-4825, -1900,
    -2740), (-3028, 479, 5000), (-1396, 5528, -1375)), 1, 4, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0019 : BasePool := (.leaf ⟨((1225, -4760,
    3200), (5224, -425, -2632), (2368, 3400, 4151)), 2, 3, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0020 : BasePool := (.node gPool2p39_pool39Part0018
    gPool2p39_pool39Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0021 : BasePool := (.node gPool2p39_pool39Part0017
    gPool2p39_pool39Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0022 : BasePool := (.leaf ⟨((-1601, 5068, 2480), (-5420,
    -665, -2140), (-1568, -2876, 4865)), 2, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0023 : BasePool := (.leaf ⟨((767, 1244, 5680), (2756,
    4967,
    -1460), (-5120, 2860, 65)), 2, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0024 : BasePool := (.node gPool2p39_pool39Part0022
    gPool2p39_pool39Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0025 : BasePool := (.leaf ⟨((-865, 5800, 100), (-5800,
    -863,
    -116), (-100, -116, 5863)), 4, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0026 : BasePool := (.leaf ⟨((5015,
    928, 2896), (2720, 1129, -5072), (-1360, 5680, 535)), 4, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0027 : BasePool := (.node gPool2p39_pool39Part0025
    gPool2p39_pool39Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0028 : BasePool := (.node gPool2p39_pool39Part0024
    gPool2p39_pool39Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0029 : BasePool := (.node gPool2p39_pool39Part0021
    gPool2p39_pool39Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0030 : BasePool := (.node gPool2p39_pool39Part0014
    gPool2p39_pool39Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0031 : BasePool := (.leaf ⟨((-2215, 3860, -3820), (-2980,
    2585, 4340), (4540, 3580, 985)), 1, 0, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0032 : BasePool := (.leaf ⟨((765, -4590, 3570), (3990,
    -2205, -3690), (4230, 2910, 2835)), 0, 0, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0033 : BasePool := (.node gPool2p39_pool39Part0031
    gPool2p39_pool39Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0034 : BasePool := (.leaf ⟨((-425, 2632, 5224), (-3400,
    4151, -2368), (-4760, -3200, 1225)), 1, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0035 : BasePool := (.leaf ⟨((-793, 5500, 1876), (-4900,
    385,
    -3200), (-3124, -2000, 4543)), 4, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0036 : BasePool := (.node gPool2p39_pool39Part0034
    gPool2p39_pool39Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0037 : BasePool := (.node gPool2p39_pool39Part0033
    gPool2p39_pool39Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0038 : BasePool := (.leaf ⟨((-5849, 340, 268), (268,
    5695,
    -1376), (-340, -1360, -5695)), 1, 2, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0039 : BasePool := (.leaf ⟨((-1375, 2740, -5000), (5260,
    -1375, -2200), (-2200, -5000, -2135)), 4, 0, 10,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0040 : BasePool := (.node gPool2p39_pool39Part0038
    gPool2p39_pool39Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0041 : BasePool := (.leaf ⟨((5229, -1290, -2322), (-1290,
    -5715, 270), (-2322, 270, -5379)), 0, 3,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0042 : BasePool := (.leaf ⟨((-4895, 1540, -2840), (1276,
    -3815, -4268), (-2968, -4180, 2849)), 1, 3, 10,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0043 : BasePool := (.node gPool2p39_pool39Part0041
    gPool2p39_pool39Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0044 : BasePool := (.node gPool2p39_pool39Part0040
    gPool2p39_pool39Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0045 : BasePool := (.node gPool2p39_pool39Part0037
    gPool2p39_pool39Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0046 : BasePool := (.leaf ⟨((-1535, 4576, -3332), (-5360,
    -65, 2380), (1820, 3668,
    4199)), 1, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0047 : BasePool := (.leaf ⟨((4265, 3560, 1880), (-1880,
    4183, -3656), (-3560, 2056, 4183)),
    1, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0048 : BasePool := (.node gPool2p39_pool39Part0046
    gPool2p39_pool39Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0049 : BasePool := (.leaf ⟨((-3127, -1480, -4736), (1480,
    5065, -2560), (4736, -2560,
    -2327)), 2, 2, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0050 : BasePool := (.leaf ⟨((-1313, -2284, 5240), (5716,
    -487, 1220), (-40, 5380, 2335)),
    4, 1, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0051 : BasePool := (.node gPool2p39_pool39Part0049
    gPool2p39_pool39Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0052 : BasePool := (.node gPool2p39_pool39Part0048
    gPool2p39_pool39Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0053 : BasePool := (.leaf ⟨((1921, 2720, -4828), (1328,
    4735, 3196), (5380, -2140,
    935)), 4, 3, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0054 : BasePool := (.leaf ⟨((1855, 1904, 5228), (-2560,
    5185, -980), (-4940, -1972, 2471)),
    4, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0055 : BasePool := (.node gPool2p39_pool39Part0053
    gPool2p39_pool39Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0056 : BasePool := (.leaf ⟨((935, 5780, -340), (-2420,
    703,
    5296), (5260, -704, 2497)), 1,
    6, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0057 : BasePool := (.leaf ⟨((-4415, -3728, -1004),
    (-2720,
    1921, 4828), (-2740, 4100, -3175)), 1, 5,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0058 : BasePool := (.node gPool2p39_pool39Part0056
    gPool2p39_pool39Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0059 : BasePool := (.node gPool2p39_pool39Part0055
    gPool2p39_pool39Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0060 : BasePool := (.node gPool2p39_pool39Part0052
    gPool2p39_pool39Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0061 : BasePool := (.node gPool2p39_pool39Part0045
    gPool2p39_pool39Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0062 : BasePool := (.node gPool2p39_pool39Part0030
    gPool2p39_pool39Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0063 : BasePool := (.leaf ⟨((2905, -3460, 3740), (4660,
    3545,
    -340), (-2060, 3140, 4505)), 4, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0064 : BasePool := (.leaf ⟨((-4711, 1700, 3052), (1948,
    -2975, 4664),
    (2900, 4760, 1825)), 2, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0065 : BasePool := (.node gPool2p39_pool39Part0063
    gPool2p39_pool39Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0066 : BasePool := (.leaf ⟨((-4385, 2900, 2600), (1580,
    4903, -2804),
    (-3560, -1396, -4447)), 4, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0067 : BasePool := (.leaf ⟨((-793, 4900, 3124), (-5500,
    385,
    -2000),
    (-1876, -3200, 4543)), 4, 3, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0068 : BasePool := (.node gPool2p39_pool39Part0066
    gPool2p39_pool39Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0069 : BasePool := (.node gPool2p39_pool39Part0065
    gPool2p39_pool39Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0070 : BasePool := (.leaf ⟨((3455, 3260, 3440), (4540,
    -1055, -3560), (-1360, 4760, -3145)), 1, 0, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0071 : BasePool := (.leaf ⟨((5185, 1460, 2320), (2380,
    65,
    -5360), (-1360, 5680, -535)), 3, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0072 : BasePool := (.node gPool2p39_pool39Part0070
    gPool2p39_pool39Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0073 : BasePool := (.leaf ⟨((-2945, 3040, -4060), (4960,
    745, -3040), (-1060, -4960, -2945)), 2, 0, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0074 : BasePool := (.leaf ⟨((-1225, -4760, -3200),
    (-1240,
    -2975, 4900), (-5600, 1700, -385)), 4, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0075 : BasePool := (.node gPool2p39_pool39Part0073
    gPool2p39_pool39Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0076 : BasePool := (.node gPool2p39_pool39Part0072
    gPool2p39_pool39Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0077 : BasePool := (.node gPool2p39_pool39Part0069
    gPool2p39_pool39Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0078 : BasePool := (.leaf ⟨((-5015,
    -2480, -1760), (-1360, 4865, -2980), (2720, -2140, -4735)), 1, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0079 : BasePool := (.leaf ⟨((3785, 40,
    4480), (-4120, 2335, 3460), (-1760, -5380, 1535)), 4, 0, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0080 : BasePool := (.node gPool2p39_pool39Part0078
    gPool2p39_pool39Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0081 : BasePool := (.leaf ⟨((2397,
    -270, 5346), (-2754, -5085, 978), (4590, -2910, -2205)), 0, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0082 : BasePool := (.leaf ⟨((-2205, -4590,
    -2910), (558, -3315, 4806), (-5406, 1530, 1683)), 0, 3, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0083 : BasePool := (.node gPool2p39_pool39Part0081
    gPool2p39_pool39Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0084 : BasePool := (.node gPool2p39_pool39Part0080
    gPool2p39_pool39Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0085 : BasePool := (.leaf ⟨((2355,
    -522, -5346), (810, 5805, -210), (5310, -654, 2403)), 0, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0086 : BasePool := (.leaf ⟨((1005, 3510,
    -4590), (-54, -4653, -3570), (-5778, 654, -765)), 0, 4, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0087 : BasePool := (.node gPool2p39_pool39Part0085
    gPool2p39_pool39Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0088 : BasePool := (.leaf ⟨((-5695, -340,
    -1360), (-1396, 1895, 5372), (128, 5540, -1921)), 1, 2, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0089 : BasePool := (.leaf ⟨((5023, 2980, -536),
    (-740, 2215, 5380), (2936, -4540, 2273)), 1, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0090 : BasePool := (.node gPool2p39_pool39Part0088
    gPool2p39_pool39Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0091 : BasePool := (.node gPool2p39_pool39Part0087
    gPool2p39_pool39Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0092 : BasePool := (.node gPool2p39_pool39Part0084
    gPool2p39_pool39Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0093 : BasePool := (.node gPool2p39_pool39Part0077
    gPool2p39_pool39Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0094 : BasePool := (.leaf ⟨((5855, -340, -40), (236,
    4505,
    -3748), (248, 3740, 4511)), 1, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0095 : BasePool := (.leaf ⟨((-3553, -3400, -3196), (760,
    -4385, 3820), (-4604, 1900, 3097)), 1, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0096 : BasePool := (.node gPool2p39_pool39Part0094
    gPool2p39_pool39Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0097 : BasePool := (.leaf ⟨((479, -1900, 5528), (-3028,
    -4825, -1396), (5000, -2740, -1375)), 1, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0098 : BasePool := (.leaf ⟨((-2849, -4268, -2840), (4180,
    -3815, 1540), (-2968, -1276, 4895)), 1, 4, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0099 : BasePool := (.node gPool2p39_pool39Part0097
    gPool2p39_pool39Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0100 : BasePool := (.node gPool2p39_pool39Part0096
    gPool2p39_pool39Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0101 : BasePool := (.leaf ⟨((5735, 1220, 140), (-1148,
    5089,
    2680), (436, -2648, 5215)), 1, 4, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0102 : BasePool := (.leaf ⟨((1985, 5420, 1040), (-5492,
    1831, 940), (544, -1292, 5695)), 1, 4, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0103 : BasePool := (.node gPool2p39_pool39Part0101
    gPool2p39_pool39Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0104 : BasePool := (.leaf ⟨((4505, -340, 3740), (3532,
    -1601, -4400), (1276, 5632, -1025)), 1, 4, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0105 : BasePool := (.leaf ⟨((5527, -1136, 1600), (1936,
    2377, -5000), (320, 5240, 2615)), 1, 4, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0106 : BasePool := (.node gPool2p39_pool39Part0104
    gPool2p39_pool39Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0107 : BasePool := (.node gPool2p39_pool39Part0103
    gPool2p39_pool39Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0108 : BasePool := (.node gPool2p39_pool39Part0100
    gPool2p39_pool39Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0109 : BasePool := (.leaf ⟨((4097, -3196, 2720), (4196,
    3047, -2740), (80, 3860, 4415)), 1, 4, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0110 : BasePool := (.leaf ⟨((2399, -2632, -4660), (1720,
    5215, -2060), (5068, -524, 2905)), 1, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0111 : BasePool := (.node gPool2p39_pool39Part0109
    gPool2p39_pool39Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0112 : BasePool := (.leaf ⟨((2303, -604, 5360), (-3004,
    4697, 1820), (-4480, -3460, 1535)), 1, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0113 : BasePool := (.leaf ⟨((3935, -3304, 2828), (3640,
    415,
    -4580), (2380, 4828, 2329)), 1, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0114 : BasePool := (.node gPool2p39_pool39Part0112
    gPool2p39_pool39Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0115 : BasePool := (.node gPool2p39_pool39Part0111
    gPool2p39_pool39Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0116 : BasePool := (.leaf ⟨((2945, 4868, 1424), (-1060,
    2201, -5332), (-4960, 2420, 1985)), 1, 5, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0117 : BasePool := (.leaf ⟨((-5855, -236, -248), (340,
    -4505, -3740), (-40, -3748, 4511)), 1, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0118 : BasePool := (.node gPool2p39_pool39Part0116
    gPool2p39_pool39Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0119 : BasePool := (.leaf ⟨((-4375, -1216, -3712), (2240,
    3785, -3880), (3200, -4312, -2359)), 1, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0120 : BasePool := (.leaf ⟨((-665, -2876, 5068), (-2140,
    4865, 2480), (-5420, -1568, -1601)), 1, 6, 10,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0121 : BasePool := (.node gPool2p39_pool39Part0119
    gPool2p39_pool39Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0122 : BasePool := (.node gPool2p39_pool39Part0118
    gPool2p39_pool39Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0123 : BasePool := (.node gPool2p39_pool39Part0115
    gPool2p39_pool39Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0124 : BasePool := (.node gPool2p39_pool39Part0108
    gPool2p39_pool39Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0125 : BasePool := (.node gPool2p39_pool39Part0093
    gPool2p39_pool39Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0126 : BasePool := (.node gPool2p39_pool39Part0062
    gPool2p39_pool39Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0127 : BasePool := (.leaf ⟨((4135, -788, 4084), (-3020,
    3391, 3712), (-2860, -4720, 1985)), 1, 6, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0128 : BasePool := (.leaf ⟨((-289, -952, -5780), (-5320,
    2465,
    -140), (2452, 5236, -985)), 2, 1, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0129 : BasePool := (.node gPool2p39_pool39Part0127
    gPool2p39_pool39Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0130 : BasePool := (.leaf ⟨((-1601, -1568, 5420), (-2480,
    -4865,
    -2140), (5068, -2876, 665)), 2, 1, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0131 : BasePool := (.leaf ⟨((-1367, 4120, 3944), (3560,
    3785, -2720),
    (-4456, 1760, -3383)), 2, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0132 : BasePool := (.node gPool2p39_pool39Part0130
    gPool2p39_pool39Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0133 : BasePool := (.node gPool2p39_pool39Part0129
    gPool2p39_pool39Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0134 : BasePool := (.leaf ⟨((-4249, -2980, -2732),
    (-3268,
    4865, -224), (2380, 1360, -5185)), 2, 2, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0135 : BasePool := (.leaf ⟨((1319, -4660, -3308), (-5492,
    -95,
    -2056), (1580, 3560, -4385)), 2, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0136 : BasePool := (.node gPool2p39_pool39Part0134
    gPool2p39_pool39Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0137 : BasePool := (.leaf ⟨((3839, 4400, -548), (352,
    -1025,
    -5764), (-4420, 3740, -935)), 2, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0138 : BasePool := (.leaf ⟨((-935, -3740, -4420), (2756,
    -4225,
    2992), (-5092, -1600, 2431)), 2, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0139 : BasePool := (.node gPool2p39_pool39Part0137
    gPool2p39_pool39Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0140 : BasePool := (.node gPool2p39_pool39Part0136
    gPool2p39_pool39Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0141 : BasePool := (.node gPool2p39_pool39Part0133
    gPool2p39_pool39Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0142 : BasePool := (.leaf ⟨((-3481, -4540,
    -1292), (4708, -3455, -544), (-340, -1360, 5695)), 2, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0143 : BasePool := (.leaf ⟨((-5471, 760, -1972),
    (-472, 4895, 3196), (2060, 3140, -4505)), 2, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0144 : BasePool := (.node gPool2p39_pool39Part0142
    gPool2p39_pool39Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0145 : BasePool := (.leaf ⟨((1759, 3820, 4088),
    (-5588, 985, 1484), (280, -4340, 3935)), 2, 3, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0146 : BasePool := (.leaf ⟨((2999, 3560, 3568), (1768,
    3145, -4624), (-4720, 3440, 535)), 2, 3, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0147 : BasePool := (.node gPool2p39_pool39Part0145
    gPool2p39_pool39Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0148 : BasePool := (.node gPool2p39_pool39Part0144
    gPool2p39_pool39Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0149 : BasePool := (.leaf ⟨((-2471, -980, 5228),
    (-1972, -5185, -1904), (4940, -2560, 1855)), 2, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0150 : BasePool := (.leaf ⟨((5503, -1820, 896), (-700,
    -4135, -4100), (1904, 3740, -4097)), 2, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0151 : BasePool := (.node gPool2p39_pool39Part0149
    gPool2p39_pool39Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0152 : BasePool := (.leaf ⟨((5287, -2060, 1484),
    (2380, 5215, -1240), (-884, 1720, 5537)), 2, 3, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0153 : BasePool := (.leaf ⟨((-2777, 1636, -4900),
    (-3836, 3073, 3200), (3460, 4720, -385)), 2, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0154 : BasePool := (.node gPool2p39_pool39Part0152
    gPool2p39_pool39Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0155 : BasePool := (.node gPool2p39_pool39Part0151
    gPool2p39_pool39Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0156 : BasePool := (.node gPool2p39_pool39Part0148
    gPool2p39_pool39Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0157 : BasePool := (.node gPool2p39_pool39Part0141
    gPool2p39_pool39Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0158 : BasePool := (.leaf ⟨((3383, 4256, 2200), (544,
    -3017,
    5000), (4760, -2680, -2135)), 2, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0159 : BasePool := (.leaf ⟨((665,
    740, -5780), (-1540, 5633, 544), (5620, 1456, 833)), 2, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0160 : BasePool := (.node gPool2p39_pool39Part0158
    gPool2p39_pool39Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0161 : BasePool := (.leaf ⟨((-425,
    -5576, -1768), (-5240, -425, 2600), (-2600, 1768, -4951)), 2, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0162 : BasePool := (.leaf ⟨((1895, 5372,
    1396), (5540, -1921, -128), (340, 1360, -5695)), 2, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0163 : BasePool := (.node gPool2p39_pool39Part0161
    gPool2p39_pool39Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0164 : BasePool := (.node gPool2p39_pool39Part0160
    gPool2p39_pool39Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0165 : BasePool := (.leaf ⟨((-3455, 544, -4708), (-1360,
    -5695, 340), (-4540, 1292, 3481)), 2, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0166 : BasePool := (.leaf ⟨((-1985, 4912, 2516), (-5120,
    -641, -2788), (-2060, -3140, 4505)), 2, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0167 : BasePool := (.node gPool2p39_pool39Part0165
    gPool2p39_pool39Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0168 : BasePool := (.leaf ⟨((4385, -760, 3820), (3400,
    3553,
    -3196), (-1900, 4604, 3097)), 2, 5, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0169 : BasePool := (.leaf ⟨((-3455, 796, -4672), (-4540,
    -2215, 2980), (-1360, 5372, 1921)), 2, 5, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0170 : BasePool := (.node gPool2p39_pool39Part0168
    gPool2p39_pool39Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0171 : BasePool := (.node gPool2p39_pool39Part0167
    gPool2p39_pool39Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0172 : BasePool := (.node gPool2p39_pool39Part0164
    gPool2p39_pool39Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0173 : BasePool := (.leaf ⟨((-1705, -5176, -2168), (5560,
    -1865, 80), (-760, -2032, 5449)), 2, 5,
    7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0174 : BasePool := (.leaf ⟨((5815, 520, 560), (520, 457,
    -5824), (-560, 5824, 407)), 2, 5, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0175 : BasePool := (.node gPool2p39_pool39Part0173
    gPool2p39_pool39Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0176 : BasePool := (.leaf ⟨((5015, -928, 2896), (-2720,
    1129, 5072), (-1360, -5680, 535)), 2, 5, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0177 : BasePool := (.leaf ⟨((-2465, 1624, -5068), (-4760,
    1825, 2900), (2380, 5332, 551)), 2, 5, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0178 : BasePool := (.node gPool2p39_pool39Part0176
    gPool2p39_pool39Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0179 : BasePool := (.node gPool2p39_pool39Part0175
    gPool2p39_pool39Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0180 : BasePool := (.leaf ⟨((-425, -1064, -5752), (-4760,
    3415, -280), (3400, 4648, -1111)), 2, 5,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0181 : BasePool := (.leaf ⟨((-2465, 3304, 4172), (-4760,
    -3425, -100), (2380, -3428, 4121)), 2, 5, 18,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0182 : BasePool := (.node gPool2p39_pool39Part0180
    gPool2p39_pool39Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0183 : BasePool := (.leaf ⟨((5735, -1180, 340), (1060,
    3937,
    -4216), (620, 4184, 4063)), 2, 6, 1,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0184 : BasePool := (.leaf ⟨((-1055, -5372, -2104),
    (-3140,
    2329, -4372), (4840, 340, -3295)), 2, 6, 2,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0185 : BasePool := (.node gPool2p39_pool39Part0183
    gPool2p39_pool39Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0186 : BasePool := (.node gPool2p39_pool39Part0182
    gPool2p39_pool39Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0187 : BasePool := (.node gPool2p39_pool39Part0179
    gPool2p39_pool39Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0188 : BasePool := (.node gPool2p39_pool39Part0172
    gPool2p39_pool39Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0189 : BasePool := (.node gPool2p39_pool39Part0157
    gPool2p39_pool39Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0190 : BasePool := (.leaf ⟨((5815, 136, 752), (760, -425,
    -5800),
    (-80, 5848, -439)), 2, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0191 : BasePool := (.leaf ⟨((1055, -124, -5768), (-3260,
    4825, -700), (4760,
    3332, 799)), 2, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0192 : BasePool := (.node gPool2p39_pool39Part0190
    gPool2p39_pool39Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0193 : BasePool := (.leaf ⟨((-3905, 3052, -3136), (-4340,
    -3239, 2252), (-560,
    3820, 4415)), 2, 6, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0194 : BasePool := (.leaf ⟨((-2665, 1040, -5120), (1040,
    -5527, -1664), (-5120, -1664,
    2327)), 2, 6, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0195 : BasePool := (.node gPool2p39_pool39Part0193
    gPool2p39_pool39Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0196 : BasePool := (.node gPool2p39_pool39Part0192
    gPool2p39_pool39Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0197 : BasePool := (.leaf ⟨((5735, -844, 892), (340,
    5185,
    2720), (-1180,
    -2608, 5119)), 2, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0198 : BasePool := (.leaf ⟨((2465, -952, 5236), (-3080,
    -4961, 548), (4340, -2980,
    -2585)), 2, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0199 : BasePool := (.node gPool2p39_pool39Part0197
    gPool2p39_pool39Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0200 : BasePool := (.leaf ⟨((935, 5588, 1516), (-5780,
    991,
    -88), (-340, -1480,
    5665)), 2, 6, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0201 : BasePool := (.leaf ⟨((-2975, 4444, 2408), (3740,
    3815, -2420), (-3400, 308, -4769)),
    2, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0202 : BasePool := (.node gPool2p39_pool39Part0200
    gPool2p39_pool39Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0203 : BasePool := (.node gPool2p39_pool39Part0199
    gPool2p39_pool39Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0204 : BasePool := (.node gPool2p39_pool39Part0196
    gPool2p39_pool39Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0205 : BasePool := (.leaf ⟨((-425, -4088, 4184), (-3400,
    -3241, -3512),
    (4760, -2680, -2135)), 2, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0206 : BasePool := (.leaf ⟨((-4513, -584, -3700), (-2216,
    5087, 1900),
    (3020, 2860, -4135)), 3, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0207 : BasePool := (.node gPool2p39_pool39Part0205
    gPool2p39_pool39Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0208 : BasePool := (.leaf ⟨((-793, 1876, -5500), (-3124,
    4543, 2000),
    (4900, 3200, 385)), 3, 1, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0209 : BasePool := (.leaf ⟨((-5159, 980, -2612), (1388,
    5665, -616), (2420,
    -1160, -5215)), 3, 2, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0210 : BasePool := (.node gPool2p39_pool39Part0208
    gPool2p39_pool39Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0211 : BasePool := (.node gPool2p39_pool39Part0207
    gPool2p39_pool39Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0212 : BasePool := (.leaf ⟨((-1921, 1360, 5372), (-4672,
    -3455,
    -796), (2980, -4540, 2215)), 3, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0213 : BasePool := (.leaf ⟨((-3895, 3040, -3160), (4384,
    2615, -2888),
    (-88, -4280, -4009)), 3, 2, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0214 : BasePool := (.node gPool2p39_pool39Part0212
    gPool2p39_pool39Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0215 : BasePool := (.leaf ⟨((-2777, 2420, 4564), (-140,
    -5215,
    2680), (5164, 1160, 2527)), 3, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0216 : BasePool := (.leaf ⟨((2431, -4420, 2992), (5092,
    935,
    -2756),
    (1600, 3740, 4225)), 3, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0217 : BasePool := (.node gPool2p39_pool39Part0215
    gPool2p39_pool39Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0218 : BasePool := (.node gPool2p39_pool39Part0214
    gPool2p39_pool39Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0219 : BasePool := (.node gPool2p39_pool39Part0211
    gPool2p39_pool39Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0220 : BasePool := (.node gPool2p39_pool39Part0204
    gPool2p39_pool39Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0221 : BasePool := (.leaf ⟨((-3607, -80,
    -4624), (-4400, 1865, 3400), (1424, 5560, -1207)), 3, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0222 : BasePool := (.leaf ⟨((-3391, -3020,
    -3712), (-788, -4135, 4084), (-4720, 2860, 1985)), 3, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0223 : BasePool := (.node gPool2p39_pool39Part0221
    gPool2p39_pool39Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0224 : BasePool := (.leaf ⟨((-5695,
    -1040, -940), (-544, -1985, 5492), (-1292, 5420, 1831)), 3, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0225 : BasePool := (.leaf ⟨((-289, 952,
    5780), (-5000, 2975, -740), (-3052, -4964, 665)), 3, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0226 : BasePool := (.node gPool2p39_pool39Part0224
    gPool2p39_pool39Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0227 : BasePool := (.node gPool2p39_pool39Part0223
    gPool2p39_pool39Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0228 : BasePool := (.leaf ⟨((4639,
    -952, 3460), (3400, 2975, -3740), (-1148, 4964, 2905)), 3, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0229 : BasePool := (.leaf ⟨((2377, -1936,
    -5000), (1136, 5527, -1600), (5240, -320, 2615)), 3, 4, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0230 : BasePool := (.node gPool2p39_pool39Part0228
    gPool2p39_pool39Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0231 : BasePool := (.leaf ⟨((-4961, 548,
    -3080), (-2980, -2585, 4340), (-952, 5236, 2465)), 3, 4, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0232 : BasePool := (.leaf ⟨((799, -2632, -5180),
    (4760, 3295, -940), (3332, -4076, 2585)), 3, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0233 : BasePool := (.node gPool2p39_pool39Part0231
    gPool2p39_pool39Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0234 : BasePool := (.node gPool2p39_pool39Part0230
    gPool2p39_pool39Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0235 : BasePool := (.node gPool2p39_pool39Part0227
    gPool2p39_pool39Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0236 : BasePool := (.leaf ⟨((3745, 3596, 2728), (4340,
    -1895, -3460), (-1240, 4228, -3871)), 3, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0237 : BasePool := (.leaf ⟨((-65, 1460, 5680), (2860,
    4967,
    -1244), (-5120, 2756, -767)), 3, 5, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0238 : BasePool := (.node gPool2p39_pool39Part0236
    gPool2p39_pool39Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0239 : BasePool := (.leaf ⟨((-1255, 388, -5716), (5540,
    -1409, -1312), (-1460, -5680, -65)), 3, 5, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0240 : BasePool := (.leaf ⟨((-1855, 916, -5488), (4660,
    -2905, -2060), (-3040, -5012, 191)), 3, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0241 : BasePool := (.node gPool2p39_pool39Part0239
    gPool2p39_pool39Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0242 : BasePool := (.node gPool2p39_pool39Part0238
    gPool2p39_pool39Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0243 : BasePool := (.leaf ⟨((-5537, 884, -1720), (1484,
    5287, -2060), (1240, -2380, -5215)), 4, 1, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0244 : BasePool := (.leaf ⟨((1943, -1376, -5360), (-5024,
    1943, -2320), (2320, 5360, -535)), 4, 1, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0245 : BasePool := (.node gPool2p39_pool39Part0243
    gPool2p39_pool39Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0246 : BasePool := (.leaf ⟨((2903, 3304, 3880), (5096,
    -1847, -2240), (-40, 4480, -3785)), 4, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0247 : BasePool := (.leaf ⟨((3967, 2720, 3356), (2320,
    -5185, 1460), (3644, 340, -4583)), 4, 2, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0248 : BasePool := (.node gPool2p39_pool39Part0246
    gPool2p39_pool39Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0249 : BasePool := (.node gPool2p39_pool39Part0245
    gPool2p39_pool39Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0250 : BasePool := (.node gPool2p39_pool39Part0242
    gPool2p39_pool39Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0251 : BasePool := (.node gPool2p39_pool39Part0235
    gPool2p39_pool39Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0252 : BasePool := (.node gPool2p39_pool39Part0220
    gPool2p39_pool39Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0253 : BasePool := (.node gPool2p39_pool39Part0189
    gPool2p39_pool39Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0254 : BasePool := (.node gPool2p39_pool39Part0126
    gPool2p39_pool39Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0255 : BasePool := (.leaf ⟨((1055, -4760, -3260), (1496,
    -2975,
    4828), (-5572, -1700, 679)), 4, 2, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0256 : BasePool := (.leaf ⟨((1111, -280, -5752), (4648,
    -3415, 1064),
    (-3400, -4760, -425)), 4, 2, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0257 : BasePool := (.node gPool2p39_pool39Part0255
    gPool2p39_pool39Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0258 : BasePool := (.leaf ⟨((73, 80, 5864), (5840, 535,
    -80),
    (-536, 5840, -73)), 4, 2, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0259 : BasePool := (.leaf ⟨((-487, 5380, 2284), (1220,
    2335,
    -5240), (-5716,
    40, -1313)), 4, 2, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0260 : BasePool := (.node gPool2p39_pool39Part0258
    gPool2p39_pool39Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0261 : BasePool := (.node gPool2p39_pool39Part0257
    gPool2p39_pool39Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0262 : BasePool := (.leaf ⟨((3097, -3820, -3196), (-1900,
    -4385,
    3400), (-4604, -760, -3553)), 4, 3, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0263 : BasePool := (.leaf ⟨((511, -2560, 5252), (5552,
    1855,
    364),
    (-1820, 4940, 2585)), 4, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0264 : BasePool := (.node gPool2p39_pool39Part0262
    gPool2p39_pool39Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0265 : BasePool := (.leaf ⟨((-2663, -3460, -3916), (3260,
    2335,
    -4280), (4084, -4120, 863)), 4, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0266 : BasePool := (.leaf ⟨((2975, -740, -5000), (-476,
    5735, -1132),
    (5032, 980, 2849)), 4, 3, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0267 : BasePool := (.node gPool2p39_pool39Part0265
    gPool2p39_pool39Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0268 : BasePool := (.node gPool2p39_pool39Part0264
    gPool2p39_pool39Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0269 : BasePool := (.node gPool2p39_pool39Part0261
    gPool2p39_pool39Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0270 : BasePool := (.leaf ⟨((-289, 952, -5780), (5320,
    2465, 140), (2452, -5236, -985)), 4, 4, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0271 : BasePool := (.leaf ⟨((3239, 1348, -4700), (-3140,
    4895,
    -760), (3748, 2936, 3425)), 4, 4, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0272 : BasePool := (.node gPool2p39_pool39Part0270
    gPool2p39_pool39Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0273 : BasePool := (.leaf ⟨((3073, 3836, 3200), (-1636,
    -2777,
    4900), (4720, -3460, -385)), 4, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0274 : BasePool := (.leaf ⟨((-1535, 80, 5660), (-4672,
    -3329, -1220),
    (3196, -4828, 935)), 4, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0275 : BasePool := (.node gPool2p39_pool39Part0273
    gPool2p39_pool39Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0276 : BasePool := (.node gPool2p39_pool39Part0272
    gPool2p39_pool39Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0277 : BasePool := (.leaf ⟨((-2329, -2228, 4900), (2380,
    -5215, -1240), (4828, 1496, 2975)), 4, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0278 : BasePool := (.leaf ⟨((-2023, 964, -5420), (4964,
    -2177,
    -2240), (-2380, -5360, -65)), 4, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0279 : BasePool := (.node gPool2p39_pool39Part0277
    gPool2p39_pool39Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0280 : BasePool := (.leaf ⟨((4135, 3740, 1820), (-4100,
    4097, 896), (-700, -1904, 5503)), 4, 5, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0281 : BasePool := (.leaf ⟨((-865, 1948, 5464), (4580,
    -3161,
    1852), (3560, 4540, -1055)), 4, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0282 : BasePool := (.node gPool2p39_pool39Part0280
    gPool2p39_pool39Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0283 : BasePool := (.node gPool2p39_pool39Part0279
    gPool2p39_pool39Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0284 : BasePool := (.node gPool2p39_pool39Part0276
    gPool2p39_pool39Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0285 : BasePool := (.node gPool2p39_pool39Part0269
    gPool2p39_pool39Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0286 : BasePool := (.leaf ⟨((985,
    -3580, -4540), (-5660, -1537, -16), (-1180, 4384, -3713)), 4, 5, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0287 : BasePool := (.leaf ⟨((-535, -80,
    -5840), (-5840, -73, 536), (-80, 5864, -73)), 4, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0288 : BasePool := (.node gPool2p39_pool39Part0286
    gPool2p39_pool39Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0289 : BasePool := (.leaf ⟨((865, -5596,
    -1528), (5540, 1255, -1460), (1720, -1228, 5471)), 4, 5, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0290 : BasePool := (.leaf ⟨((-415, 3640, -4580),
    (5560, -1183, -1444), (-1820, -4444, -3367)), 4, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0291 : BasePool := (.node gPool2p39_pool39Part0289
    gPool2p39_pool39Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0292 : BasePool := (.node gPool2p39_pool39Part0288
    gPool2p39_pool39Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0293 : BasePool := (.leaf ⟨((-425,
    4088, 4184), (3400, -3241, 3512), (4760, 2680, -2135)), 4, 5, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0294 : BasePool := (.leaf ⟨((-5185, -224,
    -2732), (-1360, -4865, 2980), (-2380, 3268, 4249)), 4, 5, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0295 : BasePool := (.node gPool2p39_pool39Part0293
    gPool2p39_pool39Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0296 : BasePool := (.leaf ⟨((2975,
    -1496, 4828), (-1240, 5215, 2380), (-4900, -2228, 2329)), 4, 6, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0297 : BasePool := (.leaf ⟨((-865, 3400,
    -4700), (3400, -3553, -3196), (-4700, -3196, -1447)), 4, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0298 : BasePool := (.node gPool2p39_pool39Part0296
    gPool2p39_pool39Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0299 : BasePool := (.node gPool2p39_pool39Part0295
    gPool2p39_pool39Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0300 : BasePool := (.node gPool2p39_pool39Part0292
    gPool2p39_pool39Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0301 : BasePool := (.leaf ⟨((-2615, -3400, -4000),
    (-1720,
    4777, -2936), (4960, -136, -3127)), 4, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0302 : BasePool := (.leaf ⟨((425, 5848, 136), (5800,
    -439,
    752), (760, 80, -5815)), 4, 6, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0303 : BasePool := (.node gPool2p39_pool39Part0301
    gPool2p39_pool39Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0304 : BasePool := (.leaf ⟨((-535, -5840, -80), (-80,
    -73,
    5864), (-5840, 536, -73)), 4, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0305 : BasePool := (.leaf ⟨((65,
    -5420, -2240), (2380, -2023, 4964), (-5360, -964, 2177)), 4, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0306 : BasePool := (.node gPool2p39_pool39Part0304
    gPool2p39_pool39Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0307 : BasePool := (.node gPool2p39_pool39Part0303
    gPool2p39_pool39Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0308 : BasePool := (.leaf ⟨((2585, -1820, -4940), (1820,
    5473, -1064), (4940, -1064, 2977)), 4, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0309 : BasePool := (.leaf ⟨((-1207, -4624, 3400), (-1360,
    -3145, -4760), (5576, -1768, -425)), 2, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0310 : BasePool := (.node gPool2p39_pool39Part0308
    gPool2p39_pool39Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0311 : BasePool := (.leaf ⟨((2975, -2788, 4216), (-3740,
    -4505, -340), (3400, -2516, -4063)), 2, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0312 : BasePool := (.leaf ⟨((-935, 340, -5780), (1220,
    5735,
    140), (5660, -1180, -985)), 1, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0313 : BasePool := (.node gPool2p39_pool39Part0311
    gPool2p39_pool39Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0314 : BasePool := (.node gPool2p39_pool39Part0310
    gPool2p39_pool39Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0315 : BasePool := (.node gPool2p39_pool39Part0307
    gPool2p39_pool39Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0316 : BasePool := (.node gPool2p39_pool39Part0300
    gPool2p39_pool39Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0317 : BasePool := (.node gPool2p39_pool39Part0285
    gPool2p39_pool39Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0318 : BasePool := (.leaf ⟨((5855, -40, 340), (40, -5705,
    -1360), (340, 1360,
    -5695)), 2, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0319 : BasePool := (.leaf ⟨((-1895, 3460, -4340), (340,
    -4505, -3740), (-5540, -1460,
    1255)), 1, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0320 : BasePool := (.node gPool2p39_pool39Part0318
    gPool2p39_pool39Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0321 : BasePool := (.leaf ⟨((1535, -4480, 3460), (-1760,
    -3785, -4120), (5380, 40,
    -2335)), 2, 0, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0322 : BasePool := (.leaf ⟨((-2637, -2790, -4434), (3834,
    2355, -3762), (3570, -4590,
    765)), 0, 3, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0323 : BasePool := (.node gPool2p39_pool39Part0321
    gPool2p39_pool39Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0324 : BasePool := (.node gPool2p39_pool39Part0320
    gPool2p39_pool39Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0325 : BasePool := (.leaf ⟨((-4125, -1638, 3834), (-3510,
    4275, -1950),
    (-2250, -3666, -3987)), 0, 6, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0326 : BasePool := (.leaf ⟨((2377, -4400, 3064), (5360,
    1865, -1480),
    (136, 3400, 4777)), 1, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0327 : BasePool := (.node gPool2p39_pool39Part0325
    gPool2p39_pool39Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0328 : BasePool := (.leaf ⟨((-2201, -2732, -4700), (3820,
    -4385, 760),
    (-3868, -2776, 3425)), 1, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0329 : BasePool := (.leaf ⟨((-1535, -5660, -80), (5380,
    -1433, -1844),
    (1760, -556, 5567)), 1, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0330 : BasePool := (.node gPool2p39_pool39Part0328
    gPool2p39_pool39Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0331 : BasePool := (.node gPool2p39_pool39Part0327
    gPool2p39_pool39Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0332 : BasePool := (.node gPool2p39_pool39Part0324
    gPool2p39_pool39Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0333 : BasePool := (.leaf ⟨((-5015, 544, 2992), (3040,
    745, 4960), (80, 5792, -919)), 1, 5, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0334 : BasePool := (.leaf ⟨((-865, -100, -5800), (100,
    5863,
    -116),
    (5800, -116, -863)), 1, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0335 : BasePool := (.node gPool2p39_pool39Part0333
    gPool2p39_pool39Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0336 : BasePool := (.leaf ⟨((-4505, -908, -3644), (340,
    5569, -1808),
    (3740, -1600, -4225)), 1, 5, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0337 : BasePool := (.leaf ⟨((2329, 2380, -4828), (2828,
    3935, 3304), (4580,
    -3640, 415)), 2, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0338 : BasePool := (.node gPool2p39_pool39Part0336
    gPool2p39_pool39Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0339 : BasePool := (.node gPool2p39_pool39Part0335
    gPool2p39_pool39Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0340 : BasePool := (.leaf ⟨((-2215, 5420, 340), (4748,
    2111,
    -2720),
    (-2636, -752, -5185)), 2, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0341 : BasePool := (.leaf ⟨((-2945, 4060, -3040), (-3332,
    -4199, -2380),
    (-3824, 532, 4415)), 2, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0342 : BasePool := (.node gPool2p39_pool39Part0340
    gPool2p39_pool39Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0343 : BasePool := (.leaf ⟨((1985, 2420, 4960), (-2860,
    -4057, 3124),
    (4720, -3476, -193)), 2, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0344 : BasePool := (.leaf ⟨((-1985, -2516, -4912), (2060,
    4505, -3140),
    (5120, -2788, -641)), 2, 6, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0345 : BasePool := (.node gPool2p39_pool39Part0343
    gPool2p39_pool39Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0346 : BasePool := (.node gPool2p39_pool39Part0342
    gPool2p39_pool39Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0347 : BasePool := (.node gPool2p39_pool39Part0339
    gPool2p39_pool39Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0348 : BasePool := (.node gPool2p39_pool39Part0332
    gPool2p39_pool39Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0349 : BasePool := (.leaf ⟨((3895, 88, -4384),
    (-3160, -4009, -2888), (-3040, 4280, -2615)), 2, 6, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0350 : BasePool := (.leaf ⟨((-385, 380, -5840),
    (-1700, 5593, 476), (5600, 1724, -257)), 2, 6, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0351 : BasePool := (.node gPool2p39_pool39Part0349
    gPool2p39_pool39Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0352 : BasePool := (.leaf ⟨((5215, 616, 2612),
    (-1160, 5665, 980), (-2420, -1388, 5159)), 2, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0353 : BasePool := (.leaf ⟨((985, 3580, -4540), (5660,
    -1537, 16), (-1180, -4384, -3713)), 2, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0354 : BasePool := (.node gPool2p39_pool39Part0352
    gPool2p39_pool39Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0355 : BasePool := (.node gPool2p39_pool39Part0351
    gPool2p39_pool39Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0356 : BasePool := (.leaf ⟨((3047, -3860,
    3196), (2740, 4415, 2720), (-4196, 80, 4097)), 4, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0357 : BasePool := (.leaf ⟨((1727, -2000, 5236),
    (-5600, -385, 1700), (-236, -5500, -2023)), 4, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0358 : BasePool := (.node gPool2p39_pool39Part0356
    gPool2p39_pool39Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0359 : BasePool := (.leaf ⟨((4169, -2000,
    -3608), (208, 5225, -2656), (4120, 1760, 3785)), 4, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0360 : BasePool := (.leaf ⟨((2273, 4540, -2936),
    (5380, -2215, 740), (-536, -2980, -5023)), 4, 2, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0361 : BasePool := (.node gPool2p39_pool39Part0359
    gPool2p39_pool39Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0362 : BasePool := (.node gPool2p39_pool39Part0358
    gPool2p39_pool39Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0363 : BasePool := (.node gPool2p39_pool39Part0355
    gPool2p39_pool39Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0364 : BasePool := (.leaf ⟨((1225, -1240, 5600), (296,
    -5705, -1328), (5728, 560, -1129)), 4, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0365 : BasePool := (.leaf ⟨((-2975, 2408, -4444), (-3400,
    -4769, -308), (-3740, 2420, 3815)), 4, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0366 : BasePool := (.node gPool2p39_pool39Part0364
    gPool2p39_pool39Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0367 : BasePool := (.leaf ⟨((-4249, 940, -3932), (-3668,
    -3295, 3176), (-1700, 4760, 2975)), 4, 2, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0368 : BasePool := (.leaf ⟨((3059, 4370, 2438), (1610,
    -3565, 4370), (4738, -1610, -3059)), 1, 3, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0369 : BasePool := (.node gPool2p39_pool39Part0367
    gPool2p39_pool39Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0370 : BasePool := (.node gPool2p39_pool39Part0366
    gPool2p39_pool39Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0371 : BasePool := (.leaf ⟨((-415, -5540, -1880), (-4580,
    -865, 3560), (-3640, 1720, -4265)), 4, 0, 16,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0372 : BasePool := (.leaf ⟨((833, -1360, -5644), (544,
    5695,
    -1292), (5780, -340, 935)), 1, 3, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0373 : BasePool := (.node gPool2p39_pool39Part0371
    gPool2p39_pool39Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0374 : BasePool := (.leaf ⟨((5065, 2560, 1480), (-704,
    3895,
    -4328), (-2872, 3560, 3671)), 1, 3, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0375 : BasePool := (.leaf ⟨((2327, 5120, -1664), (-5120,
    2665, 1040), (1664, 1040, 5527)), 2, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0376 : BasePool := (.node gPool2p39_pool39Part0374
    gPool2p39_pool39Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0377 : BasePool := (.node gPool2p39_pool39Part0373
    gPool2p39_pool39Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0378 : BasePool := (.node gPool2p39_pool39Part0370
    gPool2p39_pool39Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0379 : BasePool := (.node gPool2p39_pool39Part0363
    gPool2p39_pool39Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0380 : BasePool := (.node gPool2p39_pool39Part0348
    gPool2p39_pool39Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0381 : BasePool := (.node gPool2p39_pool39Part0317
    gPool2p39_pool39Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0382 : BasePool := (.leaf ⟨((-3743, -1976, -4060),
    (-3976,
    -1057,
    4180), (-2140, 5420, -665)), 2, 4, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0383 : BasePool := (.leaf ⟨((-2335, 5372, -296), (5380,
    2329, -172),
    (-40, -340, -5855)), 2, 6, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0384 : BasePool := (.node gPool2p39_pool39Part0382
    gPool2p39_pool39Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0385 : BasePool := (.leaf ⟨((-2881, -80, -5108), (3392,
    -4415, -1844),
    (-3820, -3860, 2215)), 4, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0386 : BasePool := (.leaf ⟨((-425, 4760, -3400), (5224,
    -1225, -2368),
    (-2632, -3200, -4151)), 4, 2, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0387 : BasePool := (.node gPool2p39_pool39Part0385
    gPool2p39_pool39Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0388 : BasePool := (.node gPool2p39_pool39Part0384
    gPool2p39_pool39Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0389 : BasePool := (.leaf ⟨((5815, -520, 560), (-520,
    457,
    5824), (-560, -5824, 407)), 4, 6, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0390 : BasePool := (.leaf ⟨((935, 3796, 4372), (-340,
    -4385,
    3880),
    (5780, -872, -479)), 4, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0391 : BasePool := (.node gPool2p39_pool39Part0389
    gPool2p39_pool39Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0392 : BasePool := (.leaf ⟨((4669, 1150, 3358), (230,
    -5635,
    1610),
    (3542, -1150, -4531)), 1, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0393 : BasePool := (.leaf ⟨((-935, -1292, -5644), (-340,
    -5695, 1360),
    (-5780, 544, 833)), 2, 6, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0394 : BasePool := (.node gPool2p39_pool39Part0392
    gPool2p39_pool39Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0395 : BasePool := (.node gPool2p39_pool39Part0391
    gPool2p39_pool39Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0396 : BasePool := (.node gPool2p39_pool39Part0388
    gPool2p39_pool39Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0397 : BasePool := (.leaf ⟨((-535, 80, -5840), (3440,
    -4735, -380), (-4720, -3460, 385)), 2, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0398 : BasePool := (.leaf ⟨((-4505, -3740, 340), (-2060,
    2905,
    4660), (-3140, 3460, -3545)), 1, 0, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0399 : BasePool := (.node gPool2p39_pool39Part0397
    gPool2p39_pool39Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0400 : BasePool := (.leaf ⟨((-3645, -4410, -1290), (3798,
    -1965, -4014), (2586, -3330, 4077)), 0, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0401 : BasePool := (.leaf ⟨((-2431, -4420, -2992), (1508,
    2585, -5044), (5120, -2860, 65)), 1, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0402 : BasePool := (.node gPool2p39_pool39Part0400
    gPool2p39_pool39Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0403 : BasePool := (.node gPool2p39_pool39Part0399
    gPool2p39_pool39Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0404 : BasePool := (.leaf ⟨((4903, 3196, -380),
    (-2404, 4097, 3440), (2140, -2720, 4735)), 1, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0405 : BasePool := (.leaf ⟨((-5855, -248, 236), (-40,
    4511, 3748), (-340, 3740, -4505)), 2, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0406 : BasePool := (.node gPool2p39_pool39Part0404
    gPool2p39_pool39Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0407 : BasePool := (.leaf ⟨((-5503, 700, -1904),
    (-1820, -4135, 3740), (-896, 4100, 4097)), 4, 2, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0408 : BasePool := (.leaf ⟨((-4199, -4060, -532), (3332,
    -2945, -3824), (2380, -3040, 4415)), 4, 2, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0409 : BasePool := (.node gPool2p39_pool39Part0407
    gPool2p39_pool39Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0410 : BasePool := (.node gPool2p39_pool39Part0406
    gPool2p39_pool39Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0411 : BasePool := (.node gPool2p39_pool39Part0403
    gPool2p39_pool39Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0412 : BasePool := (.node gPool2p39_pool39Part0396
    gPool2p39_pool39Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0413 : BasePool := (.leaf ⟨((2585, 2860, 4420), (-5044,
    -65,
    2992), (1508, -5120, 2431)), 4, 3, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0414 : BasePool := (.leaf ⟨((3895,
    4184, -1312), (3160, -3895, -3040), (-3040, 1312, -4841)), 4, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0415 : BasePool := (.node gPool2p39_pool39Part0413
    gPool2p39_pool39Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0416 : BasePool := (.leaf ⟨((4225, -4000, -740), (-1600,
    -2615, 5000), (-3740, -3400, -2975)), 3, 0, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0417 : BasePool := (.leaf ⟨((-1965, -18, -5526), (-5490,
    675, 1950), (630, 5826, -243)), 0, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0418 : BasePool := (.node gPool2p39_pool39Part0416
    gPool2p39_pool39Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0419 : BasePool := (.node gPool2p39_pool39Part0415
    gPool2p39_pool39Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0420 : BasePool := (.leaf ⟨((2977, -4940, 1064), (4940,
    2585, -1820), (1064, 1820, 5473)), 2, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0421 : BasePool := (.leaf ⟨((425, 4760, 3400), (-1064,
    3415,
    -4648), (-5752, -280, 1111)), 2, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0422 : BasePool := (.node gPool2p39_pool39Part0420
    gPool2p39_pool39Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0423 : BasePool := (.leaf ⟨((-457, 5576, -1760), (5176,
    1207, 2480), (2720, -1360, -5015)), 2, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0424 : BasePool := (.leaf ⟨((415,
    -5660, -1480), (5540, 857, -1724), (1880, -1276, 5407)), 2, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0425 : BasePool := (.node gPool2p39_pool39Part0423
    gPool2p39_pool39Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0426 : BasePool := (.node gPool2p39_pool39Part0422
    gPool2p39_pool39Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0427 : BasePool := (.node gPool2p39_pool39Part0419
    gPool2p39_pool39Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0428 : BasePool := (.leaf ⟨((2585, 2860, -4420), (-5044,
    -65, -2992), (-1508, 5120, 2431)), 3, 2, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0429 : BasePool := (.leaf ⟨((-1249, 4840, 3068), (4568,
    -1055, 3524), (3460, 3140, -3545)), 3, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0430 : BasePool := (.node gPool2p39_pool39Part0428
    gPool2p39_pool39Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0431 : BasePool := (.leaf ⟨((2431, 560, 5308), (3808,
    3905,
    -2156), (-3740, 4340, 1255)), 3, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0432 : BasePool := (.leaf ⟨((2881,
    3392, 3820), (80, -4415, 3860), (5108, -1844, -2215)), 3, 4, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0433 : BasePool := (.node gPool2p39_pool39Part0431
    gPool2p39_pool39Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0434 : BasePool := (.node gPool2p39_pool39Part0430
    gPool2p39_pool39Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0435 : BasePool := (.leaf ⟨((-3145, 1768, -4624), (3560,
    -2999, -3568), (-3440, -4720, 535)), 3, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0436 : BasePool := (.leaf ⟨((4301, -782, -3910), (3818,
    -851, 4370), (-1150, -5750, -115)), 3, 1, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0437 : BasePool := (.node gPool2p39_pool39Part0435
    gPool2p39_pool39Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0438 : BasePool := (.leaf ⟨((-2713, -3484, -3860), (4316,
    -3937, 520), (-2900, -2600, 4385)), 2, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0439 : BasePool := (.leaf ⟨((-65, 5360, 2380), (-4576,
    -1535, 3332), (3668, -1820, 4199)), 3, 2, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0440 : BasePool := (.node gPool2p39_pool39Part0438
    gPool2p39_pool39Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0441 : BasePool := (.node gPool2p39_pool39Part0437
    gPool2p39_pool39Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0442 : BasePool := (.node gPool2p39_pool39Part0434
    gPool2p39_pool39Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0443 : BasePool := (.node gPool2p39_pool39Part0427
    gPool2p39_pool39Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0444 : BasePool := (.node gPool2p39_pool39Part0412
    gPool2p39_pool39Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0445 : BasePool := (.leaf ⟨((5287, 2516, 340), (2516,
    -5087,
    -1480), (-340, 1480,
    -5665)), 3, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0446 : BasePool := (.leaf ⟨((415, -3304, 4828), (3640,
    3935,
    2380), (-4580, 2828, 2329)),
    3, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0447 : BasePool := (.node gPool2p39_pool39Part0445
    gPool2p39_pool39Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0448 : BasePool := (.leaf ⟨((-3415, -3640, -3080), (280,
    -3935, 4340), (-4760, 2380, 2465)),
    2, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0449 : BasePool := (.leaf ⟨((-5661, -102, -1530), (1398,
    2061, -5310), (630, -5490, -1965)), 0, 4,
    12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0450 : BasePool := (.node gPool2p39_pool39Part0448
    gPool2p39_pool39Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0451 : BasePool := (.node gPool2p39_pool39Part0447
    gPool2p39_pool39Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0452 : BasePool := (.leaf ⟨((4029, 2790, 3222), (1530,
    -5085, 2490), (3978, -870,
    -4221)), 0, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0453 : BasePool := (.leaf ⟨((243, 1950, 5526), (5826,
    -675,
    -18), (630, 5490, -1965)), 0,
    3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0454 : BasePool := (.node gPool2p39_pool39Part0452
    gPool2p39_pool39Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0455 : BasePool := (.leaf ⟨((4029, 3978, 1530), (-3222,
    4221, -2490), (-2790, 870, 5085)), 0,
    4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0456 : BasePool := (.leaf ⟨((-5017, -2140, 2156), (-700,
    4865, 3200), (-2956, 2480, -4417)), 1, 3, 13,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0457 : BasePool := (.node gPool2p39_pool39Part0455
    gPool2p39_pool39Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0458 : BasePool := (.node gPool2p39_pool39Part0454
    gPool2p39_pool39Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0459 : BasePool := (.node gPool2p39_pool39Part0451
    gPool2p39_pool39Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0460 : BasePool := (.leaf ⟨((3967, -740, -4256), (-1220,
    -5735, -140), (-4144, 980,
    -4033)), 1, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0461 : BasePool := (.leaf ⟨((-425, 760, 5800), (-5576,
    1705,
    -632), (-1768, -5560, 599)),
    1, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0462 : BasePool := (.node gPool2p39_pool39Part0460
    gPool2p39_pool39Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0463 : BasePool := (.leaf ⟨((5185, 2320, -1460), (1088,
    -4609, -3460), (-2516, 2788,
    -4505)), 1, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0464 : BasePool := (.leaf ⟨((5759, -220, -1088), (388,
    5785,
    884), (1040, -940, 5695)),
    2, 2, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0465 : BasePool := (.node gPool2p39_pool39Part0463
    gPool2p39_pool39Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0466 : BasePool := (.node gPool2p39_pool39Part0462
    gPool2p39_pool39Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0467 : BasePool := (.leaf ⟨((1225, 1240, 5600), (-296,
    -5705, 1328), (5728, -560,
    -1129)), 2, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0468 : BasePool := (.leaf ⟨((-703, 704, -5780), (5296,
    2497,
    -340), (2420, -5260, -935)),
    2, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0469 : BasePool := (.node gPool2p39_pool39Part0467
    gPool2p39_pool39Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0470 : BasePool := (.leaf ⟨((799, -3332, 4760), (700,
    4825,
    3260), (-5768, 124, 1055)), 2,
    4, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0471 : BasePool := (.leaf ⟨((-4057, 3476, -2420), (-3124,
    -193, 4960), (2860, 4720, 1985)), 2, 4, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0472 : BasePool := (.node gPool2p39_pool39Part0470
    gPool2p39_pool39Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0473 : BasePool := (.node gPool2p39_pool39Part0469
    gPool2p39_pool39Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0474 : BasePool := (.node gPool2p39_pool39Part0466
    gPool2p39_pool39Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0475 : BasePool := (.node gPool2p39_pool39Part0459
    gPool2p39_pool39Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0476 : BasePool := (.leaf ⟨((5527, -1936, 320), (1136,
    2377,
    -5240), (1600,
    5000, 2615)), 4, 4, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0477 : BasePool := (.leaf ⟨((961, 4652, 3440), (3700,
    -3175,
    3260), (4448, 1636,
    -3455)), 4, 4, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0478 : BasePool := (.node gPool2p39_pool39Part0476
    gPool2p39_pool39Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0479 : BasePool := (.leaf ⟨((-5735, -620, 1060), (-1228,
    2879, -4960), (4, -5072,
    -2945)), 1, 4, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0480 : BasePool := (.leaf ⟨((935, 3740, 4420), (2140,
    3937,
    -3784), (-5380, 2216, -737)),
    2, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0481 : BasePool := (.node gPool2p39_pool39Part0479
    gPool2p39_pool39Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0482 : BasePool := (.node gPool2p39_pool39Part0478
    gPool2p39_pool39Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0483 : BasePool := (.leaf ⟨((-5175, -2208, 1656), (0,
    -3519,
    -4692), (2760, -4140,
    3105)), 0, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0484 : BasePool := (.leaf ⟨((-5635, 1610, -230), (782,
    1955,
    -5474), (-1426, -5290,
    -2093)), 2, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0485 : BasePool := (.node gPool2p39_pool39Part0483
    gPool2p39_pool39Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0486 : BasePool := (.leaf ⟨((-4265, -3560, -1880),
    (-1720,
    -865, 5540), (-3640,
    4580, -415)), 1, 0, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0487 : BasePool := (.leaf ⟨((5785, -620, 740), (-740,
    -5735,
    980), (620, -1060,
    -5735)), 2, 0, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0488 : BasePool := (.node gPool2p39_pool39Part0486
    gPool2p39_pool39Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0489 : BasePool := (.node gPool2p39_pool39Part0485
    gPool2p39_pool39Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0490 : BasePool := (.node gPool2p39_pool39Part0482
    gPool2p39_pool39Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0491 : BasePool := (.leaf ⟨((-5665, -980, 1160), (-340,
    5185,
    2720), (-1480, 2560, -5065)), 3, 0, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0492 : BasePool := (.leaf ⟨((-5375, 2240, 700), (2240,
    4375,
    3200),
    (700, 3200, -4865)), 3, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0493 : BasePool := (.node gPool2p39_pool39Part0491
    gPool2p39_pool39Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0494 : BasePool := (.leaf ⟨((-3415, -3080, -3640), (4760,
    -2465,
    -2380), (-280, -4340, 3935)), 3, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0495 : BasePool := (.leaf ⟨((-5215, -2420, -1160),
    (-2060,
    1985,
    5120), (-1720, 4960, -2615)), 4, 0, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0496 : BasePool := (.node gPool2p39_pool39Part0494
    gPool2p39_pool39Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0497 : BasePool := (.node gPool2p39_pool39Part0493
    gPool2p39_pool39Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0498 : BasePool := (.leaf ⟨((4275, 3150, -2490),
    (-2754, 4947, 1530), (2922, 54, 5085)), 0, 4, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0499 : BasePool := (.leaf ⟨((4513, -3020, -2216), (3700,
    4135, 1900), (584, -2860, 5087)), 1, 2, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0500 : BasePool := (.node gPool2p39_pool39Part0498
    gPool2p39_pool39Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0501 : BasePool := (.leaf ⟨((-457, -5824, -520), (5824,
    -407, -560), (520, -560, 5815)), 1, 4, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0502 : BasePool := (.leaf ⟨((3367, 4444, -1820), (-1444,
    -1183,
    -5560), (-4580, 3640, 415)), 1, 4, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0503 : BasePool := (.node gPool2p39_pool39Part0501
    gPool2p39_pool39Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0504 : BasePool := (.node gPool2p39_pool39Part0500
    gPool2p39_pool39Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0505 : BasePool := (.node gPool2p39_pool39Part0497
    gPool2p39_pool39Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0506 : BasePool := (.node gPool2p39_pool39Part0490
    gPool2p39_pool39Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0507 : BasePool := (.node gPool2p39_pool39Part0475
    gPool2p39_pool39Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0508 : BasePool := (.node gPool2p39_pool39Part0444
    gPool2p39_pool39Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0509 : BasePool := (.node gPool2p39_pool39Part0381
    gPool2p39_pool39Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p39_pool39Part0510 : BasePool := (.node gPool2p39_pool39Part0254
    gPool2p39_pool39Part0509)

/-- Generated certificate root. -/
noncomputable def pool39 : BasePool := gPool2p39_pool39Part0510

theorem pool39_ok : poolValid 17 23 dirs17 dirs23 pool39 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
