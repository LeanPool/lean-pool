/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p36 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool36` for the quad geo pool2p36 case. -/
noncomputable abbrev gPool2p36_pool36Part0000 : BasePool := (.leaf ⟨((-257, -476, -5840), (1724,
    -5593, 380), (-5600, -1700, 385)), 1, 1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0001 : BasePool := (.leaf ⟨((-4951, 2600, -1768), (1768,
    -425,
    -5576), (-2600, -5240, -425)), 1, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0002 : BasePool := (.node gPool2p36_pool36Part0000
    gPool2p36_pool36Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0003 : BasePool := (.leaf ⟨((989, 5198, -2530), (598,
    2461,
    5290), (5750, -1150, -115)), 1, 4, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0004 : BasePool := (.leaf ⟨((3197, -1610, -4646), (-2254,
    -5405, 322),
    (-4370, 1610, -3565)), 4, 3, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0005 : BasePool := (.node gPool2p36_pool36Part0003
    gPool2p36_pool36Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0006 : BasePool := (.node gPool2p36_pool36Part0002
    gPool2p36_pool36Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0007 : BasePool := (.leaf ⟨((2329, -340, 5372), (-2380,
    5185,
    1360), (-4828, -2720, 1921)), 4, 2, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0008 : BasePool := (.leaf ⟨((-3145, 1768, 4624), (-4760,
    425, -3400),
    (-1360, -5576, 1207)), 4, 5, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0009 : BasePool := (.node gPool2p36_pool36Part0007
    gPool2p36_pool36Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0010 : BasePool := (.leaf ⟨((-833, -5780, 544), (-5644,
    935,
    1292),
    (-1360, -340, -5695)), 1, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0011 : BasePool := (.leaf ⟨((-5185, 2240, 1580), (-2720,
    -3785, -3560),
    (-340, -3880, 4385)), 1, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0012 : BasePool := (.node gPool2p36_pool36Part0010
    gPool2p36_pool36Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0013 : BasePool := (.node gPool2p36_pool36Part0009
    gPool2p36_pool36Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0014 : BasePool := (.node gPool2p36_pool36Part0006
    gPool2p36_pool36Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0015 : BasePool := (.leaf ⟨((-2335, 40, 5380),
    (-4120, -3785, -1760), (3460, -4480, 1535)), 4, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0016 : BasePool := (.leaf ⟨((865, -100, -5800),
    (4700, -3425, 760), (-3400, -4760, -425)), 4, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0017 : BasePool := (.node gPool2p36_pool36Part0015
    gPool2p36_pool36Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0018 : BasePool := (.leaf ⟨((935, 3740, -4420),
    (-3020, 4135, 2860), (4940, 1820, 2585)), 1, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0019 : BasePool := (.leaf ⟨((-665, -1540, 5620), (-4180,
    -3815, -1540), (4060, -4180, -665)), 3, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0020 : BasePool := (.node gPool2p36_pool36Part0018
    gPool2p36_pool36Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0021 : BasePool := (.node gPool2p36_pool36Part0017
    gPool2p36_pool36Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0022 : BasePool := (.leaf ⟨((-2925, 3990,
    3150), (5082, 2205, 1926), (126, 3690, -4557)), 0, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0023 : BasePool := (.leaf ⟨((-765, 5310, -2370),
    (2142, -1965, -5094), (-5406, -1530, -1683)), 0, 2, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0024 : BasePool := (.node gPool2p36_pool36Part0022
    gPool2p36_pool36Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0025 : BasePool := (.leaf ⟨((765, 3990,
    -4230), (102, -4275, -4014), (-5814, 450, -627)), 0, 2, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0026 : BasePool := (.leaf ⟨((-4131, -210, 4158),
    (-3570, -2835, -3690), (2142, -5130, 1869)), 0, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0027 : BasePool := (.node gPool2p36_pool36Part0025
    gPool2p36_pool36Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0028 : BasePool := (.node gPool2p36_pool36Part0024
    gPool2p36_pool36Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0029 : BasePool := (.node gPool2p36_pool36Part0021
    gPool2p36_pool36Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0030 : BasePool := (.node gPool2p36_pool36Part0014
    gPool2p36_pool36Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0031 : BasePool := (.leaf ⟨((-415, -5540, 1880), (-4580,
    -865, -3560), (3640, -1720, -4265)), 3, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0032 : BasePool := (.leaf ⟨((-2215, -3860, -3820), (2980,
    2585, -4340), (4540, -3580, 985)), 3, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0033 : BasePool := (.node gPool2p36_pool36Part0031
    gPool2p36_pool36Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0034 : BasePool := (.leaf ⟨((-45, -1710, -5610), (-5742,
    1155, -306), (1194, 5490, -1683)), 0, 2, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0035 : BasePool := (.leaf ⟨((5571, 630, -1722), (630,
    4515,
    3690), (1722, -3690, 4221)), 0, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0036 : BasePool := (.node gPool2p36_pool36Part0034
    gPool2p36_pool36Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0037 : BasePool := (.node gPool2p36_pool36Part0033
    gPool2p36_pool36Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0038 : BasePool := (.leaf ⟨((4515, 1710, -3330), (2718,
    -5085, 1074), (-2574, -2370, -4707)), 0, 2, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0039 : BasePool := (.leaf ⟨((-765, -4590, 3570), (3762,
    2355, 3834), (-4434, 2790, 2637)), 0, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0040 : BasePool := (.node gPool2p36_pool36Part0038
    gPool2p36_pool36Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0041 : BasePool := (.leaf ⟨((-3645, -2754, 3678), (-4590,
    2397, -2754), (-210, -4590, -3645)), 0, 5, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0042 : BasePool := (.leaf ⟨((765, 102, -5814), (1290,
    5715,
    270), (5670, -1314, 723)), 0, 5, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0043 : BasePool := (.node gPool2p36_pool36Part0041
    gPool2p36_pool36Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0044 : BasePool := (.node gPool2p36_pool36Part0040
    gPool2p36_pool36Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0045 : BasePool := (.node gPool2p36_pool36Part0037
    gPool2p36_pool36Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0046 : BasePool := (.leaf ⟨((-1965, 3330, 4410), (-4770,
    1341, -3138), (-2790, -4638,
    2259)), 0, 6, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0047 : BasePool := (.leaf ⟨((-535, 1360, -5680), (-2320,
    5185, 1460), (5360, 2380, 65)),
    3, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0048 : BasePool := (.node gPool2p36_pool36Part0046
    gPool2p36_pool36Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0049 : BasePool := (.leaf ⟨((2615, 4000, -3400), (-1600,
    4225, 3740), (5000, -740, 2975)),
    3, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0050 : BasePool := (.leaf ⟨((-4221, 1722, 3690), (-1722,
    -5571, 630), (3690, -630, 4515)), 0, 1,
    13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0051 : BasePool := (.node gPool2p36_pool36Part0049
    gPool2p36_pool36Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0052 : BasePool := (.node gPool2p36_pool36Part0048
    gPool2p36_pool36Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0053 : BasePool := (.leaf ⟨((1683, 3894, -4050), (5610,
    -1395, 990), (-306, -4158,
    -4125)), 0, 1, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0054 : BasePool := (.leaf ⟨((2397, 5346, -270), (4590,
    -2205, -2910), (-2754, 978,
    -5085)), 0, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0055 : BasePool := (.node gPool2p36_pool36Part0053
    gPool2p36_pool36Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0056 : BasePool := (.leaf ⟨((-2637, 3570, -3834), (4434,
    -765, -3762), (-2790,
    -4590, -2355)), 0, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0057 : BasePool := (.leaf ⟨((-765, -5310, 2370), (-2142,
    -1965, -5094), (5406,
    -1530, -1683)), 0, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0058 : BasePool := (.node gPool2p36_pool36Part0056
    gPool2p36_pool36Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0059 : BasePool := (.node gPool2p36_pool36Part0055
    gPool2p36_pool36Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0060 : BasePool := (.node gPool2p36_pool36Part0052
    gPool2p36_pool36Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0061 : BasePool := (.node gPool2p36_pool36Part0045
    gPool2p36_pool36Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0062 : BasePool := (.node gPool2p36_pool36Part0030
    gPool2p36_pool36Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0063 : BasePool := (.leaf ⟨((-765, 1530,
    -5610), (4230, 4029, 522), (3990, -3978, -1629)), 0, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0064 : BasePool := (.leaf ⟨((2205, 978, 5346),
    (-2910, 5085, 270), (-4590, -2754, 2397)), 0, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0065 : BasePool := (.node gPool2p36_pool36Part0063
    gPool2p36_pool36Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0066 : BasePool := (.leaf ⟨((-675, 1614, 5598),
    (-1950, -5373, 1314), (5490, -1710, 1155)), 0, 6, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0067 : BasePool := (.leaf ⟨((-4993, -3040, 476), (2800,
    -4865, -1700), (1276, -1220, 5593)), 1, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0068 : BasePool := (.node gPool2p36_pool36Part0066
    gPool2p36_pool36Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0069 : BasePool := (.node gPool2p36_pool36Part0065
    gPool2p36_pool36Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0070 : BasePool := (.leaf ⟨((4375, -2240,
    -3200), (3904, 2665, 3472), (128, -4720, 3479)), 1, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0071 : BasePool := (.leaf ⟨((1433, 5660, -556),
    (-5380, 1535, 1760), (1844, 80, 5567)), 1, 2, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0072 : BasePool := (.node gPool2p36_pool36Part0070
    gPool2p36_pool36Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0073 : BasePool := (.leaf ⟨((-4697, -1820, 3004),
    (3460, -1535, 4480), (-604, 5360, 2303)), 1, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0074 : BasePool := (.leaf ⟨((-2657, 220, 5224), (740,
    -5785, 620), (5176, 940, 2593)), 1, 2, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0075 : BasePool := (.node gPool2p36_pool36Part0073
    gPool2p36_pool36Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0076 : BasePool := (.node gPool2p36_pool36Part0072
    gPool2p36_pool36Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0077 : BasePool := (.node gPool2p36_pool36Part0069
    gPool2p36_pool36Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0078 : BasePool := (.leaf ⟨((-2975, 1240,
    4900), (-1496, 5215, -2228), (-4828, -2380, -2329)), 1, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0079 : BasePool := (.leaf ⟨((-2215, -340,
    5420), (2636, -5185, 752), (4748, 2720, 2111)), 1, 3, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0080 : BasePool := (.node gPool2p36_pool36Part0078
    gPool2p36_pool36Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0081 : BasePool := (.leaf ⟨((-985, 140,
    5780), (5236, -2465, 952), (2452, 5320, 289)), 1, 3, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0082 : BasePool := (.leaf ⟨((4415, 560, -3820),
    (3136, -3905, 3052), (-2252, -4340, -3239)), 1, 3, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0083 : BasePool := (.node gPool2p36_pool36Part0081
    gPool2p36_pool36Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0084 : BasePool := (.node gPool2p36_pool36Part0080
    gPool2p36_pool36Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0085 : BasePool := (.leaf ⟨((2839,
    -2720, -4352), (-352, -5065, 2936), (-5120, -1160, -2615)), 1, 3, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0086 : BasePool := (.leaf ⟨((-3743,
    -1976, 4060), (-3976, -1057, -4180), (2140, -5420, -665)), 1, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0087 : BasePool := (.node gPool2p36_pool36Part0085
    gPool2p36_pool36Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0088 : BasePool := (.leaf ⟨((-3545, -3140, 3460), (-3932,
    4351, -80), (-2524, -2368, -4735)), 1, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0089 : BasePool := (.leaf ⟨((4505, 1460, -3460), (-1972,
    -3679, -4120), (-3196, 4328, -2335)), 1, 4, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0090 : BasePool := (.node gPool2p36_pool36Part0088
    gPool2p36_pool36Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0091 : BasePool := (.node gPool2p36_pool36Part0087
    gPool2p36_pool36Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0092 : BasePool := (.node gPool2p36_pool36Part0084
    gPool2p36_pool36Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0093 : BasePool := (.node gPool2p36_pool36Part0077
    gPool2p36_pool36Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0094 : BasePool := (.leaf ⟨((1705, -3944, -3992), (4840,
    3145, -1040), (2840, -2992, 4169)),
    1, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0095 : BasePool := (.leaf ⟨((-4865, 1360, 2980), (-3200,
    -833, -4844), (-700, -5644, 1433)), 1, 5,
    3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0096 : BasePool := (.node gPool2p36_pool36Part0094
    gPool2p36_pool36Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0097 : BasePool := (.leaf ⟨((-1535, -1820, -5360),
    (-3460,
    4697, -604), (4480, 3004, -2303)), 1,
    5, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0098 : BasePool := (.leaf ⟨((2215, 4132, -3524), (-5380,
    1151, -2032), (-740, 4000, 4225)), 1, 5, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0099 : BasePool := (.node gPool2p36_pool36Part0097
    gPool2p36_pool36Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0100 : BasePool := (.node gPool2p36_pool36Part0096
    gPool2p36_pool36Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0101 : BasePool := (.leaf ⟨((3455, 4448, -1636), (-3440,
    961, -4652), (-3260, 3700, 3175)),
    1, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0102 : BasePool := (.leaf ⟨((3145, -2072, -4496), (-4760,
    -2729, -2072), (-1360, 4760, -3145)), 1,
    5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0103 : BasePool := (.node gPool2p36_pool36Part0101
    gPool2p36_pool36Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0104 : BasePool := (.leaf ⟨((5185, 2740, -80), (340,
    -473,
    5836), (2720, -5164, -577)), 1, 5,
    17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0105 : BasePool := (.leaf ⟨((-935, -1220, -5660), (-4420,
    -3553, 1496), (-3740, 4504, -353)), 1, 5, 17,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0106 : BasePool := (.node gPool2p36_pool36Part0104
    gPool2p36_pool36Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0107 : BasePool := (.node gPool2p36_pool36Part0103
    gPool2p36_pool36Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0108 : BasePool := (.node gPool2p36_pool36Part0100
    gPool2p36_pool36Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0109 : BasePool := (.leaf ⟨((-425, -5576, 1768), (-5240,
    -425, -2600), (2600, -1768,
    -4951)), 1, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0110 : BasePool := (.leaf ⟨((-4735, 2816, 2012), (3440,
    3455, 3260), (380, 3812, -4441)),
    1, 6, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0111 : BasePool := (.node gPool2p36_pool36Part0109
    gPool2p36_pool36Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0112 : BasePool := (.leaf ⟨((985, -3356, 4708), (5660,
    -415,
    -1480), (1180, 4792, 3169)), 1,
    6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0113 : BasePool := (.leaf ⟨((-425, 2872, -5096), (-3400,
    -4279, -2128), (-4760, 2800, 1975)), 1, 6,
    17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0114 : BasePool := (.node gPool2p36_pool36Part0112
    gPool2p36_pool36Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0115 : BasePool := (.node gPool2p36_pool36Part0111
    gPool2p36_pool36Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0116 : BasePool := (.leaf ⟨((-5185, -1708, 2144), (2380,
    -5081, 1708), (1360, 2380,
    5185)), 1, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0117 : BasePool := (.leaf ⟨((-3073, -4964, 560), (-3964,
    2023, -3820), (3040, -2380,
    -4415)), 3, 1, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0118 : BasePool := (.node gPool2p36_pool36Part0116
    gPool2p36_pool36Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0119 : BasePool := (.leaf ⟨((1255, 4340, -3740), (-4492,
    -1631, -3400), (-3556,
    3592, 2975)), 3, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0120 : BasePool := (.leaf ⟨((1193, 2824, 5000), (-5624,
    -457, 1600), (1160, -5120,
    2615)), 3, 1, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0121 : BasePool := (.node gPool2p36_pool36Part0119
    gPool2p36_pool36Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0122 : BasePool := (.node gPool2p36_pool36Part0118
    gPool2p36_pool36Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0123 : BasePool := (.node gPool2p36_pool36Part0115
    gPool2p36_pool36Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0124 : BasePool := (.node gPool2p36_pool36Part0108
    gPool2p36_pool36Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0125 : BasePool := (.node gPool2p36_pool36Part0093
    gPool2p36_pool36Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0126 : BasePool := (.node gPool2p36_pool36Part0062
    gPool2p36_pool36Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0127 : BasePool := (.leaf ⟨((1255, 5540,
    -1460), (-388, -1409, -5680), (-5716, 1312, 65)), 3, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0128 : BasePool := (.leaf ⟨((-3521, -2128, 4180),
    (3040, 2945, 4060), (-3572, 4604, -665)), 3, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0129 : BasePool := (.node gPool2p36_pool36Part0127
    gPool2p36_pool36Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0130 : BasePool := (.leaf ⟨((2303, 1504, 5180),
    (-4496, 3647, 940), (-2980, -4340, 2585)), 3, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0131 : BasePool := (.leaf ⟨((-3553, 3196, -3400),
    (4604, 3097, -1900), (760, -3820, -4385)), 3, 1, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0132 : BasePool := (.node gPool2p36_pool36Part0130
    gPool2p36_pool36Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0133 : BasePool := (.node gPool2p36_pool36Part0129
    gPool2p36_pool36Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0134 : BasePool := (.leaf ⟨((-4135,
    -3740, 1820), (476, -2975, -5032), (4132, -3400, 2401)), 3, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0135 : BasePool := (.leaf ⟨((935, 340,
    5780), (-1516, 5665, -88), (-5588, -1480, 991)), 3, 2, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0136 : BasePool := (.node gPool2p36_pool36Part0134
    gPool2p36_pool36Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0137 : BasePool := (.leaf ⟨((1375, -2740,
    -5000), (-1396, 4825, -3028), (5528, 1900, 479)), 3, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0138 : BasePool := (.leaf ⟨((1831, -2980, 4708),
    (-892, 4735, 3344), (-5500, -1760, 1025)), 3, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0139 : BasePool := (.node gPool2p36_pool36Part0137
    gPool2p36_pool36Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0140 : BasePool := (.node gPool2p36_pool36Part0136
    gPool2p36_pool36Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0141 : BasePool := (.node gPool2p36_pool36Part0133
    gPool2p36_pool36Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0142 : BasePool := (.leaf ⟨((1921, 2720, 4828), (3728,
    -4415, 1004), (4100, 2740, -3175)), 3, 2, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0143 : BasePool := (.leaf ⟨((-767, 5120, -2756), (-5680,
    -65, 1460), (1244, 2860, 4967)), 3, 2, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0144 : BasePool := (.node gPool2p36_pool36Part0142
    gPool2p36_pool36Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0145 : BasePool := (.leaf ⟨((-4063, 3400, 2516), (-3560,
    -865, -4580), (-2284, -4700, 2663)), 3, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0146 : BasePool := (.leaf ⟨((-1847, -4480, 3304), (-2240,
    3785, 3880), (-5096, -40, -2903)), 3, 2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0147 : BasePool := (.node gPool2p36_pool36Part0145
    gPool2p36_pool36Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0148 : BasePool := (.node gPool2p36_pool36Part0144
    gPool2p36_pool36Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0149 : BasePool := (.leaf ⟨((-2329, 340, 5372), (172,
    5855,
    -296), (-5380, 40, -2335)), 3, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0150 : BasePool := (.leaf ⟨((-1375, 5260, -2200), (-5644,
    -935, 1292), (808, 2420, 5281)), 3, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0151 : BasePool := (.node gPool2p36_pool36Part0149
    gPool2p36_pool36Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0152 : BasePool := (.leaf ⟨((-2527, -1160, -5164), (2680,
    -5215, -140), (-4564, -2420, 2777)), 3, 3, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0153 : BasePool := (.leaf ⟨((359, 700, -5812), (-2212,
    -5375, -784), (-5420, 2240, -65)), 3, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0154 : BasePool := (.node gPool2p36_pool36Part0152
    gPool2p36_pool36Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0155 : BasePool := (.node gPool2p36_pool36Part0151
    gPool2p36_pool36Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0156 : BasePool := (.node gPool2p36_pool36Part0148
    gPool2p36_pool36Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0157 : BasePool := (.node gPool2p36_pool36Part0141
    gPool2p36_pool36Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0158 : BasePool := (.leaf ⟨((3713, 1180, -4384), (4540,
    -985, 3580), (-16, -5660,
    -1537)), 3, 3, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0159 : BasePool := (.leaf ⟨((2465, -4340, 3080), (-5236,
    -2585, 548), (952, -2980,
    -4961)), 3, 3, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0160 : BasePool := (.node gPool2p36_pool36Part0158
    gPool2p36_pool36Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0161 : BasePool := (.leaf ⟨((-2975, 4760, -1700), (-4216,
    -3425, -2212), (-2788,
    100, 5159)), 3, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0162 : BasePool := (.leaf ⟨((3295, 4760, -940), (-2632,
    799,
    -5180), (-4076, 3332,
    2585)), 4, 1, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0163 : BasePool := (.node gPool2p36_pool36Part0161
    gPool2p36_pool36Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0164 : BasePool := (.node gPool2p36_pool36Part0160
    gPool2p36_pool36Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0165 : BasePool := (.leaf ⟨((-679, 4828, -3260), (-1700,
    2975, 4760),
    (5572, 1496, 1055)), 4, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0166 : BasePool := (.leaf ⟨((-2431, 2992, 4420), (-5120,
    65,
    -2860), (-1508,
    -5044, 2585)), 4, 1, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0167 : BasePool := (.node gPool2p36_pool36Part0165
    gPool2p36_pool36Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0168 : BasePool := (.leaf ⟨((1225, 5600, -1240), (-1888,
    1591, 5320), (5416,
    -712, 2135)), 4, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0169 : BasePool := (.leaf ⟨((-2215, 340, -5420), (-2636,
    -5185, 752), (-4748, 2720,
    2111)), 4, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0170 : BasePool := (.node gPool2p36_pool36Part0168
    gPool2p36_pool36Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0171 : BasePool := (.node gPool2p36_pool36Part0167
    gPool2p36_pool36Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0172 : BasePool := (.node gPool2p36_pool36Part0164
    gPool2p36_pool36Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0173 : BasePool := (.leaf ⟨((3041, 3580, -3512), (4988,
    -2585,
    1684), (-520, -3860, -4385)), 4, 2, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0174 : BasePool := (.leaf ⟨((95, -4940, 3160), (5644,
    935,
    1292),
    (-1592, 3020, 4769)), 4, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0175 : BasePool := (.node gPool2p36_pool36Part0173
    gPool2p36_pool36Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0176 : BasePool := (.leaf ⟨((-3391, 1360, 4588), (1088,
    5695, -884),
    (-4660, 340, -3545)), 4, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0177 : BasePool := (.leaf ⟨((-1921, 1360, -5372), (128,
    5695, 1396), (5540,
    340, -1895)), 4, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0178 : BasePool := (.node gPool2p36_pool36Part0176
    gPool2p36_pool36Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0179 : BasePool := (.node gPool2p36_pool36Part0175
    gPool2p36_pool36Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0180 : BasePool := (.leaf ⟨((1313, -3860, 4216), (5420,
    2215, 340),
    (-1816, 3820, 4063)), 4, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0181 : BasePool := (.leaf ⟨((-2657, -220, -5224), (-740,
    -5785, 620), (-5176,
    940, 2593)), 4, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0182 : BasePool := (.node gPool2p36_pool36Part0180
    gPool2p36_pool36Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0183 : BasePool := (.leaf ⟨((-2975, -1240, -4900), (1496,
    5215, -2228), (4828,
    -2380, -2329)), 4, 3, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0184 : BasePool := (.leaf ⟨((3007, 5024, -340), (976,
    -193,
    5780), (4940, -3020,
    -935)), 4, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0185 : BasePool := (.node gPool2p36_pool36Part0183
    gPool2p36_pool36Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0186 : BasePool := (.node gPool2p36_pool36Part0182
    gPool2p36_pool36Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0187 : BasePool := (.node gPool2p36_pool36Part0179
    gPool2p36_pool36Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0188 : BasePool := (.node gPool2p36_pool36Part0172
    gPool2p36_pool36Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0189 : BasePool := (.node gPool2p36_pool36Part0157
    gPool2p36_pool36Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0190 : BasePool := (.leaf ⟨((-1481, 5408, -1720),
    (-3040, 745, 4960), (4792, 2144, 2615)), 4, 4, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0191 : BasePool := (.leaf ⟨((5471, 472, -2060), (760,
    4895, 3140), (1972, -3196, 4505)), 4, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0192 : BasePool := (.node gPool2p36_pool36Part0190
    gPool2p36_pool36Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0193 : BasePool := (.leaf ⟨((1943, -3824, 4000), (4624,
    -1207, -3400), (3040, 4280, 2615)), 4, 4, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0194 : BasePool := (.leaf ⟨((2975, -1700, -4760), (4828,
    -679,
    3260), (-1496, -5572, 1055)), 4, 4, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0195 : BasePool := (.node gPool2p36_pool36Part0193
    gPool2p36_pool36Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0196 : BasePool := (.node gPool2p36_pool36Part0192
    gPool2p36_pool36Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0197 : BasePool := (.leaf ⟨((1705, 3944, 3992),
    (-4840, 3145, -1040), (-2840, -2992, 4169)), 4, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0198 : BasePool := (.leaf ⟨((-1985, 2516, -4912),
    (-2060, 4505, 3140), (5120, 2788, -641)), 4, 5, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0199 : BasePool := (.node gPool2p36_pool36Part0197
    gPool2p36_pool36Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0200 : BasePool := (.leaf ⟨((-385, 3808, 4444),
    (4720, -2431, 2492), (3460, 3740, -2905)), 4, 5, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0201 : BasePool := (.leaf ⟨((4735, 1328, -3196), (2720,
    1921, 4828), (2140, -5380, 935)), 4, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0202 : BasePool := (.node gPool2p36_pool36Part0200
    gPool2p36_pool36Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0203 : BasePool := (.node gPool2p36_pool36Part0199
    gPool2p36_pool36Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0204 : BasePool := (.node gPool2p36_pool36Part0196
    gPool2p36_pool36Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0205 : BasePool := (.leaf ⟨((2215, 3860,
    -3820), (5420, -1313, 1816), (340, -4216, -4063)), 4, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0206 : BasePool := (.leaf ⟨((-425, 5096,
    -2872), (4760, 1975, 2800), (3400, -2128, -4279)), 4, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0207 : BasePool := (.node gPool2p36_pool36Part0205
    gPool2p36_pool36Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0208 : BasePool := (.leaf ⟨((-2335,
    -296, -5372), (-40, -5855, 340), (-5380, 172, 2329)), 4, 6, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0209 : BasePool := (.leaf ⟨((985, 1484, 5588),
    (-4340, 3935, -280), (-3820, -4088, 1759)), 4, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0210 : BasePool := (.node gPool2p36_pool36Part0208
    gPool2p36_pool36Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0211 : BasePool := (.node gPool2p36_pool36Part0207
    gPool2p36_pool36Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0212 : BasePool := (.leaf ⟨((865,
    -1528, -5596), (1720, 5471, -1228), (5540, -1460, 1255)), 4, 6, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0213 : BasePool := (.leaf ⟨((-4505,
    -3244, 1892), (-340, 3295, 4840), (-3740, 3608, -2719)), 4, 6, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0214 : BasePool := (.node gPool2p36_pool36Part0212
    gPool2p36_pool36Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0215 : BasePool := (.leaf ⟨((989,
    5750, -598), (-2530, -115, -5290), (-5198, 1150, 2461)), 1, 2, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0216 : BasePool := (.leaf ⟨((-833, 5780,
    -544), (5644, 935, 1292), (1360, -340, -5695)), 4, 2, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0217 : BasePool := (.node gPool2p36_pool36Part0215
    gPool2p36_pool36Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0218 : BasePool := (.node gPool2p36_pool36Part0214
    gPool2p36_pool36Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0219 : BasePool := (.node gPool2p36_pool36Part0211
    gPool2p36_pool36Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0220 : BasePool := (.node gPool2p36_pool36Part0204
    gPool2p36_pool36Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0221 : BasePool := (.leaf ⟨((1865, -5360, 1480), (-80,
    1535,
    5660), (-5560, -1820, 415)), 4, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0222 : BasePool := (.leaf ⟨((865, 3400, -4700), (-5800,
    425,
    -760), (-100, 4760, 3425)), 1, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0223 : BasePool := (.node gPool2p36_pool36Part0221
    gPool2p36_pool36Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0224 : BasePool := (.leaf ⟨((-3425, 760, -4700), (-4760,
    -425, 3400), (100, 5800, 865)), 1, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0225 : BasePool := (.leaf ⟨((-935,
    340, -5780), (-5380, -2215, 740), (-2140, 5420, 665)), 1, 0, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0226 : BasePool := (.node gPool2p36_pool36Part0224
    gPool2p36_pool36Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0227 : BasePool := (.node gPool2p36_pool36Part0223
    gPool2p36_pool36Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0228 : BasePool := (.leaf ⟨((-3145, 3440, 3560), (1360,
    -3455, 4540), (4760, 3260, 1055)), 1, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0229 : BasePool := (.leaf ⟨((5015, -2720, -1360), (-1760,
    -4735, 2980), (-2480, -2140, -4865)), 3, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0230 : BasePool := (.node gPool2p36_pool36Part0228
    gPool2p36_pool36Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0231 : BasePool := (.leaf ⟨((2615, -1160, 5120), (1720,
    -5215, -2060), (4960, 2420, -1985)), 3, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0232 : BasePool := (.leaf ⟨((-1341, 1062, -5610), (5562,
    -1059, -1530), (-1290, -5670, -765)), 0, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0233 : BasePool := (.node gPool2p36_pool36Part0231
    gPool2p36_pool36Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0234 : BasePool := (.node gPool2p36_pool36Part0230
    gPool2p36_pool36Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0235 : BasePool := (.node gPool2p36_pool36Part0227
    gPool2p36_pool36Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0236 : BasePool := (.leaf ⟨((5571, -1722, 630), (1722,
    4221,
    -3690), (630, 3690, 4515)), 0, 1, 11,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0237 : BasePool := (.leaf ⟨((-4995, 990, 2910), (3006,
    2733,
    4230), (-642, 5094, -2835)), 0, 1, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0238 : BasePool := (.node gPool2p36_pool36Part0236
    gPool2p36_pool36Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0239 : BasePool := (.leaf ⟨((2349, -4518, -2910), (-1782,
    -3651, 4230), (-5070, -810, -2835)), 0, 1, 16,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0240 : BasePool := (.leaf ⟨((1869, -3690, 4158), (-5130,
    -2835, -210), (2142, -3570, -4131)), 0, 3, 12,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0241 : BasePool := (.node gPool2p36_pool36Part0239
    gPool2p36_pool36Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0242 : BasePool := (.node gPool2p36_pool36Part0238
    gPool2p36_pool36Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0243 : BasePool := (.leaf ⟨((1155, 4410, -3690), (1926,
    -3843, -3990), (-5418, -426,
    -2205)), 0, 4, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0244 : BasePool := (.leaf ⟨((1155, -306, 5742), (-5490,
    1683, 1194), (-1710, -5610, 45)),
    0, 5, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0245 : BasePool := (.node gPool2p36_pool36Part0243
    gPool2p36_pool36Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0246 : BasePool := (.leaf ⟨((-5449, -760, -2032), (2168,
    -1705, -5176), (80, -5560, 1865)),
    1, 2, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0247 : BasePool := (.leaf ⟨((-865, -5800, -100), (5800,
    -863, -116), (100, -116, 5863)), 1, 6, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0248 : BasePool := (.node gPool2p36_pool36Part0246
    gPool2p36_pool36Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0249 : BasePool := (.node gPool2p36_pool36Part0245
    gPool2p36_pool36Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0250 : BasePool := (.node gPool2p36_pool36Part0242
    gPool2p36_pool36Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0251 : BasePool := (.node gPool2p36_pool36Part0235
    gPool2p36_pool36Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0252 : BasePool := (.node gPool2p36_pool36Part0220
    gPool2p36_pool36Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0253 : BasePool := (.node gPool2p36_pool36Part0189
    gPool2p36_pool36Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0254 : BasePool := (.node gPool2p36_pool36Part0126
    gPool2p36_pool36Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0255 : BasePool := (.leaf ⟨((5015, -928, -2896),
    (-2720, 1129, -5072), (1360, 5680, 535)), 1, 6, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0256 : BasePool := (.leaf ⟨((-5537, 884, 1720), (1484,
    5287, 2060), (-1240, 2380, -5215)), 3, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0257 : BasePool := (.node gPool2p36_pool36Part0255
    gPool2p36_pool36Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0258 : BasePool := (.leaf ⟨((-3647, 1904, 4180), (3904,
    4097, 1540), (-2420, 3740, -3815)), 3, 1, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0259 : BasePool := (.leaf ⟨((-5065, -2720, 1160), (-352,
    2839,
    5120), (-2936, 4352, -2615)), 3, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0260 : BasePool := (.node gPool2p36_pool36Part0258
    gPool2p36_pool36Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0261 : BasePool := (.node gPool2p36_pool36Part0257
    gPool2p36_pool36Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0262 : BasePool := (.leaf ⟨((-1601, -5068, -2480),
    (5420, -665, -2140), (1568, -2876, 4865)), 3, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0263 : BasePool := (.leaf ⟨((5761, 848, 700), (320,
    -4865, 3260), (1052, -3164, -4825)), 3, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0264 : BasePool := (.node gPool2p36_pool36Part0262
    gPool2p36_pool36Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0265 : BasePool := (.leaf ⟨((767, -1244, -5680),
    (-2756, 4967, -1460), (5120, 2860, 65)), 3, 1, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0266 : BasePool := (.leaf ⟨((-1025, 3740, -4400), (-5764,
    -935, 548), (-352, 4420, 3839)), 3, 2, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0267 : BasePool := (.node gPool2p36_pool36Part0265
    gPool2p36_pool36Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0268 : BasePool := (.node gPool2p36_pool36Part0264
    gPool2p36_pool36Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0269 : BasePool := (.node gPool2p36_pool36Part0261
    gPool2p36_pool36Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0270 : BasePool := (.leaf ⟨((1225, 4760,
    -3200), (-5224, -425, -2632), (-2368, 3400, 4151)), 3, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0271 : BasePool := (.leaf ⟨((-3415, -4760,
    -280), (-1064, 425, 5752), (-4648, 3400, -1111)), 3, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0272 : BasePool := (.node gPool2p36_pool36Part0270
    gPool2p36_pool36Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0273 : BasePool := (.leaf ⟨((-2665,
    -1040, 5120), (-4624, 3145, -1768), (-2432, -4840, -2249)), 3, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0274 : BasePool := (.leaf ⟨((-4711,
    3052, -1700), (2900, 1825, -4760), (-1948, -4664, -2975)), 4, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0275 : BasePool := (.node gPool2p36_pool36Part0273
    gPool2p36_pool36Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0276 : BasePool := (.node gPool2p36_pool36Part0272
    gPool2p36_pool36Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0277 : BasePool := (.leaf ⟨((-4825, 1900, 2740), (3028,
    479,
    5000), (1396, 5528, -1375)), 4, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0278 : BasePool := (.leaf ⟨((-3545, 3140, -3460), (3932,
    4351, -80), (2524, -2368, -4735)), 4, 1, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0279 : BasePool := (.node gPool2p36_pool36Part0277
    gPool2p36_pool36Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0280 : BasePool := (.leaf ⟨((-551, 2900, -5068), (5332,
    -1825, -1624), (-2380, -4760, -2465)), 4, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0281 : BasePool := (.leaf ⟨((767, 5680, -1244), (-5120,
    65,
    -2860), (-2756, 1460, 4967)), 4, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0282 : BasePool := (.node gPool2p36_pool36Part0280
    gPool2p36_pool36Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0283 : BasePool := (.node gPool2p36_pool36Part0279
    gPool2p36_pool36Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0284 : BasePool := (.node gPool2p36_pool36Part0276
    gPool2p36_pool36Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0285 : BasePool := (.node gPool2p36_pool36Part0269
    gPool2p36_pool36Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0286 : BasePool := (.leaf ⟨((-5471, -1972, -760), (-2060,
    4505, 3140), (-472, 3196, -4895)),
    4, 4, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0287 : BasePool := (.leaf ⟨((-5735, 740, 980), (-1220,
    -3967, -4144), (140, -4256, 4033)), 4, 6,
    15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0288 : BasePool := (.node gPool2p36_pool36Part0286
    gPool2p36_pool36Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0289 : BasePool := (.leaf ⟨((-5849, -340, -268), (-268,
    5695, -1376), (340, -1360, -5695)), 4,
    3, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0290 : BasePool := (.leaf ⟨((-425, -2632, -5224), (3400,
    4151, -2368), (4760, -3200, 1225)), 4, 6, 18,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0291 : BasePool := (.node gPool2p36_pool36Part0289
    gPool2p36_pool36Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0292 : BasePool := (.node gPool2p36_pool36Part0288
    gPool2p36_pool36Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0293 : BasePool := (.leaf ⟨((-115, -4370, 3910), (2530,
    -3565, -3910), (5290, 1610, 1955)),
    4, 0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0294 : BasePool := (.leaf ⟨((3105, -1656, 4692), (-2760,
    -5175, 0), (4140, -2208, -3519)), 0, 5, 4,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0295 : BasePool := (.node gPool2p36_pool36Part0293
    gPool2p36_pool36Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0296 : BasePool := (.leaf ⟨((1055, 1540, 5560), (-3140,
    4895, -760), (-4840, -2840, 1705)), 4, 0, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0297 : BasePool := (.leaf ⟨((-2135, -5000, 2200), (-2200,
    -1375, -5260), (5000, -2740, -1375)), 1, 0, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0298 : BasePool := (.node gPool2p36_pool36Part0296
    gPool2p36_pool36Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0299 : BasePool := (.node gPool2p36_pool36Part0295
    gPool2p36_pool36Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0300 : BasePool := (.node gPool2p36_pool36Part0292
    gPool2p36_pool36Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0301 : BasePool := (.leaf ⟨((-2215, -3860, 3820), (2980,
    2585, 4340), (-4540, 3580,
    985)), 4, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0302 : BasePool := (.leaf ⟨((-1865, -4400, 3400), (-80,
    3607, 4624), (-5560, 1424, -1207)),
    1, 6, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0303 : BasePool := (.node gPool2p36_pool36Part0301
    gPool2p36_pool36Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0304 : BasePool := (.leaf ⟨((765, 4590, -3570), (-3990,
    -2205, -3690), (-4230, 2910, 2835)),
    0, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0305 : BasePool := (.leaf ⟨((5065, -1160, -2720), (-1480,
    -5665, -340), (-2560, 980, -5185)), 1,
    0, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0306 : BasePool := (.node gPool2p36_pool36Part0304
    gPool2p36_pool36Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0307 : BasePool := (.node gPool2p36_pool36Part0303
    gPool2p36_pool36Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0308 : BasePool := (.leaf ⟨((-793, -5500, -1876), (4900,
    385, -3200), (3124, -2000,
    4543)), 1, 3, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0309 : BasePool := (.leaf ⟨((-2975, 4760, 1700), (5032,
    2975, 476), (-476, 1700, -5593)),
    4, 2, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0310 : BasePool := (.node gPool2p36_pool36Part0308
    gPool2p36_pool36Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0311 : BasePool := (.leaf ⟨((1985, 2420, -4960), (-2060,
    5215, 1720), (5120, 1160, 2615)),
    1, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0312 : BasePool := (.leaf ⟨((3645, 1290, -4410), (2922,
    -4995, 954), (-3546, -2790, -3747)), 0, 3,
    16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0313 : BasePool := (.node gPool2p36_pool36Part0311
    gPool2p36_pool36Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0314 : BasePool := (.node gPool2p36_pool36Part0310
    gPool2p36_pool36Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0315 : BasePool := (.node gPool2p36_pool36Part0307
    gPool2p36_pool36Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0316 : BasePool := (.node gPool2p36_pool36Part0300
    gPool2p36_pool36Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0317 : BasePool := (.node gPool2p36_pool36Part0285
    gPool2p36_pool36Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0318 : BasePool := (.leaf ⟨((-1375, -2740, 5000), (-5260,
    -1375,
    -2200), (2200, -5000, -2135)), 1, 0, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0319 : BasePool := (.leaf ⟨((865, -3400, 4700), (5800,
    425,
    -760),
    (100, 4760, 3425)), 4, 0, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0320 : BasePool := (.node gPool2p36_pool36Part0318
    gPool2p36_pool36Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0321 : BasePool := (.leaf ⟨((5229, 1290, 2322), (1290,
    -5715, 270),
    (2322, 270, -5379)), 0, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0322 : BasePool := (.leaf ⟨((-5427, 210, 2214), (1614,
    -3645, 4302), (1530,
    4590, 3315)), 0, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0323 : BasePool := (.node gPool2p36_pool36Part0321
    gPool2p36_pool36Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0324 : BasePool := (.node gPool2p36_pool36Part0320
    gPool2p36_pool36Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0325 : BasePool := (.leaf ⟨((1921, -2720, 4828), (-1328,
    4735, 3196),
    (-5380, -2140, 935)), 1, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0326 : BasePool := (.leaf ⟨((-5737, 80, -1216), (-80,
    5815,
    760), (1216, 760,
    -5687)), 1, 2, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0327 : BasePool := (.node gPool2p36_pool36Part0325
    gPool2p36_pool36Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0328 : BasePool := (.leaf ⟨((-1313, 2284, -5240), (-5716,
    -487, 1220), (40, 5380,
    2335)), 1, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0329 : BasePool := (.leaf ⟨((3425, -2212, -4216), (-100,
    5159, -2788), (4760, 1700, 2975)),
    1, 5, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0330 : BasePool := (.node gPool2p36_pool36Part0328
    gPool2p36_pool36Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0331 : BasePool := (.node gPool2p36_pool36Part0327
    gPool2p36_pool36Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0332 : BasePool := (.node gPool2p36_pool36Part0324
    gPool2p36_pool36Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0333 : BasePool := (.leaf ⟨((-865, -1720, 5540), (5800,
    -353, 796), (100,
    5596, 1753)), 1, 5, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0334 : BasePool := (.leaf ⟨((1855, -1904, -5228), (2560,
    5185, -980), (4940, -1972,
    2471)), 1, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0335 : BasePool := (.node gPool2p36_pool36Part0333
    gPool2p36_pool36Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0336 : BasePool := (.leaf ⟨((5815, 760, -80), (760,
    -5687,
    1216), (80, -1216,
    -5737)), 1, 6, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0337 : BasePool := (.leaf ⟨((-425, 4760, 3400), (-5096,
    -1975, 2128), (2872, -2800,
    4279)), 3, 3, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0338 : BasePool := (.node gPool2p36_pool36Part0336
    gPool2p36_pool36Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0339 : BasePool := (.node gPool2p36_pool36Part0335
    gPool2p36_pool36Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0340 : BasePool := (.leaf ⟨((-3127, 1480, 4736), (-1480,
    5065, -2560),
    (-4736, -2560, -2327)), 3, 3, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0341 : BasePool := (.leaf ⟨((-4895, -1540, 2840), (-1276,
    -3815, -4268),
    (2968, -4180, 2849)), 4, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0342 : BasePool := (.node gPool2p36_pool36Part0340
    gPool2p36_pool36Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0343 : BasePool := (.leaf ⟨((-5225, -2608, -544), (2000,
    -4631,
    2992), (-1760, 2480, 5015)), 4, 5, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0344 : BasePool := (.leaf ⟨((-1535, -4576, 3332), (5360,
    -65, 2380),
    (-1820, 3668, 4199)), 4, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0345 : BasePool := (.node gPool2p36_pool36Part0343
    gPool2p36_pool36Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0346 : BasePool := (.node gPool2p36_pool36Part0342
    gPool2p36_pool36Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0347 : BasePool := (.node gPool2p36_pool36Part0339
    gPool2p36_pool36Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0348 : BasePool := (.node gPool2p36_pool36Part0332
    gPool2p36_pool36Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0349 : BasePool := (.leaf ⟨((4265, -3560,
    -1880), (1880, 4183, -3656), (3560, 2056, 4183)), 4, 5, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0350 : BasePool := (.leaf ⟨((2905, 3460, -3740),
    (-4660, 3545, -340), (2060, 3140, 4505)), 1, 0, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0351 : BasePool := (.node gPool2p36_pool36Part0349
    gPool2p36_pool36Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0352 : BasePool := (.leaf ⟨((-4385, -2900, -2600),
    (-1580, 4903, -2804), (3560, -1396, -4447)), 1, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0353 : BasePool := (.leaf ⟨((-4711, -1700, -3052),
    (-1948, -2975, 4664), (-2900, 4760, 1825)), 3, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0354 : BasePool := (.node gPool2p36_pool36Part0352
    gPool2p36_pool36Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0355 : BasePool := (.node gPool2p36_pool36Part0351
    gPool2p36_pool36Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0356 : BasePool := (.leaf ⟨((935,
    -5780, 340), (2420, 703, 5296), (-5260, -704, 2497)), 4, 6, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0357 : BasePool := (.leaf ⟨((-1059, -5562,
    1530), (-1062, -1341, -5610), (5670, -1290, -765)), 0, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0358 : BasePool := (.node gPool2p36_pool36Part0356
    gPool2p36_pool36Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0359 : BasePool := (.leaf ⟨((1437,
    3150, -4734), (2034, 4275, 3462), (5310, -2490, -45)), 0, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0360 : BasePool := (.leaf ⟨((-793, -4900,
    -3124), (5500, 385, -2000), (1876, -3200, 4543)), 1, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0361 : BasePool := (.node gPool2p36_pool36Part0359
    gPool2p36_pool36Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0362 : BasePool := (.node gPool2p36_pool36Part0358
    gPool2p36_pool36Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0363 : BasePool := (.node gPool2p36_pool36Part0355
    gPool2p36_pool36Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0364 : BasePool := (.leaf ⟨((-1255, -3556, -4492), (3740,
    2975, -3400), (4340, -3592, 1631)), 1, 6, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0365 : BasePool := (.leaf ⟨((287, -4100, -4184), (-700,
    4135, -4100), (5816, 700, -287)), 4, 2, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0366 : BasePool := (.node gPool2p36_pool36Part0364
    gPool2p36_pool36Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0367 : BasePool := (.leaf ⟨((-4415, 3728, 1004), (2720,
    1921, 4828), (2740, 4100, -3175)), 4, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0368 : BasePool := (.leaf ⟨((897,
    -5796, 0), (5796, 897, 0), (0, 0, 5865)), 0, 4, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0369 : BasePool := (.node gPool2p36_pool36Part0367
    gPool2p36_pool36Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0370 : BasePool := (.node gPool2p36_pool36Part0366
    gPool2p36_pool36Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0371 : BasePool := (.leaf ⟨((5405, -1610,
    1610), (322, -3565, -4646), (2254, 4370, -3197)), 3, 3, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0372 : BasePool := (.leaf ⟨((3197, 1610, 4646),
    (2254, -5405, 322), (4370, 1610, -3565)), 1, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0373 : BasePool := (.node gPool2p36_pool36Part0371
    gPool2p36_pool36Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0374 : BasePool := (.leaf ⟨((-5705, -1360, 40),
    (1360, -5695, 340), (-40, 340, 5855)), 3, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0375 : BasePool := (.leaf ⟨((-535, 5680, -1360), (-5360,
    65,
    2380), (2320, 1460, 5185)), 3, 0, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0376 : BasePool := (.node gPool2p36_pool36Part0374
    gPool2p36_pool36Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0377 : BasePool := (.node gPool2p36_pool36Part0373
    gPool2p36_pool36Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0378 : BasePool := (.node gPool2p36_pool36Part0370
    gPool2p36_pool36Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0379 : BasePool := (.node gPool2p36_pool36Part0363
    gPool2p36_pool36Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0380 : BasePool := (.node gPool2p36_pool36Part0348
    gPool2p36_pool36Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0381 : BasePool := (.node gPool2p36_pool36Part0317
    gPool2p36_pool36Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0382 : BasePool := (.leaf ⟨((-2665, -5120, 1040), (-2240,
    65, -5420), (4720, -2860, -1985)), 3, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0383 : BasePool := (.leaf ⟨((-4135, 1900, -3700), (700,
    -4825, -3260), (-4100, -2740, 3175)), 3, 0, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0384 : BasePool := (.node gPool2p36_pool36Part0382
    gPool2p36_pool36Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0385 : BasePool := (.leaf ⟨((1437, -3150, 4734), (-2034,
    4275, 3462), (-5310, -2490, -45)), 0, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0386 : BasePool := (.leaf ⟨((5085, 1074, -2718), (-2370,
    4707, -2574), (1710, 3330, 4515)), 0, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0387 : BasePool := (.node gPool2p36_pool36Part0385
    gPool2p36_pool36Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0388 : BasePool := (.node gPool2p36_pool36Part0384
    gPool2p36_pool36Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0389 : BasePool := (.leaf ⟨((2791, 4900, 1612), (-2788,
    2975, -4216), (-4340, 1240, 3745)), 1, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0390 : BasePool := (.leaf ⟨((-1753, -796, 5540), (-5596,
    353, -1720), (-100, -5800, -865)), 1, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0391 : BasePool := (.node gPool2p36_pool36Part0389
    gPool2p36_pool36Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0392 : BasePool := (.leaf ⟨((4865, 3164, 848), (3260,
    -4825,
    -700), (320, 1052, -5761)), 1, 6, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0393 : BasePool := (.leaf ⟨((-985, -5780, 140), (-2452,
    289,
    -5320), (5236, -952, -2465)), 3, 1, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0394 : BasePool := (.node gPool2p36_pool36Part0392
    gPool2p36_pool36Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0395 : BasePool := (.node gPool2p36_pool36Part0391
    gPool2p36_pool36Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0396 : BasePool := (.node gPool2p36_pool36Part0388
    gPool2p36_pool36Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0397 : BasePool := (.leaf ⟨((3295, 4760, 940), (-2632,
    799,
    5180), (4076, -3332, 2585)), 3, 1, 3,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0398 : BasePool := (.leaf ⟨((2303, 3004, -4480), (604,
    4697,
    3460), (5360, -1820, 1535)), 3, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0399 : BasePool := (.node gPool2p36_pool36Part0397
    gPool2p36_pool36Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0400 : BasePool := (.leaf ⟨((2023, 4964, 2380), (964,
    2177,
    -5360), (-5420, 2240, -65)), 3, 1, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0401 : BasePool := (.leaf ⟨((-1535, 1820, -5360), (-3332,
    4199, 2380), (4576, 3668, -65)), 3, 1, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0402 : BasePool := (.node gPool2p36_pool36Part0400
    gPool2p36_pool36Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0403 : BasePool := (.node gPool2p36_pool36Part0399
    gPool2p36_pool36Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0404 : BasePool := (.leaf ⟨((-5473, -1064, 1820), (1064,
    2977, 4940), (-1820, 4940, -2585)), 3, 1, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0405 : BasePool := (.leaf ⟨((-193, 4960, -3124), (-4720,
    -1985, -2860), (-3476, 2420, 4057)), 3, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0406 : BasePool := (.node gPool2p36_pool36Part0404
    gPool2p36_pool36Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0407 : BasePool := (.leaf ⟨((-1825, -5240, -1900), (5176,
    -2335, 1468), (-2068, -1220, 5351)), 3, 2, 6,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0408 : BasePool := (.leaf ⟨((4223, 220, 4064), (-3580,
    -2585, 3860), (1936, -5260, -1727)), 3, 2, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0409 : BasePool := (.node gPool2p36_pool36Part0407
    gPool2p36_pool36Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0410 : BasePool := (.node gPool2p36_pool36Part0406
    gPool2p36_pool36Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0411 : BasePool := (.node gPool2p36_pool36Part0403
    gPool2p36_pool36Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0412 : BasePool := (.node gPool2p36_pool36Part0396
    gPool2p36_pool36Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0413 : BasePool := (.leaf ⟨((-1255, -4340, 3740), (-2156,
    3905, 3808), (-5308, -560,
    -2431)), 3, 3, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0414 : BasePool := (.leaf ⟨((-457, -1760, 5576), (-2720,
    5015, 1360), (-5176, -2480,
    -1207)), 3, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0415 : BasePool := (.node gPool2p36_pool36Part0413
    gPool2p36_pool36Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0416 : BasePool := (.leaf ⟨((4951, -1720, 2632), (-632,
    4265, 3976), (-3080,
    -3640, 3415)), 3, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0417 : BasePool := (.leaf ⟨((-4895, -1540, -2840),
    (-1276,
    -3815, 4268), (-2968,
    4180, 2849)), 3, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0418 : BasePool := (.node gPool2p36_pool36Part0416
    gPool2p36_pool36Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0419 : BasePool := (.node gPool2p36_pool36Part0415
    gPool2p36_pool36Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0420 : BasePool := (.leaf ⟨((2497, -5260, 704), (340,
    935,
    5780),
    (-5296, -2420, 703)), 4, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0421 : BasePool := (.leaf ⟨((-935, 1220, 5660), (4420,
    -3553, 1496), (3740,
    4504, -353)), 4, 5, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0422 : BasePool := (.node gPool2p36_pool36Part0420
    gPool2p36_pool36Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0423 : BasePool := (.leaf ⟨((2585, 5236, -548), (4340,
    -2465, -3080), (-2980,
    952, -4961)), 4, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0424 : BasePool := (.leaf ⟨((-3815, -4444, 308), (-3740,
    2975, -3400), (2420, -2408,
    -4769)), 4, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0425 : BasePool := (.node gPool2p36_pool36Part0423
    gPool2p36_pool36Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0426 : BasePool := (.node gPool2p36_pool36Part0422
    gPool2p36_pool36Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0427 : BasePool := (.node gPool2p36_pool36Part0419
    gPool2p36_pool36Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0428 : BasePool := (.leaf ⟨((1055, -1540, -5560), (3140,
    4895,
    -760), (4840, -2840, 1705)), 1, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0429 : BasePool := (.leaf ⟨((-985, -4340, -3820), (-3580,
    -2585,
    3860), (-4540, 2980, -2215)), 3, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0430 : BasePool := (.node gPool2p36_pool36Part0428
    gPool2p36_pool36Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0431 : BasePool := (.leaf ⟨((3213, 4650, -1566), (-1734,
    -675, -5562), (-4590, 3510, 1005)), 0, 2, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0432 : BasePool := (.leaf ⟨((2791, -4900, -1612), (2788,
    2975,
    -4216), (4340, 1240, 3745)), 4, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0433 : BasePool := (.node gPool2p36_pool36Part0431
    gPool2p36_pool36Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0434 : BasePool := (.node gPool2p36_pool36Part0430
    gPool2p36_pool36Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0435 : BasePool := (.leaf ⟨((-115, 3910, -4370),
    (-1150, -4301, -3818), (-5750, 782, 851)), 4, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0436 : BasePool := (.leaf ⟨((-3145, -1768, -4624), (4760,
    425, -3400), (1360, -5576, 1207)), 1, 5, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0437 : BasePool := (.node gPool2p36_pool36Part0435
    gPool2p36_pool36Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0438 : BasePool := (.leaf ⟨((5695, -1360, 340), (-1088,
    -5185, -2516), (884, 2380, -5287)), 3, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0439 : BasePool := (.leaf ⟨((3213, 3570, -3366), (3234,
    1485,
    4662), (3690, -4410, -1155)), 0, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0440 : BasePool := (.node gPool2p36_pool36Part0438
    gPool2p36_pool36Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0441 : BasePool := (.node gPool2p36_pool36Part0437
    gPool2p36_pool36Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0442 : BasePool := (.node gPool2p36_pool36Part0434
    gPool2p36_pool36Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0443 : BasePool := (.node gPool2p36_pool36Part0427
    gPool2p36_pool36Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0444 : BasePool := (.node gPool2p36_pool36Part0412
    gPool2p36_pool36Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0445 : BasePool := (.leaf ⟨((-2925, -3990, -3150),
    (-5082,
    2205, 1926), (-126, 3690, -4557)), 0, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0446 : BasePool := (.leaf ⟨((2329, 5372, 340), (3140,
    -1055,
    -4840), (-4372, 2104, -3295)), 3, 1, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0447 : BasePool := (.node gPool2p36_pool36Part0445
    gPool2p36_pool36Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0448 : BasePool := (.leaf ⟨((3145, 2072, 4496), (4760,
    -2729, -2072), (1360, 4760, -3145)), 4, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0449 : BasePool := (.leaf ⟨((-425, -2872, 5096), (3400,
    -4279, -2128), (4760, 2800, 1975)), 4, 6, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0450 : BasePool := (.node gPool2p36_pool36Part0448
    gPool2p36_pool36Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0451 : BasePool := (.node gPool2p36_pool36Part0447
    gPool2p36_pool36Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0452 : BasePool := (.leaf ⟨((3565, 4646, -322), (4370,
    -3197, 2254), (1610, -1610, -5405)), 4, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0453 : BasePool := (.leaf ⟨((-3785, -1760, 4120), (-4480,
    1535, -3460), (-40, -5380, -2335)), 1, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0454 : BasePool := (.node gPool2p36_pool36Part0452
    gPool2p36_pool36Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0455 : BasePool := (.leaf ⟨((4135, -3020, 2860), (3740,
    935,
    -4420), (1820, 4940, 2585)), 1, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0456 : BasePool := (.leaf ⟨((-3651, -18, -4590), (4482,
    1251, -3570), (990, -5730, -765)), 0, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0457 : BasePool := (.node gPool2p36_pool36Part0455
    gPool2p36_pool36Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0458 : BasePool := (.node gPool2p36_pool36Part0454
    gPool2p36_pool36Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0459 : BasePool := (.node gPool2p36_pool36Part0451
    gPool2p36_pool36Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0460 : BasePool := (.leaf ⟨((-1053, 3246, 4770), (-5070,
    -2835, 810), (2754, -3978, 3315)), 0, 1,
    13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0461 : BasePool := (.leaf ⟨((765, -3990, 4230), (-102,
    -4275, -4014), (5814, 450, -627)), 0, 3, 17,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0462 : BasePool := (.node gPool2p36_pool36Part0460
    gPool2p36_pool36Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0463 : BasePool := (.leaf ⟨((2465, -4340, 3080), (-2380,
    -3935, -3640), (4760, 280, -3415)), 3, 0,
    17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0464 : BasePool := (.leaf ⟨((-4419, 2370, -3042), (3570,
    765, -4590), (-1458, -5310, -2019)), 0, 2, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0465 : BasePool := (.node gPool2p36_pool36Part0463
    gPool2p36_pool36Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0466 : BasePool := (.node gPool2p36_pool36Part0462
    gPool2p36_pool36Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0467 : BasePool := (.leaf ⟨((2397, -5346, 270), (-4590,
    -2205, -2910), (2754, 978, -5085)),
    0, 4, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0468 : BasePool := (.leaf ⟨((1395, -3894, 4158), (5610,
    1683, -306), (-990, 4050, 4125)), 0, 5,
    13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0469 : BasePool := (.node gPool2p36_pool36Part0467
    gPool2p36_pool36Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0470 : BasePool := (.leaf ⟨((-1965, -4014, 3798), (3330,
    -4077, -2586), (4410, 1290, 3645)), 0,
    5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0471 : BasePool := (.leaf ⟨((-45, -5178, 2754), (5610,
    765,
    1530), (-1710, 2646, 4947)), 0, 6, 4,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0472 : BasePool := (.node gPool2p36_pool36Part0470
    gPool2p36_pool36Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0473 : BasePool := (.node gPool2p36_pool36Part0469
    gPool2p36_pool36Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0474 : BasePool := (.node gPool2p36_pool36Part0466
    gPool2p36_pool36Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0475 : BasePool := (.node gPool2p36_pool36Part0459
    gPool2p36_pool36Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0476 : BasePool := (.leaf ⟨((4151, 3200, -2632), (2368,
    1225, 5224), (3400,
    -4760, -425)), 1, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0477 : BasePool := (.leaf ⟨((-2431, -4720, 2492), (-3808,
    -385, -4444), (3740,
    -3460, -2905)), 1, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0478 : BasePool := (.node gPool2p36_pool36Part0476
    gPool2p36_pool36Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0479 : BasePool := (.leaf ⟨((-2401, 1820, -5032), (4132,
    4135, -476),
    (3400, -3740, -2975)), 1, 3, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0480 : BasePool := (.leaf ⟨((2623, -320, 5236), (2800,
    -4865, -1700), (4436,
    3260, -2023)), 1, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0481 : BasePool := (.node gPool2p36_pool36Part0479
    gPool2p36_pool36Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0482 : BasePool := (.node gPool2p36_pool36Part0478
    gPool2p36_pool36Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0483 : BasePool := (.leaf ⟨((2023, -1700, 5236), (3260,
    4865, 320),
    (-4436, 2800, 2623)), 1, 3, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0484 : BasePool := (.leaf ⟨((-3545, -3932, 2524), (-3140,
    4351, 2368),
    (-3460, 80, -4735)), 1, 5, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0485 : BasePool := (.node gPool2p36_pool36Part0483
    gPool2p36_pool36Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0486 : BasePool := (.leaf ⟨((2839, 4352, -2720), (5120,
    -2615, 1160),
    (-352, -2936, -5065)), 3, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0487 : BasePool := (.leaf ⟨((-4415, 80, -3860), (3392,
    2881,
    -3820), (1844,
    -5108, -2215)), 3, 1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0488 : BasePool := (.node gPool2p36_pool36Part0486
    gPool2p36_pool36Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0489 : BasePool := (.node gPool2p36_pool36Part0485
    gPool2p36_pool36Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0490 : BasePool := (.node gPool2p36_pool36Part0482
    gPool2p36_pool36Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0491 : BasePool := (.leaf ⟨((1255, 3740, -4340), (3556,
    2975, 3592), (4492, -3400, -1631)), 3, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0492 : BasePool := (.leaf ⟨((5081, 2380, -1708), (-1708,
    5185,
    2144), (2380, -1360, 5185)), 3, 3, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0493 : BasePool := (.node gPool2p36_pool36Part0491
    gPool2p36_pool36Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0494 : BasePool := (.leaf ⟨((-3937, -2216, -3740), (3784,
    737,
    -4420), (2140, -5380, 935)), 4, 1, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0495 : BasePool := (.leaf ⟨((-2471, 980, 5228), (1972,
    -5185, 1904),
    (4940, 2560, 1855)), 4, 3, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0496 : BasePool := (.node gPool2p36_pool36Part0494
    gPool2p36_pool36Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0497 : BasePool := (.node gPool2p36_pool36Part0493
    gPool2p36_pool36Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0498 : BasePool := (.leaf ⟨((-2465, -3304, 4172), (4760,
    -3425, 100), (2380, 3428, 4121)), 4, 6, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0499 : BasePool := (.leaf ⟨((2975, 2788, 4216), (1700,
    -5159,
    2212), (4760, 100, -3425)), 4, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0500 : BasePool := (.node gPool2p36_pool36Part0498
    gPool2p36_pool36Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0501 : BasePool := (.leaf ⟨((-3175, -3260, 3700), (-2740,
    4825, 1900), (-4100, -700, -4135)), 4, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0502 : BasePool := (.leaf ⟨((-5715, 1314, -102), (270,
    723,
    -5814), (-1290, -5670, -765)), 0, 6, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0503 : BasePool := (.node gPool2p36_pool36Part0501
    gPool2p36_pool36Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0504 : BasePool := (.node gPool2p36_pool36Part0500
    gPool2p36_pool36Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0505 : BasePool := (.node gPool2p36_pool36Part0497
    gPool2p36_pool36Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0506 : BasePool := (.node gPool2p36_pool36Part0490
    gPool2p36_pool36Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0507 : BasePool := (.node gPool2p36_pool36Part0475
    gPool2p36_pool36Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0508 : BasePool := (.node gPool2p36_pool36Part0444
    gPool2p36_pool36Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0509 : BasePool := (.node gPool2p36_pool36Part0381
    gPool2p36_pool36Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p36_pool36Part0510 : BasePool := (.node gPool2p36_pool36Part0254
    gPool2p36_pool36Part0509)

/-- Generated certificate root. -/
noncomputable def pool36 : BasePool := gPool2p36_pool36Part0510

theorem pool36_ok : poolValid 17 23 dirs17 dirs23 pool36 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
