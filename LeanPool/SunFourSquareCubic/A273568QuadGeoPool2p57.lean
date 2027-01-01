/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p57 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool57` for the quad geo pool2p57 case. -/
noncomputable abbrev gPool2p57_pool57Part0000 : BasePool := (.leaf ⟨((-4001, 268, 4280), (3700,
    3175, 3260), (-2168, 4924, -2335)), 2, 4, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0001 : BasePool := (.leaf ⟨((4415, -3820, -560), (-2252,
    -3239,
    4340), (-3136, -3052, -3905)), 2, 4, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0002 : BasePool := (.node gPool2p57_pool57Part0000
    gPool2p57_pool57Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0003 : BasePool := (.leaf ⟨((95, -5644, -1592), (4940,
    935,
    -3020), (3160, -1292, 4769)), 2, 5, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0004 : BasePool := (.leaf ⟨((5705, 1064, -848), (40,
    -3785,
    -4480),
    (-1360, 4352, -3689)), 2, 5, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0005 : BasePool := (.node gPool2p57_pool57Part0003
    gPool2p57_pool57Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0006 : BasePool := (.node gPool2p57_pool57Part0002
    gPool2p57_pool57Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0007 : BasePool := (.leaf ⟨((-4415, -2720, -2740), (80,
    4097, -4196), (3860, -3196, -3047)), 2, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0008 : BasePool := (.leaf ⟨((1025, -1760, -5500), (5456,
    -1535, 1508), (-1892, -5380, 1369)), 3, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0009 : BasePool := (.node gPool2p57_pool57Part0007
    gPool2p57_pool57Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0010 : BasePool := (.leaf ⟨((-961, 3700, 4448), (4652,
    3175, -1636), (-3440, 3260, -3455)), 3, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0011 : BasePool := (.leaf ⟨((4769, -2420, 2408), (-308,
    3815,
    4444), (-3400, -3740, 2975)), 3, 3, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0012 : BasePool := (.node gPool2p57_pool57Part0010
    gPool2p57_pool57Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0013 : BasePool := (.node gPool2p57_pool57Part0009
    gPool2p57_pool57Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0014 : BasePool := (.node gPool2p57_pool57Part0006
    gPool2p57_pool57Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0015 : BasePool := (.leaf ⟨((-1313, 5240,
    2284), (-40, 2335, -5380), (-5716, -1220, -487)), 3, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0016 : BasePool := (.leaf ⟨((5225, -1760, 2000),
    (2656, 3785, -3608), (-208, 4120, 4169)), 3, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0017 : BasePool := (.node gPool2p57_pool57Part0015
    gPool2p57_pool57Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0018 : BasePool := (.leaf ⟨((-2335, 5380, -40),
    (-5372, -2329, 340), (296, 172, 5855)), 3, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0019 : BasePool := (.leaf ⟨((4169, 208, -4120), (-2000,
    5225, -1760), (3608, 2656, 3785)), 3, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0020 : BasePool := (.node gPool2p57_pool57Part0018
    gPool2p57_pool57Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0021 : BasePool := (.node gPool2p57_pool57Part0017
    gPool2p57_pool57Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0022 : BasePool := (.leaf ⟨((5815, 752, 136),
    (-80, -439, 5848), (760, -5800, -425)), 3, 5, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0023 : BasePool := (.leaf ⟨((-4385, -1900, 3400), (340,
    -5287, -2516), (3880, -1684, 4063)), 3, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0024 : BasePool := (.node gPool2p57_pool57Part0022
    gPool2p57_pool57Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0025 : BasePool := (.leaf ⟨((-2335, -296, 5372), (-40,
    -5855, -340), (5380, -172, 2329)), 3, 5, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0026 : BasePool := (.leaf ⟨((-4385, 2600, -2900), (-520,
    3937,
    4316), (3860, 3484, -2713)), 3, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0027 : BasePool := (.node gPool2p57_pool57Part0025
    gPool2p57_pool57Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0028 : BasePool := (.node gPool2p57_pool57Part0024
    gPool2p57_pool57Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0029 : BasePool := (.node gPool2p57_pool57Part0021
    gPool2p57_pool57Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0030 : BasePool := (.node gPool2p57_pool57Part0014
    gPool2p57_pool57Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0031 : BasePool := (.leaf ⟨((2615,
    -5000, -1600), (1160, -1193, 5624), (-5120, -2824, 457)), 3, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0032 : BasePool := (.leaf ⟨((-5855, 236,
    -248), (-340, -4505, 3740), (-40, 3748, 4511)), 3, 6, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0033 : BasePool := (.node gPool2p57_pool57Part0031
    gPool2p57_pool57Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0034 : BasePool := (.leaf ⟨((2623, -5236,
    320), (-4436, -2023, 3260), (-2800, -1700, -4865)), 4, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0035 : BasePool := (.leaf ⟨((-665, 5780, 740),
    (3052, -289, 5000), (4964, 952, -2975)), 4, 1, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0036 : BasePool := (.node gPool2p57_pool57Part0034
    gPool2p57_pool57Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0037 : BasePool := (.node gPool2p57_pool57Part0033
    gPool2p57_pool57Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0038 : BasePool := (.leaf ⟨((-3679, 4120,
    1972), (4328, 2335, 3196), (1460, 3460, -4505)), 4, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0039 : BasePool := (.leaf ⟨((-2665, -2240, 4720),
    (3904, -4375, 128), (3472, 3200, 3479)), 4, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0040 : BasePool := (.node gPool2p57_pool57Part0038
    gPool2p57_pool57Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0041 : BasePool := (.leaf ⟨((4895, -2840, 1540),
    (2056, 4895, 2492), (-2492, -1540, 5081)), 4, 3, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0042 : BasePool := (.leaf ⟨((-2615, 5240, 320), (-136,
    -425, 5848), (5248, 2600, 311)), 4, 3, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0043 : BasePool := (.node gPool2p57_pool57Part0041
    gPool2p57_pool57Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0044 : BasePool := (.node gPool2p57_pool57Part0040
    gPool2p57_pool57Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0045 : BasePool := (.node gPool2p57_pool57Part0037
    gPool2p57_pool57Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0046 : BasePool := (.leaf ⟨((2023, -3820,
    -3964), (2380, 4415, -3040), (4964, -560, 3073)), 4, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0047 : BasePool := (.leaf ⟨((1921, -4828, 2720),
    (-5380, -935, 2140), (-1328, -3196, -4735)), 4, 4, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0048 : BasePool := (.node gPool2p57_pool57Part0046
    gPool2p57_pool57Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0049 : BasePool := (.leaf ⟨((-4735, -2720,
    2140), (-3440, 4097, -2404), (-380, -3196, -4903)), 4, 5, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0050 : BasePool := (.leaf ⟨((-2335, 4120,
    3460), (4280, -863, 3916), (3260, 4084, -2663)), 4, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0051 : BasePool := (.node gPool2p57_pool57Part0049
    gPool2p57_pool57Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0052 : BasePool := (.node gPool2p57_pool57Part0048
    gPool2p57_pool57Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0053 : BasePool := (.leaf ⟨((5043,
    -2826, -990), (-1530, -765, -5610), (2574, 5082, -1395)), 0, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0054 : BasePool := (.leaf ⟨((311, 5848,
    320), (-2600, 425, -5240), (-5248, 136, 2615)), 3, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0055 : BasePool := (.node gPool2p57_pool57Part0053
    gPool2p57_pool57Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0056 : BasePool := (.leaf ⟨((-5185, -1088,
    2516), (2320, -4609, 2788), (1460, 3460, 4505)), 3, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0057 : BasePool := (.leaf ⟨((-1535, 80, -5660),
    (-1760, 5567, 556), (5380, 1844, -1433)), 3, 5, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0058 : BasePool := (.node gPool2p57_pool57Part0056
    gPool2p57_pool57Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0059 : BasePool := (.node gPool2p57_pool57Part0055
    gPool2p57_pool57Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0060 : BasePool := (.node gPool2p57_pool57Part0052
    gPool2p57_pool57Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0061 : BasePool := (.node gPool2p57_pool57Part0045
    gPool2p57_pool57Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0062 : BasePool := (.node gPool2p57_pool57Part0030
    gPool2p57_pool57Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0063 : BasePool := (.leaf ⟨((799, 3332, 4760), (-700,
    4825,
    -3260), (-5768, -124, 1055)), 4, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0064 : BasePool := (.leaf ⟨((-385, -380, -5840), (1700,
    5593, -476), (5600, -1724, -257)), 4, 5, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0065 : BasePool := (.node gPool2p57_pool57Part0063
    gPool2p57_pool57Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0066 : BasePool := (.leaf ⟨((3059, -2438, 4370), (-4738,
    -3059, 1610), (1610, -4370, -3565)), 3, 1, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0067 : BasePool := (.leaf ⟨((4735, 80, -3460), (-2368,
    4351,
    -3140), (2524, 3932, 3545)), 4, 1, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0068 : BasePool := (.node gPool2p57_pool57Part0066
    gPool2p57_pool57Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0069 : BasePool := (.node gPool2p57_pool57Part0065
    gPool2p57_pool57Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0070 : BasePool := (.leaf ⟨((985, -3820, 4340), (-140,
    -4417, -3856), (5780, 544, -833)), 4, 5, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0071 : BasePool := (.leaf ⟨((-1955, 5198, 1886), (-3910,
    115, -4370), (-3910, -2714, 3427)), 4, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0072 : BasePool := (.node gPool2p57_pool57Part0070
    gPool2p57_pool57Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0073 : BasePool := (.leaf ⟨((-4419, -2370, -3042),
    (-3570,
    765, 4590), (-1458, 5310, -2019)), 0, 2, 9,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0074 : BasePool := (.leaf ⟨((2925, -126, 5082), (-3150,
    4557, 1926), (-3990, -3690, 2205)), 0, 5, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0075 : BasePool := (.node gPool2p57_pool57Part0073
    gPool2p57_pool57Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0076 : BasePool := (.node gPool2p57_pool57Part0072
    gPool2p57_pool57Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0077 : BasePool := (.node gPool2p57_pool57Part0069
    gPool2p57_pool57Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0078 : BasePool := (.leaf ⟨((2925, 126, -5082), (3150,
    4557,
    1926), (3990, -3690,
    2205)), 0, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0079 : BasePool := (.leaf ⟨((3743, -2140, 3976), (4060,
    -665, -4180), (1976, 5420, 1057)),
    2, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0080 : BasePool := (.node gPool2p57_pool57Part0078
    gPool2p57_pool57Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0081 : BasePool := (.leaf ⟨((-4417, 2480, 2956), (-3200,
    -4865, -700), (2156, -2140,
    5017)), 2, 3, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0082 : BasePool := (.leaf ⟨((-3913, -1720, -4016), (3640,
    -4265, -1720), (-2416, -3640,
    3913)), 2, 3, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0083 : BasePool := (.node gPool2p57_pool57Part0081
    gPool2p57_pool57Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0084 : BasePool := (.node gPool2p57_pool57Part0080
    gPool2p57_pool57Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0085 : BasePool := (.leaf ⟨((-4697, -1820, -3004), (3460,
    -1535, -4480),
    (604, -5360, 2303)), 2, 3, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0086 : BasePool := (.leaf ⟨((-4063, 3560, 2284), (3400,
    865,
    4700), (2516,
    4580, -2663)), 2, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0087 : BasePool := (.node gPool2p57_pool57Part0085
    gPool2p57_pool57Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0088 : BasePool := (.leaf ⟨((3839, 548, -4400), (4420,
    -935,
    3740), (-352,
    -5764, -1025)), 2, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0089 : BasePool := (.leaf ⟨((-5185, 224, -2732), (1360,
    -4865, -2980), (-2380,
    -3268, 4249)), 2, 6, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0090 : BasePool := (.node gPool2p57_pool57Part0088
    gPool2p57_pool57Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0091 : BasePool := (.node gPool2p57_pool57Part0087
    gPool2p57_pool57Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0092 : BasePool := (.node gPool2p57_pool57Part0084
    gPool2p57_pool57Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0093 : BasePool := (.node gPool2p57_pool57Part0077
    gPool2p57_pool57Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0094 : BasePool := (.leaf ⟨((5287, 2516, 340),
    (-1684, 4063, -3880), (-1900, 3400, 4385)), 3, 1, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0095 : BasePool := (.leaf ⟨((4199, 2380, 3332), (-3668,
    65, 4576), (1820, -5360, 1535)), 3, 2, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0096 : BasePool := (.node gPool2p57_pool57Part0094
    gPool2p57_pool57Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0097 : BasePool := (.leaf ⟨((-4135, -3020, -2860),
    (-3700,
    4513, 584), (1900, 2216, -5087)), 3, 5, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0098 : BasePool := (.leaf ⟨((3743, 2140, 3976), (-4060,
    -665,
    4180), (1976, -5420, 1057)), 4, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0099 : BasePool := (.node gPool2p57_pool57Part0097
    gPool2p57_pool57Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0100 : BasePool := (.node gPool2p57_pool57Part0096
    gPool2p57_pool57Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0101 : BasePool := (.leaf ⟨((-4417, -140, 3856),
    (-3820, 985, -4340), (-544, -5780, -833)), 4, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0102 : BasePool := (.leaf ⟨((-2975, -952, 4964), (5000,
    289, 3052), (-740, 5780, 665)), 4, 5, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0103 : BasePool := (.node gPool2p57_pool57Part0101
    gPool2p57_pool57Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0104 : BasePool := (.leaf ⟨((-2585, 3332, 4076), (5180,
    799, 2632), (940, 4760, -3295)), 4, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0105 : BasePool := (.leaf ⟨((1535, 5380, -1760), (-5660,
    1433,
    -556), (-80, 1844, 5567)), 4, 5, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0106 : BasePool := (.node gPool2p57_pool57Part0104
    gPool2p57_pool57Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0107 : BasePool := (.node gPool2p57_pool57Part0103
    gPool2p57_pool57Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0108 : BasePool := (.node gPool2p57_pool57Part0100
    gPool2p57_pool57Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0109 : BasePool := (.leaf ⟨((5375, 2212, 784),
    (-700, -359, 5812), (2240, -5420, -65)), 4, 6, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0110 : BasePool := (.leaf ⟨((-3545, -2524, 3932), (3460,
    -4735, 80), (3140, 2368, 4351)), 4, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0111 : BasePool := (.node gPool2p57_pool57Part0109
    gPool2p57_pool57Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0112 : BasePool := (.leaf ⟨((-2431, 3740, 3808), (-5308,
    -1255, -2156), (-560, -4340, 3905)), 2, 3, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0113 : BasePool := (.leaf ⟨((-5351, 1220, 2068), (-1468,
    2335,
    -5176), (-1900, -5240, -1825)), 3, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0114 : BasePool := (.node gPool2p57_pool57Part0112
    gPool2p57_pool57Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0115 : BasePool := (.node gPool2p57_pool57Part0111
    gPool2p57_pool57Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0116 : BasePool := (.leaf ⟨((3295, -4372, 2104),
    (340, -2329, -5372), (4840, 3140, -1055)), 3, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0117 : BasePool := (.leaf ⟨((-5815, 760, -80), (136,
    425, -5848), (-752, -5800, -439)), 4, 3, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0118 : BasePool := (.node gPool2p57_pool57Part0116
    gPool2p57_pool57Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0119 : BasePool := (.leaf ⟨((-5405, 2254, -322), (1610,
    3197, -4646), (-1610, -4370, -3565)), 2, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0120 : BasePool := (.leaf ⟨((-5085, -1710, 2370), (270,
    4461,
    3798), (-2910, 3402, -3789)), 0, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0121 : BasePool := (.node gPool2p57_pool57Part0119
    gPool2p57_pool57Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0122 : BasePool := (.node gPool2p57_pool57Part0118
    gPool2p57_pool57Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0123 : BasePool := (.node gPool2p57_pool57Part0115
    gPool2p57_pool57Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0124 : BasePool := (.node gPool2p57_pool57Part0108
    gPool2p57_pool57Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0125 : BasePool := (.node gPool2p57_pool57Part0093
    gPool2p57_pool57Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0126 : BasePool := (.node gPool2p57_pool57Part0062
    gPool2p57_pool57Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0127 : BasePool := (.leaf ⟨((-4057, -3124, 2860), (3476,
    -193, 4720), (-2420, 4960, 1985)), 2, 4, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0128 : BasePool := (.leaf ⟨((-5705, 1328, -296), (-560,
    -1129, 5728), (1240, 5600, 1225)), 3, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0129 : BasePool := (.node gPool2p57_pool57Part0127
    gPool2p57_pool57Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0130 : BasePool := (.leaf ⟨((-5805, -810, 210), (774,
    -5757,
    -810), (318, -774, 5805)), 0, 4, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0131 : BasePool := (.leaf ⟨((-5785,
    620, -740), (940, 2593, -5176), (-220, -5224, -2657)), 2, 5, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0132 : BasePool := (.node gPool2p57_pool57Part0130
    gPool2p57_pool57Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0133 : BasePool := (.node gPool2p57_pool57Part0129
    gPool2p57_pool57Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0134 : BasePool := (.leaf ⟨((-1183, 5560, -1444), (3640,
    -415, -4580), (-4444, -1820, -3367)), 3, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0135 : BasePool := (.leaf ⟨((65, -5420, 2240), (-5812,
    -359,
    -700), (784, -2212, -5375)), 3, 4, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0136 : BasePool := (.node gPool2p57_pool57Part0134
    gPool2p57_pool57Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0137 : BasePool := (.leaf ⟨((2585, -5252, 364), (1820,
    511,
    -5552), (4940, 2560, 1855)), 4, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0138 : BasePool := (.leaf ⟨((-65,
    2992, -5044), (-5120, 2431, 1508), (2860, 4420, 2585)), 2, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0139 : BasePool := (.node gPool2p57_pool57Part0137
    gPool2p57_pool57Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0140 : BasePool := (.node gPool2p57_pool57Part0136
    gPool2p57_pool57Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0141 : BasePool := (.node gPool2p57_pool57Part0133
    gPool2p57_pool57Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0142 : BasePool := (.leaf ⟨((1367, 4456, 3560), (-3944,
    3383, -2720), (-4120, -1760, 3785)), 3, 1, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0143 : BasePool := (.leaf ⟨((3097, -3196, 3820), (4604,
    3553, -760), (-1900, 3400, 4385)), 3, 4, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0144 : BasePool := (.node gPool2p57_pool57Part0142
    gPool2p57_pool57Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0145 : BasePool := (.leaf ⟨((5757, 810, 774), (-774,
    5805,
    -318), (-810, 210, 5805)), 0, 3, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0146 : BasePool := (.leaf ⟨((-5715,
    990, 870), (990, 669, 5742), (870, 5742, -819)), 0, 5, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0147 : BasePool := (.node gPool2p57_pool57Part0145
    gPool2p57_pool57Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0148 : BasePool := (.node gPool2p57_pool57Part0144
    gPool2p57_pool57Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0149 : BasePool := (.leaf ⟨((-457, -1600, -5624), (-5120,
    -2615, 1160), (-2824, 5000, -1193)), 2, 3, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0150 : BasePool := (.leaf ⟨((-3145, -1768, 4624), (4840,
    -2249, 2432), (1040, 5120, 2665)), 2, 6, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0151 : BasePool := (.node gPool2p57_pool57Part0149
    gPool2p57_pool57Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0152 : BasePool := (.leaf ⟨((5065, -1480, -2560), (2872,
    3671, 3560), (704, -4328, 3895)), 4, 1, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0153 : BasePool := (.leaf ⟨((-4895, 2840, -1540), (2968,
    2849, -4180), (-1276, -4268, -3815)), 4, 1, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0154 : BasePool := (.node gPool2p57_pool57Part0152
    gPool2p57_pool57Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0155 : BasePool := (.node gPool2p57_pool57Part0151
    gPool2p57_pool57Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0156 : BasePool := (.node gPool2p57_pool57Part0148
    gPool2p57_pool57Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0157 : BasePool := (.node gPool2p57_pool57Part0141
    gPool2p57_pool57Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0158 : BasePool := (.leaf ⟨((-833, -544, 5780), (-3856,
    4417, -140), (-4340, -3820, -985)),
    4, 1, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0159 : BasePool := (.leaf ⟨((4735, -2524, -2368), (3460,
    3545, 3140), (80, -3932, 4351)), 4, 6,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0160 : BasePool := (.node gPool2p57_pool57Part0158
    gPool2p57_pool57Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0161 : BasePool := (.leaf ⟨((3007, -340, 5024), (-4940,
    935,
    3020), (-976, -5780, 193)), 4, 3, 3,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0162 : BasePool := (.leaf ⟨((3175, 2740, 4100), (-4916,
    1375, 2888), (388, -5000, 3041)), 2, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0163 : BasePool := (.node gPool2p57_pool57Part0161
    gPool2p57_pool57Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0164 : BasePool := (.node gPool2p57_pool57Part0160
    gPool2p57_pool57Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0165 : BasePool := (.leaf ⟨((2713, 2900, 4316), (-3860,
    4385, -520), (-3484, -2600, 3937)), 4, 3,
    11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0166 : BasePool := (.leaf ⟨((-2945, -3040, 4060), (-3824,
    4415, 532), (-3332, -2380, -4199)), 3, 3, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0167 : BasePool := (.node gPool2p57_pool57Part0165
    gPool2p57_pool57Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0168 : BasePool := (.leaf ⟨((-4947, 3150, -54), (2754,
    4275,
    -2922), (-1530, -2490, -5085)), 0, 3,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0169 : BasePool := (.leaf ⟨((-2249, 1768, -5120), (-4840,
    -3145, 1040), (-2432, 4624, 2665)), 1, 1, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0170 : BasePool := (.node gPool2p57_pool57Part0168
    gPool2p57_pool57Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0171 : BasePool := (.node gPool2p57_pool57Part0167
    gPool2p57_pool57Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0172 : BasePool := (.node gPool2p57_pool57Part0164
    gPool2p57_pool57Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0173 : BasePool := (.leaf ⟨((-4631, 2992, -2000), (-2480,
    -5015, -1760), (-2608,
    -544, 5225)), 1, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0174 : BasePool := (.leaf ⟨((5503, -896, -1820), (1904,
    4097, 3740), (700, -4100,
    4135)), 1, 1, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0175 : BasePool := (.node gPool2p57_pool57Part0173
    gPool2p57_pool57Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0176 : BasePool := (.leaf ⟨((-5287, 884, -2380), (884,
    -4513, -3640), (-2380,
    -3640, 3935)), 1, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0177 : BasePool := (.leaf ⟨((-5705, 1240, -560), (296,
    -1225, -5728), (-1328,
    -5600, 1129)), 1, 3, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0178 : BasePool := (.node gPool2p57_pool57Part0176
    gPool2p57_pool57Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0179 : BasePool := (.node gPool2p57_pool57Part0175
    gPool2p57_pool57Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0180 : BasePool := (.leaf ⟨((1537, 3580, 4384), (5660,
    -985,
    -1180),
    (16, 4540, -3713)), 1, 3, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0181 : BasePool := (.leaf ⟨((-3145, -1360, -4760), (3248,
    3689, -3200), (3736,
    -4352, -1225)), 2, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0182 : BasePool := (.node gPool2p57_pool57Part0180
    gPool2p57_pool57Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0183 : BasePool := (.leaf ⟨((4553, -2104, 3040), (2504,
    5303, -80), (-2720,
    1360, 5015)), 2, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0184 : BasePool := (.leaf ⟨((4951, -2632, 1720), (3080,
    3415, -3640), (632, 3976,
    4265)), 3, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0185 : BasePool := (.node gPool2p57_pool57Part0183
    gPool2p57_pool57Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0186 : BasePool := (.node gPool2p57_pool57Part0182
    gPool2p57_pool57Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0187 : BasePool := (.node gPool2p57_pool57Part0179
    gPool2p57_pool57Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0188 : BasePool := (.node gPool2p57_pool57Part0172
    gPool2p57_pool57Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0189 : BasePool := (.node gPool2p57_pool57Part0157
    gPool2p57_pool57Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0190 : BasePool := (.leaf ⟨((95, 3160, 4940),
    (-1592, 4769, -3020), (-5644, -1292, 935)), 3, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0191 : BasePool := (.leaf ⟨((3743, 2140, -3976), (-4060,
    -665, -4180), (-1976, 5420, 1057)), 3, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0192 : BasePool := (.node gPool2p57_pool57Part0190
    gPool2p57_pool57Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0193 : BasePool := (.leaf ⟨((2593, 620, 5224), (-940,
    5785, -220), (-5176, -740, 2657)), 3, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0194 : BasePool := (.leaf ⟨((5695, -940, -1040), (-884,
    -5785,
    388), (-1088, -220, -5759)), 3, 2, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0195 : BasePool := (.node gPool2p57_pool57Part0193
    gPool2p57_pool57Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0196 : BasePool := (.node gPool2p57_pool57Part0192
    gPool2p57_pool57Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0197 : BasePool := (.leaf ⟨((439, 80, 5848), (-752,
    -5815, 136), (5800, -760, -425)), 3, 3, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0198 : BasePool := (.leaf ⟨((-4225, -740, -4000), (-3524,
    -2215,
    4132), (-2032, 5380, 1151)), 3, 3, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0199 : BasePool := (.node gPool2p57_pool57Part0197
    gPool2p57_pool57Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0200 : BasePool := (.leaf ⟨((-5567, 1760, 556), (-80,
    1535,
    -5660), (-1844, -5380, -1433)), 3, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0201 : BasePool := (.leaf ⟨((4513, 2216, -3020), (584,
    -5087,
    -2860), (-3700, 1900, -4135)), 3, 4, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0202 : BasePool := (.node gPool2p57_pool57Part0200
    gPool2p57_pool57Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0203 : BasePool := (.node gPool2p57_pool57Part0199
    gPool2p57_pool57Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0204 : BasePool := (.node gPool2p57_pool57Part0196
    gPool2p57_pool57Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0205 : BasePool := (.leaf ⟨((-2329, -2228,
    -4900), (2380, -5215, 1240), (-4828, -1496, 2975)), 3, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0206 : BasePool := (.leaf ⟨((2335, 4328,
    3196), (4120, -3679, 1972), (3460, 1460, -4505)), 3, 6, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0207 : BasePool := (.node gPool2p57_pool57Part0205
    gPool2p57_pool57Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0208 : BasePool := (.leaf ⟨((5855, 340,
    40), (-172, 2329, 5380), (296, -5372, 2335)), 4, 1, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0209 : BasePool := (.leaf ⟨((-2431, -1508, -5120),
    (4420, 2585, -2860), (2992, -5044, 65)), 4, 1, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0210 : BasePool := (.node gPool2p57_pool57Part0208
    gPool2p57_pool57Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0211 : BasePool := (.node gPool2p57_pool57Part0207
    gPool2p57_pool57Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0212 : BasePool := (.leaf ⟨((-4711, -2900,
    1948), (-3052, 1825, -4664), (1700, -4760, -2975)), 4, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0213 : BasePool := (.leaf ⟨((-4135, -1820,
    -3740), (4132, -2401, -3400), (-476, -5032, 2975)), 4, 4, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0214 : BasePool := (.node gPool2p57_pool57Part0212
    gPool2p57_pool57Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0215 : BasePool := (.leaf ⟨((-4769,
    1292, -3160), (-3020, 935, 4940), (1592, 5644, -95)), 4, 4, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0216 : BasePool := (.leaf ⟨((-2657, -5224,
    -220), (5176, -2593, -940), (740, -620, 5785)), 4, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0217 : BasePool := (.node gPool2p57_pool57Part0215
    gPool2p57_pool57Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0218 : BasePool := (.node gPool2p57_pool57Part0214
    gPool2p57_pool57Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0219 : BasePool := (.node gPool2p57_pool57Part0211
    gPool2p57_pool57Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0220 : BasePool := (.node gPool2p57_pool57Part0204
    gPool2p57_pool57Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0221 : BasePool := (.leaf ⟨((1055, 5572, -1496), (3260,
    679,
    4828), (4760, -1700, -2975)), 4, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0222 : BasePool := (.leaf ⟨((2215, 5372, -796), (-2980,
    1921, 4672), (4540, -1360, 3455)), 4, 6, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0223 : BasePool := (.node gPool2p57_pool57Part0221
    gPool2p57_pool57Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0224 : BasePool := (.leaf ⟨((-5185, 2380, 1360), (980,
    4327,
    -3836), (-2560, -3164, -4223)), 4, 6, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0225 : BasePool := (.leaf ⟨((4825, -3260, 700), (-124,
    1055,
    5768), (-3332, -4760, 799)), 1, 2, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0226 : BasePool := (.node gPool2p57_pool57Part0224
    gPool2p57_pool57Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0227 : BasePool := (.node gPool2p57_pool57Part0223
    gPool2p57_pool57Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0228 : BasePool := (.leaf ⟨((4169, 3608, 2000), (-4120,
    3785, 1760), (-208, -2656, 5225)), 1, 4, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0229 : BasePool := (.leaf ⟨((2023, 3820, -3964), (-2380,
    4415, 3040), (4964, 560, 3073)), 2, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0230 : BasePool := (.node gPool2p57_pool57Part0228
    gPool2p57_pool57Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0231 : BasePool := (.leaf ⟨((991, -5588, -1480), (-5780,
    -935, -340), (88, 1516, -5665)), 2, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0232 : BasePool := (.leaf ⟨((1921,
    5540, -128), (5372, -1895, -1396), (-1360, 340, -5695)), 3, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0233 : BasePool := (.node gPool2p57_pool57Part0231
    gPool2p57_pool57Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0234 : BasePool := (.node gPool2p57_pool57Part0230
    gPool2p57_pool57Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0235 : BasePool := (.node gPool2p57_pool57Part0227
    gPool2p57_pool57Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0236 : BasePool := (.leaf ⟨((-2335, -4280, -3260), (2168,
    -4001, 3700), (-4924, 268, 3175)), 4, 1, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0237 : BasePool := (.leaf ⟨((-4505, -340, 3740), (236,
    -5855, -248), (3748, -40, 4511)), 4, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0238 : BasePool := (.node gPool2p57_pool57Part0236
    gPool2p57_pool57Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0239 : BasePool := (.leaf ⟨((-3713, -4540, -16), (-1180,
    985, -5660), (4384, -3580, -1537)), 4, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0240 : BasePool := (.leaf ⟨((-3967, -3644, 2320), (3356,
    -4583, -1460), (2720, 340, 5185)), 4, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0241 : BasePool := (.node gPool2p57_pool57Part0239
    gPool2p57_pool57Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0242 : BasePool := (.node gPool2p57_pool57Part0238
    gPool2p57_pool57Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0243 : BasePool := (.leaf ⟨((5695, 1360, 340), (1088,
    -5185,
    2516), (884, -2380, -5287)), 1, 3, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0244 : BasePool := (.leaf ⟨((935, -5780, -340), (4372,
    479,
    3880), (-3796, -872, 4385)), 3, 4, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0245 : BasePool := (.node gPool2p57_pool57Part0243
    gPool2p57_pool57Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0246 : BasePool := (.leaf ⟨((-5593, -476, -1700), (-1724,
    257, 5600), (-380, 5840, -385)), 4, 4, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0247 : BasePool := (.leaf ⟨((-4265, -1720, -3640),
    (-3560,
    -865, 4580), (-1880, 5540, -415)), 4, 0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0248 : BasePool := (.node gPool2p57_pool57Part0246
    gPool2p57_pool57Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0249 : BasePool := (.node gPool2p57_pool57Part0245
    gPool2p57_pool57Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0250 : BasePool := (.node gPool2p57_pool57Part0242
    gPool2p57_pool57Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0251 : BasePool := (.node gPool2p57_pool57Part0235
    gPool2p57_pool57Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0252 : BasePool := (.node gPool2p57_pool57Part0220
    gPool2p57_pool57Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0253 : BasePool := (.node gPool2p57_pool57Part0189
    gPool2p57_pool57Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0254 : BasePool := (.node gPool2p57_pool57Part0126
    gPool2p57_pool57Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0255 : BasePool := (.leaf ⟨((-5635, -1150, -1150), (230,
    -4669,
    3542), (-1610, 3358, 4531)), 1, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0256 : BasePool := (.leaf ⟨((3213, 4734, 1290), (4590,
    -2355, -2790),
    (-1734, 2538, -4995)), 0, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0257 : BasePool := (.node gPool2p57_pool57Part0255
    gPool2p57_pool57Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0258 : BasePool := (.leaf ⟨((2329, 4828, 2380), (4900,
    -2975, 1240),
    (2228, 1496, -5215)), 1, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0259 : BasePool := (.leaf ⟨((-1537, -16, -5660), (-4384,
    3713, 1180), (3580,
    4540, -985)), 2, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0260 : BasePool := (.node gPool2p57_pool57Part0258
    gPool2p57_pool57Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0261 : BasePool := (.node gPool2p57_pool57Part0257
    gPool2p57_pool57Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0262 : BasePool := (.leaf ⟨((-3647, -2420, -3904), (4180,
    -3815,
    -1540), (-1904, -3740, 4097)), 2, 3, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0263 : BasePool := (.leaf ⟨((5695, 940, 1040), (884,
    -5785,
    388),
    (1088, -220, -5759)), 2, 3, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0264 : BasePool := (.node gPool2p57_pool57Part0262
    gPool2p57_pool57Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0265 : BasePool := (.leaf ⟨((2903, 3304, -3880), (5096,
    -1847,
    2240), (40, -4480, -3785)), 3, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0266 : BasePool := (.leaf ⟨((191, -5012, 3040), (-2060,
    -2905, -4660),
    (5488, -916, -1855)), 4, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0267 : BasePool := (.node gPool2p57_pool57Part0265
    gPool2p57_pool57Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0268 : BasePool := (.node gPool2p57_pool57Part0264
    gPool2p57_pool57Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0269 : BasePool := (.node gPool2p57_pool57Part0261
    gPool2p57_pool57Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0270 : BasePool := (.leaf ⟨((-5695, -940, -1040),
    (-1292, 1831, 5420), (-544, 5492, -1985)), 2, 4, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0271 : BasePool := (.leaf ⟨((3895, 3040, 3160), (1312,
    -4841, 3040), (4184, -1312, -3895)), 1, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0272 : BasePool := (.node gPool2p57_pool57Part0270
    gPool2p57_pool57Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0273 : BasePool := (.leaf ⟨((3937, 4216, -1060),
    (4184, -4063, -620), (-1180, -340, -5735)), 2, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0274 : BasePool := (.leaf ⟨((4505, -3740, 340), (-1892,
    -2719, -4840), (3244, 3608, -3295)), 4, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0275 : BasePool := (.node gPool2p57_pool57Part0273
    gPool2p57_pool57Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0276 : BasePool := (.node gPool2p57_pool57Part0272
    gPool2p57_pool57Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0277 : BasePool := (.leaf ⟨((5863, -116, 100),
    (116, 863, -5800), (100, 5800, 865)), 1, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0278 : BasePool := (.leaf ⟨((-5215, -1240, -2380),
    (-1496,
    -2975, 4828), (-2228, 4900, 2329)), 1, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0279 : BasePool := (.node gPool2p57_pool57Part0277
    gPool2p57_pool57Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0280 : BasePool := (.leaf ⟨((1895, 4340, -3460), (3596,
    -3745, -2728), (-4228, -1240, -3871)), 1, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0281 : BasePool := (.leaf ⟨((311, -5848, 320), (2600,
    425,
    5240), (-5248, -136, 2615)), 1, 4, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0282 : BasePool := (.node gPool2p57_pool57Part0280
    gPool2p57_pool57Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0283 : BasePool := (.node gPool2p57_pool57Part0279
    gPool2p57_pool57Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0284 : BasePool := (.node gPool2p57_pool57Part0276
    gPool2p57_pool57Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0285 : BasePool := (.node gPool2p57_pool57Part0269
    gPool2p57_pool57Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0286 : BasePool := (.leaf ⟨((457, 2720,
    -5176), (-1760, 5015, 2480), (5576, 1360, 1207)), 4, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0287 : BasePool := (.leaf ⟨((-4505, 2060, 3140),
    (-2516, 1985, -4912), (-2788, -5120, -641)), 4, 3, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0288 : BasePool := (.node gPool2p57_pool57Part0286
    gPool2p57_pool57Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0289 : BasePool := (.leaf ⟨((4967, -2756,
    -1460), (-1244, 767, -5680), (2860, 5120, 65)), 4, 4, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0290 : BasePool := (.leaf ⟨((-1855, -5012, 2416),
    (4660, -2791, -2212), (3040, 1220, 4865)), 4, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0291 : BasePool := (.node gPool2p57_pool57Part0289
    gPool2p57_pool57Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0292 : BasePool := (.node gPool2p57_pool57Part0288
    gPool2p57_pool57Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0293 : BasePool := (.leaf ⟨((-3239,
    -2252, -4340), (-3820, 4415, 560), (3052, 3136, -3905)), 1, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0294 : BasePool := (.leaf ⟨((3743, -2140,
    -3976), (4060, -665, 4180), (-1976, -5420, 1057)), 1, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0295 : BasePool := (.node gPool2p57_pool57Part0293
    gPool2p57_pool57Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0296 : BasePool := (.leaf ⟨((-1705,
    2840, -4840), (-4904, 1705, 2728), (2728, 4840, 1879)), 1, 2, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0297 : BasePool := (.leaf ⟨((935, -340,
    5780), (1516, 5665, 88), (-5588, 1480, 991)), 1, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0298 : BasePool := (.node gPool2p57_pool57Part0296
    gPool2p57_pool57Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0299 : BasePool := (.node gPool2p57_pool57Part0295
    gPool2p57_pool57Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0300 : BasePool := (.node gPool2p57_pool57Part0292
    gPool2p57_pool57Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0301 : BasePool := (.leaf ⟨((-2527, 1160, -5164), (-2680,
    -5215, 140), (-4564, 2420, 2777)), 1, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0302 : BasePool := (.leaf ⟨((-5735, 1060, -620), (4,
    -2945,
    -5072), (-1228, -4960, 2879)), 1, 3, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0303 : BasePool := (.node gPool2p57_pool57Part0301
    gPool2p57_pool57Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0304 : BasePool := (.leaf ⟨((5375, -784, -2212), (2240,
    65,
    5420), (-700, -5812, 359)), 1, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0305 : BasePool := (.leaf ⟨((-4865,
    -2876, -1568), (2140, -665, -5420), (2480, -5068, 1601)), 1, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0306 : BasePool := (.node gPool2p57_pool57Part0304
    gPool2p57_pool57Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0307 : BasePool := (.node gPool2p57_pool57Part0303
    gPool2p57_pool57Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0308 : BasePool := (.leaf ⟨((-4135, 1820, -3740), (-4132,
    -2401, 3400), (-476, 5032, 2975)), 2, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0309 : BasePool := (.leaf ⟨((-3383, 4456, 1760), (-3944,
    -1367, -4120), (-2720, -3560, 3785)), 2, 1, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0310 : BasePool := (.node gPool2p57_pool57Part0308
    gPool2p57_pool57Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0311 : BasePool := (.leaf ⟨((5687, -760, 1216), (-760,
    -5815, -80), (1216, -80, -5737)), 2, 2, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0312 : BasePool := (.leaf ⟨((-4183, 3560, 2056), (-1880,
    -4265, 3560), (3656, 1880, 4183)), 2, 2, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0313 : BasePool := (.node gPool2p57_pool57Part0311
    gPool2p57_pool57Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0314 : BasePool := (.node gPool2p57_pool57Part0310
    gPool2p57_pool57Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0315 : BasePool := (.node gPool2p57_pool57Part0307
    gPool2p57_pool57Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0316 : BasePool := (.node gPool2p57_pool57Part0300
    gPool2p57_pool57Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0317 : BasePool := (.node gPool2p57_pool57Part0285
    gPool2p57_pool57Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0318 : BasePool := (.leaf ⟨((-1753, 5540, 796), (-100,
    -865,
    5800), (5596, 1720,
    353)), 2, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0319 : BasePool := (.leaf ⟨((-3545, 3460, 3140), (-2524,
    -4735, 2368), (3932, 80, 4351)),
    2, 2, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0320 : BasePool := (.node gPool2p57_pool57Part0318
    gPool2p57_pool57Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0321 : BasePool := (.leaf ⟨((2975, -4900, 1240), (-2788,
    -2791, -4340), (4216, 1612,
    -3745)), 2, 4, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0322 : BasePool := (.leaf ⟨((4895, -3196, 472), (3140,
    4505,
    -2060), (760, 1972, 5471)),
    2, 5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0323 : BasePool := (.node gPool2p57_pool57Part0321
    gPool2p57_pool57Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0324 : BasePool := (.node gPool2p57_pool57Part0320
    gPool2p57_pool57Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0325 : BasePool := (.leaf ⟨((2431, -2992, 4420), (-1600,
    4225, 3740), (-5092,
    -2756, 935)), 3, 1, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0326 : BasePool := (.leaf ⟨((4777, -3400, 136), (-1480,
    -1865, 5360), (-3064, -4400,
    -2377)), 3, 2, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0327 : BasePool := (.node gPool2p57_pool57Part0325
    gPool2p57_pool57Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0328 : BasePool := (.leaf ⟨((-73, -5840, 536), (-80,
    -535,
    -5840), (5864, -80,
    -73)), 3, 2, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0329 : BasePool := (.leaf ⟨((3425, -4760, -100), (3304,
    2465, -4172), (3428, 2380, 4121)),
    3, 3, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0330 : BasePool := (.node gPool2p57_pool57Part0328
    gPool2p57_pool57Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0331 : BasePool := (.node gPool2p57_pool57Part0327
    gPool2p57_pool57Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0332 : BasePool := (.node gPool2p57_pool57Part0324
    gPool2p57_pool57Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0333 : BasePool := (.leaf ⟨((-4777, -2936, 1720), (136,
    -3127, -4960),
    (3400, -4000, 2615)), 4, 1, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0334 : BasePool := (.leaf ⟨((-3145, 2992, -3944), (1040,
    -4169, -3992),
    (-4840, -2840, 1705)), 4, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0335 : BasePool := (.node gPool2p57_pool57Part0333
    gPool2p57_pool57Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0336 : BasePool := (.leaf ⟨((-1183, -5560, 1444), (-3640,
    -415,
    -4580), (4444, -1820, -3367)), 2, 3, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0337 : BasePool := (.leaf ⟨((4199, -2380, -3332), (3668,
    65,
    4576),
    (-1820, -5360, 1535)), 2, 3, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0338 : BasePool := (.node gPool2p57_pool57Part0336
    gPool2p57_pool57Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0339 : BasePool := (.node gPool2p57_pool57Part0335
    gPool2p57_pool57Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0340 : BasePool := (.leaf ⟨((3871, 3460, -2728), (4228,
    -1895, 3596), (1240, -4340, -3745)), 2, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0341 : BasePool := (.leaf ⟨((-4135, 3020, 2860), (3700,
    4513,
    584), (-1900, 2216, -5087)), 2, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0342 : BasePool := (.node gPool2p57_pool57Part0340
    gPool2p57_pool57Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0343 : BasePool := (.leaf ⟨((-4327, -980, 3836), (-2380,
    5185,
    -1360), (-3164, -2560, -4223)), 3, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0344 : BasePool := (.leaf ⟨((1943, -5024, -2320), (-1376,
    1943,
    -5360), (5360, 2320, -535)), 3, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0345 : BasePool := (.node gPool2p57_pool57Part0343
    gPool2p57_pool57Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0346 : BasePool := (.node gPool2p57_pool57Part0342
    gPool2p57_pool57Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0347 : BasePool := (.node gPool2p57_pool57Part0339
    gPool2p57_pool57Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0348 : BasePool := (.node gPool2p57_pool57Part0332
    gPool2p57_pool57Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0349 : BasePool := (.leaf ⟨((5863, 116,
    100), (-116, 863, 5800), (100, -5800, 865)), 3, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0350 : BasePool := (.leaf ⟨((-3647, 2420, -3904),
    (-4180, -3815, 1540), (-1904, 3740, 4097)), 4, 3, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0351 : BasePool := (.node gPool2p57_pool57Part0349
    gPool2p57_pool57Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0352 : BasePool := (.leaf ⟨((-1193, 1160,
    5624), (-5000, 2615, -1600), (-2824, -5120, 457)), 4, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0353 : BasePool := (.leaf ⟨((1559, 5488, -1360),
    (2800, -1975, -4760), (-4912, 616, -3145)), 3, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0354 : BasePool := (.node gPool2p57_pool57Part0352
    gPool2p57_pool57Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0355 : BasePool := (.node gPool2p57_pool57Part0351
    gPool2p57_pool57Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0356 : BasePool := (.leaf ⟨((-833, 3856,
    -4340), (-544, -4417, -3820), (-5780, -140, 985)), 1, 1, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0357 : BasePool := (.leaf ⟨((-2201, -4868,
    2420), (1060, -2945, -4960), (5332, -1424, 1985)), 2, 1, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0358 : BasePool := (.node gPool2p57_pool57Part0356
    gPool2p57_pool57Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0359 : BasePool := (.leaf ⟨((-415, 1820,
    5560), (-2212, -5209, 1540), (5416, -1988, 1055)), 2, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0360 : BasePool := (.leaf ⟨((-5593, 1724, -380),
    (-476, -257, 5840), (1700, 5600, 385)), 2, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0361 : BasePool := (.node gPool2p57_pool57Part0359
    gPool2p57_pool57Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0362 : BasePool := (.node gPool2p57_pool57Part0358
    gPool2p57_pool57Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0363 : BasePool := (.node gPool2p57_pool57Part0355
    gPool2p57_pool57Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0364 : BasePool := (.leaf ⟨((4135,
    -3020, 2860), (-788, 3391, 4720), (-4084, -3712, 1985)), 1, 1, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0365 : BasePool := (.leaf ⟨((-1057, -3976,
    4180), (-1976, -3743, -4060), (5420, -2140, -665)), 2, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0366 : BasePool := (.node gPool2p57_pool57Part0364
    gPool2p57_pool57Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0367 : BasePool := (.leaf ⟨((3007,
    -4940, -976), (340, -935, 5780), (-5024, -3020, -193)), 2, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0368 : BasePool := (.leaf ⟨((2431, -1600,
    5092), (-2992, 4225, 2756), (-4420, -3740, 935)), 3, 3, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0369 : BasePool := (.node gPool2p57_pool57Part0367
    gPool2p57_pool57Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0370 : BasePool := (.node gPool2p57_pool57Part0366
    gPool2p57_pool57Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0371 : BasePool := (.leaf ⟨((-2975, -3556, 3592), (-3740,
    -1255, -4340), (3400, -4492, -1631)), 3, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0372 : BasePool := (.leaf ⟨((5081, -2380, -1708), (1708,
    5185, -2144), (2380, 1360, 5185)), 1, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0373 : BasePool := (.node gPool2p57_pool57Part0371
    gPool2p57_pool57Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0374 : BasePool := (.leaf ⟨((1921, -5540, -128), (-5372,
    -1895, 1396), (-1360, -340, -5695)), 1, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0375 : BasePool := (.leaf ⟨((-4225, -4000, -740), (-3952,
    4289, -620), (964, 52, -5785)), 2, 1, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0376 : BasePool := (.node gPool2p57_pool57Part0374
    gPool2p57_pool57Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0377 : BasePool := (.node gPool2p57_pool57Part0373
    gPool2p57_pool57Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0378 : BasePool := (.node gPool2p57_pool57Part0370
    gPool2p57_pool57Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0379 : BasePool := (.node gPool2p57_pool57Part0363
    gPool2p57_pool57Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0380 : BasePool := (.node gPool2p57_pool57Part0348
    gPool2p57_pool57Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0381 : BasePool := (.node gPool2p57_pool57Part0317
    gPool2p57_pool57Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0382 : BasePool := (.leaf ⟨((3047, -2740, -4196), (-3860,
    -4415, 80), (-3196,
    2720, -4097)), 2, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0383 : BasePool := (.leaf ⟨((4169, -3608, 2000), (4120,
    3785, -1760), (-208, 2656,
    5225)), 3, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0384 : BasePool := (.node gPool2p57_pool57Part0382
    gPool2p57_pool57Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0385 : BasePool := (.leaf ⟨((2135, -4760, -2680), (-4184,
    425, -4088), (3512,
    3400, -3241)), 3, 3, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0386 : BasePool := (.leaf ⟨((1319, -3308, 4660), (1580,
    -4385, -3560), (5492, 2056,
    -95)), 4, 1, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0387 : BasePool := (.node gPool2p57_pool57Part0385
    gPool2p57_pool57Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0388 : BasePool := (.node gPool2p57_pool57Part0384
    gPool2p57_pool57Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0389 : BasePool := (.leaf ⟨((3481, 340, 4708), (-1292,
    5695,
    544), (-4540,
    -1360, 3455)), 1, 2, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0390 : BasePool := (.leaf ⟨((4223, -2560, 3164), (1360,
    5185, 2380), (-3836, -980,
    4327)), 1, 2, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0391 : BasePool := (.node gPool2p57_pool57Part0389
    gPool2p57_pool57Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0392 : BasePool := (.leaf ⟨((-3145, 3944, 2992), (4760,
    3383, 544), (-1360, 2720,
    -5015)), 2, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0393 : BasePool := (.leaf ⟨((2355, 4734, -2538), (4590,
    -3213, -1734), (-2790, -1290,
    -4995)), 0, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0394 : BasePool := (.node gPool2p57_pool57Part0392
    gPool2p57_pool57Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0395 : BasePool := (.node gPool2p57_pool57Part0391
    gPool2p57_pool57Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0396 : BasePool := (.node gPool2p57_pool57Part0388
    gPool2p57_pool57Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0397 : BasePool := (.leaf ⟨((-3145, -1360, 4760), (-4912,
    1559,
    -2800), (-616, -5488, -1975)), 1, 1, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0398 : BasePool := (.leaf ⟨((-3017, -4256, 2680), (544,
    -3383,
    -4760), (5000, -2200, 2135)), 1, 1, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0399 : BasePool := (.node gPool2p57_pool57Part0397
    gPool2p57_pool57Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0400 : BasePool := (.leaf ⟨((95, -4660, 3560), (436,
    -3545,
    -4652), (5848, 340, 289)), 1, 2, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0401 : BasePool := (.leaf ⟨((-961, -3700, 4448), (-4652,
    3175, 1636),
    (-3440, -3260, -3455)), 1, 3, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0402 : BasePool := (.node gPool2p57_pool57Part0400
    gPool2p57_pool57Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0403 : BasePool := (.node gPool2p57_pool57Part0399
    gPool2p57_pool57Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0404 : BasePool := (.leaf ⟨((5759, 1088, -220), (-1040,
    5695, 940), (388, -884, 5785)), 1, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0405 : BasePool := (.leaf ⟨((-3479, -128, 4720), (-3200,
    4375,
    -2240), (-3472, -3904, -2665)), 1, 4, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0406 : BasePool := (.node gPool2p57_pool57Part0404
    gPool2p57_pool57Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0407 : BasePool := (.leaf ⟨((-2335, -4120, -3460),
    (-4280,
    -863, 3916), (-3260, 4084, -2663)), 1, 5, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0408 : BasePool := (.leaf ⟨((2585, 5252, -364), (-1820,
    511,
    -5552), (-4940, 2560, 1855)), 1, 5, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0409 : BasePool := (.node gPool2p57_pool57Part0407
    gPool2p57_pool57Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0410 : BasePool := (.node gPool2p57_pool57Part0406
    gPool2p57_pool57Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0411 : BasePool := (.node gPool2p57_pool57Part0403
    gPool2p57_pool57Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0412 : BasePool := (.node gPool2p57_pool57Part0396
    gPool2p57_pool57Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0413 : BasePool := (.leaf ⟨((5815,
    -392, -656), (520, 5719, 1192), (560, -1240, 5705)), 1, 5, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0414 : BasePool := (.leaf ⟨((-4543, -1876,
    -3200), (-3124, -793, 4900), (-2000, 5500, -385)), 2, 4, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0415 : BasePool := (.node gPool2p57_pool57Part0413
    gPool2p57_pool57Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0416 : BasePool := (.leaf ⟨((-3383, 544,
    4760), (-4256, -3017, -2680), (2200, -5000, 2135)), 2, 4, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0417 : BasePool := (.leaf ⟨((2665, 3472,
    -3904), (-4720, 3479, -128), (2240, 3200, 4375)), 2, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0418 : BasePool := (.node gPool2p57_pool57Part0416
    gPool2p57_pool57Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0419 : BasePool := (.node gPool2p57_pool57Part0415
    gPool2p57_pool57Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0420 : BasePool := (.leaf ⟨((4895, 2492, 2056), (-1540,
    5081, -2492), (-2840, 1540, 4895)), 2, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0421 : BasePool := (.leaf ⟨((2975, -1948, -4664), (-1700,
    4711, -3052), (4760, 2900, 1825)), 2, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0422 : BasePool := (.node gPool2p57_pool57Part0420
    gPool2p57_pool57Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0423 : BasePool := (.leaf ⟨((-5855, -236, 248), (340,
    -4505,
    3740), (40, 3748, 4511)), 2, 6, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0424 : BasePool := (.leaf ⟨((479, 4372, -3880), (-5780,
    935,
    340), (872, 3796, 4385)), 3, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0425 : BasePool := (.node gPool2p57_pool57Part0423
    gPool2p57_pool57Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0426 : BasePool := (.node gPool2p57_pool57Part0422
    gPool2p57_pool57Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0427 : BasePool := (.node gPool2p57_pool57Part0419
    gPool2p57_pool57Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0428 : BasePool := (.leaf ⟨((-3785, 2240, 3880), (-1216,
    4375, -3712), (-4312, -3200, -2359)), 3, 3, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0429 : BasePool := (.leaf ⟨((-1591, -5600, -712), (1888,
    -1225, 5416), (-5320, 1240, 2135)), 3, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0430 : BasePool := (.node gPool2p57_pool57Part0428
    gPool2p57_pool57Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0431 : BasePool := (.leaf ⟨((4415, 3820, -560), (2252,
    -3239, -4340), (-3136, 3052, -3905)), 4, 1, 11,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0432 : BasePool := (.leaf ⟨((-1825, -5240, 1900), (-536,
    -1825, -5548), (5548, -1900, 89)), 4, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0433 : BasePool := (.node gPool2p57_pool57Part0431
    gPool2p57_pool57Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0434 : BasePool := (.node gPool2p57_pool57Part0430
    gPool2p57_pool57Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0435 : BasePool := (.leaf ⟨((5527, -1600, 1136), (-320,
    2615, 5240), (-1936, -5000, 2377)), 4, 2,
    14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0436 : BasePool := (.leaf ⟨((65, -5120, 2860), (2992,
    -2431,
    -4420), (5044, 1508, 2585)), 4, 4, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0437 : BasePool := (.node gPool2p57_pool57Part0435
    gPool2p57_pool57Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0438 : BasePool := (.leaf ⟨((5815, 392, 656), (-520,
    5719,
    1192), (-560, -1240, 5705)), 4, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0439 : BasePool := (.leaf ⟨((-5065, 2872, -704), (-1480,
    -3671, -4328), (-2560, -3560, 3895)), 4, 5, 13,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0440 : BasePool := (.node gPool2p57_pool57Part0438
    gPool2p57_pool57Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0441 : BasePool := (.node gPool2p57_pool57Part0437
    gPool2p57_pool57Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0442 : BasePool := (.node gPool2p57_pool57Part0434
    gPool2p57_pool57Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0443 : BasePool := (.node gPool2p57_pool57Part0427
    gPool2p57_pool57Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0444 : BasePool := (.node gPool2p57_pool57Part0412
    gPool2p57_pool57Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0445 : BasePool := (.leaf ⟨((2355, -3762, -3834), (4590,
    -765,
    3570), (-2790, -4434, 2637)), 0, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0446 : BasePool := (.leaf ⟨((-5351, -1220, 2068), (1468,
    2335,
    5176), (-1900, 5240, -1825)), 1, 3, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0447 : BasePool := (.node gPool2p57_pool57Part0445
    gPool2p57_pool57Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0448 : BasePool := (.leaf ⟨((4289, -3952, 620), (-4000,
    -4225, 740), (-52, -964, -5785)), 1, 4, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0449 : BasePool := (.leaf ⟨((-5857, -124, -280), (124,
    3943,
    -4340), (280, -4340, -3935)), 1, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0450 : BasePool := (.node gPool2p57_pool57Part0448
    gPool2p57_pool57Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0451 : BasePool := (.node gPool2p57_pool57Part0447
    gPool2p57_pool57Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0452 : BasePool := (.leaf ⟨((65, 5420, -2240),
    (5812, -359, -700), (-784, -2212, -5375)), 2, 1, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0453 : BasePool := (.leaf ⟨((-3391, -3712, -3020),
    (-4720, 1985, 2860), (-788, 4084, -4135)), 2, 4, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0454 : BasePool := (.node gPool2p57_pool57Part0452
    gPool2p57_pool57Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0455 : BasePool := (.leaf ⟨((-425, 3400, 4760),
    (2872, 4279, -2800), (-5096, 2128, -1975)), 2, 4, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0456 : BasePool := (.leaf ⟨((-4895, -2840, -1540),
    (-2968, 2849, 4180), (-1276, 4268, -3815)), 2, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0457 : BasePool := (.node gPool2p57_pool57Part0455
    gPool2p57_pool57Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0458 : BasePool := (.node gPool2p57_pool57Part0454
    gPool2p57_pool57Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0459 : BasePool := (.node gPool2p57_pool57Part0451
    gPool2p57_pool57Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0460 : BasePool := (.leaf ⟨((1865, -80, 5560), (-2032,
    5449,
    760), (-5176, -2168, 1705)), 4, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0461 : BasePool := (.leaf ⟨((3241,
    40, 4888), (1112, 5705, -784), (-4760, 1360, 3145)), 1, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0462 : BasePool := (.node gPool2p57_pool57Part0460
    gPool2p57_pool57Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0463 : BasePool := (.leaf ⟨((-2945,
    3040, 4060), (3824, 4415, -532), (-3332, 2380, -4199)), 1, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0464 : BasePool := (.leaf ⟨((65, 2240,
    5420), (5360, 2177, -964), (-2380, 4964, -2023)), 1, 5, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0465 : BasePool := (.node gPool2p57_pool57Part0463
    gPool2p57_pool57Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0466 : BasePool := (.node gPool2p57_pool57Part0462
    gPool2p57_pool57Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0467 : BasePool := (.leaf ⟨((-1753, 5204, -2060), (1396,
    2497, 5120), (5420, 1040, -1985)), 2, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0468 : BasePool := (.leaf ⟨((-3213, 1734, -4590), (1290,
    -4995, -2790), (-4734, -2538, 2355)), 0, 4, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0469 : BasePool := (.node gPool2p57_pool57Part0467
    gPool2p57_pool57Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0470 : BasePool := (.leaf ⟨((3097, 3196, 3820), (-4604,
    3553, 760), (-1900, -3400, 4385)), 1, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0471 : BasePool := (.leaf ⟨((-1831, -892, 5500), (2980,
    4735, 1760), (-4708, 3344, -1025)), 2, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0472 : BasePool := (.node gPool2p57_pool57Part0470
    gPool2p57_pool57Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0473 : BasePool := (.node gPool2p57_pool57Part0469
    gPool2p57_pool57Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0474 : BasePool := (.node gPool2p57_pool57Part0466
    gPool2p57_pool57Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0475 : BasePool := (.node gPool2p57_pool57Part0459
    gPool2p57_pool57Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0476 : BasePool := (.leaf ⟨((-385, 5852, 64), (-380, -89,
    5852), (5840, 380, 385)), 2, 6, 6,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0477 : BasePool := (.leaf ⟨((5407, 1724, -1480), (1276,
    857,
    5660), (1880, -5540, 415)), 4, 4, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0478 : BasePool := (.node gPool2p57_pool57Part0476
    gPool2p57_pool57Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0479 : BasePool := (.leaf ⟨((4135, 3020, -2860), (788,
    3391,
    4720), (4084, -3712, 1985)), 4, 4, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0480 : BasePool := (.leaf ⟨((4351, 2368, 3140), (-80,
    4735,
    -3460), (-3932, 2524, 3545)), 2, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0481 : BasePool := (.node gPool2p57_pool57Part0479
    gPool2p57_pool57Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0482 : BasePool := (.node gPool2p57_pool57Part0478
    gPool2p57_pool57Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0483 : BasePool := (.leaf ⟨((2593, -620, -5224), (940,
    5785,
    -220), (5176, -740, 2657)), 2, 3, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0484 : BasePool := (.leaf ⟨((-2431, -3740, 3808), (5308,
    -1255, 2156), (-560, 4340, 3905)), 4, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0485 : BasePool := (.node gPool2p57_pool57Part0483
    gPool2p57_pool57Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0486 : BasePool := (.leaf ⟨((-5065, -704, 2872), (-2560,
    3895, -3560), (-1480, -4328, -3671)), 4, 6, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0487 : BasePool := (.leaf ⟨((5705, 784, -1112), (-1360,
    3145, -4760), (-40, 4888, 3241)), 4, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0488 : BasePool := (.node gPool2p57_pool57Part0486
    gPool2p57_pool57Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0489 : BasePool := (.node gPool2p57_pool57Part0485
    gPool2p57_pool57Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0490 : BasePool := (.node gPool2p57_pool57Part0482
    gPool2p57_pool57Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0491 : BasePool := (.leaf ⟨((-4769, -1292, 3160), (3020,
    935, 4940), (-1592, 5644, -95)), 1,
    1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0492 : BasePool := (.leaf ⟨((2585, 4940, 1820), (-4420,
    935,
    3740), (2860, -3020, 4135)), 1, 0, 9,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0493 : BasePool := (.node gPool2p57_pool57Part0491
    gPool2p57_pool57Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0494 : BasePool := (.leaf ⟨((-3913, 1720, -4016), (-3640,
    -4265, 1720), (-2416, 3640, 3913)), 4, 3,
    14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0495 : BasePool := (.leaf ⟨((-1705, -2840, 4840), (4904,
    1705, 2728), (-2728, 4840, 1879)), 4, 3, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0496 : BasePool := (.node gPool2p57_pool57Part0494
    gPool2p57_pool57Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0497 : BasePool := (.node gPool2p57_pool57Part0493
    gPool2p57_pool57Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0498 : BasePool := (.leaf ⟨((3175, -268, -4924), (3700,
    4001, 2168), (3260, -4280, 2335)),
    4, 5, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0499 : BasePool := (.leaf ⟨((799, -3332, 4760), (-5180,
    -2585, -940), (2632, -4076, -3295)), 2, 4,
    10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0500 : BasePool := (.node gPool2p57_pool57Part0498
    gPool2p57_pool57Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0501 : BasePool := (.leaf ⟨((-3241, -3400, 3512), (-4088,
    -425, -4184), (2680, -4760, -2135)),
    1, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0502 : BasePool := (.leaf ⟨((-2665, -5120, -1040), (5120,
    -2327, -1664), (1040, -1664, 5527)), 4, 6,
    5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0503 : BasePool := (.node gPool2p57_pool57Part0501
    gPool2p57_pool57Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0504 : BasePool := (.node gPool2p57_pool57Part0500
    gPool2p57_pool57Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0505 : BasePool := (.node gPool2p57_pool57Part0497
    gPool2p57_pool57Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0506 : BasePool := (.node gPool2p57_pool57Part0490
    gPool2p57_pool57Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0507 : BasePool := (.node gPool2p57_pool57Part0475
    gPool2p57_pool57Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0508 : BasePool := (.node gPool2p57_pool57Part0444
    gPool2p57_pool57Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0509 : BasePool := (.node gPool2p57_pool57Part0381
    gPool2p57_pool57Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p57_pool57Part0510 : BasePool := (.node gPool2p57_pool57Part0254
    gPool2p57_pool57Part0509)

/-- Generated certificate root. -/
noncomputable def pool57 : BasePool := gPool2p57_pool57Part0510

theorem pool57_ok : poolValid 17 23 dirs17 dirs23 pool57 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
