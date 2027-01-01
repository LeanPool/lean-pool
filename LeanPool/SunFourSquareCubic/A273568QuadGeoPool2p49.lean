/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p49 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool49` for the quad geo pool2p49 case. -/
noncomputable abbrev gPool2p49_pool49Part0000 : BasePool := (.leaf ⟨((665, 5780, -740), (2140,
    -935,
    -5380), (-5420, 340, -2215)), 2, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0001 : BasePool := (.leaf ⟨((1535, -3460, 4480), (-5380,
    -2335, 40),
    (1760, -4120, -3785)), 2, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0002 : BasePool := (.node gPool2p49_pool49Part0000
    gPool2p49_pool49Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0003 : BasePool := (.leaf ⟨((3175, -4100, 2740), (388,
    -3041,
    -5000), (4916, 2888, -1375)), 1, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0004 : BasePool := (.leaf ⟨((4063, -340, 4216), (3820,
    -2215, -3860),
    (1816, 5420, -1313)), 3, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0005 : BasePool := (.node gPool2p49_pool49Part0003
    gPool2p49_pool49Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0006 : BasePool := (.node gPool2p49_pool49Part0002
    gPool2p49_pool49Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0007 : BasePool := (.leaf ⟨((-2239, -3248, -4340), (4480,
    1535, -3460), (3052, -4636, 1895)), 4, 4, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0008 : BasePool := (.leaf ⟨((5695, 1376, 268), (1360,
    -5695,
    340), (340, -268, -5849)), 3, 5, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0009 : BasePool := (.node gPool2p49_pool49Part0007
    gPool2p49_pool49Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0010 : BasePool := (.leaf ⟨((-3785, 1760, -4120), (-2720,
    3383,
    3944), (3560, 4456, -1367)), 4, 5, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0011 : BasePool := (.leaf ⟨((-3785, -1760, -4120), (2656,
    -5225,
    -208), (-3608, -2000, 4169)), 2, 3, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0012 : BasePool := (.node gPool2p49_pool49Part0010
    gPool2p49_pool49Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0013 : BasePool := (.node gPool2p49_pool49Part0009
    gPool2p49_pool49Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0014 : BasePool := (.node gPool2p49_pool49Part0006
    gPool2p49_pool49Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0015 : BasePool := (.leaf ⟨((2615, 3040,
    4280), (4384, -3895, 88), (2888, 3160, -4009)), 3, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0016 : BasePool := (.leaf ⟨((3145, 4760, 1360),
    (-3944, 3383, -2720), (-2992, 544, 5015)), 3, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0017 : BasePool := (.node gPool2p49_pool49Part0015
    gPool2p49_pool49Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0018 : BasePool := (.leaf ⟨((-1395, -990,
    -5610), (5610, 765, -1530), (990, -5730, 765)), 0, 0, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0019 : BasePool := (.leaf ⟨((-4415, -3860, -80),
    (-3820, 4385, -760), (560, -520, -5815)), 1, 0, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0020 : BasePool := (.node gPool2p49_pool49Part0018
    gPool2p49_pool49Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0021 : BasePool := (.node gPool2p49_pool49Part0017
    gPool2p49_pool49Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0022 : BasePool := (.leaf ⟨((745, -4960,
    3040), (-3040, -2945, -4060), (4960, -1060, -2945)), 3, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0023 : BasePool := (.leaf ⟨((4995, 1290,
    2790), (-2922, 3645, 3546), (-954, -4410, 3747)), 0, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0024 : BasePool := (.node gPool2p49_pool49Part0022
    gPool2p49_pool49Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0025 : BasePool := (.leaf ⟨((-4947, 2754,
    -1530), (1710, -45, -5610), (-2646, -5178, -765)), 0, 1, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0026 : BasePool := (.leaf ⟨((5043, 990, -2826),
    (2574, 1395, 5082), (1530, -5610, 765)), 0, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0027 : BasePool := (.node gPool2p49_pool49Part0025
    gPool2p49_pool49Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0028 : BasePool := (.node gPool2p49_pool49Part0024
    gPool2p49_pool49Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0029 : BasePool := (.node gPool2p49_pool49Part0021
    gPool2p49_pool49Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0030 : BasePool := (.node gPool2p49_pool49Part0014
    gPool2p49_pool49Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0031 : BasePool := (.leaf ⟨((2355, 2790, -4590), (2538,
    -4995, -1734), (-4734, -1290, -3213)), 0, 3, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0032 : BasePool := (.leaf ⟨((-287, -5816, 700), (4184,
    287,
    4100), (-4100, 700, 4135)), 1, 1, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0033 : BasePool := (.node gPool2p49_pool49Part0031
    gPool2p49_pool49Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0034 : BasePool := (.leaf ⟨((-2663, -4700, 2284), (-4580,
    865, -3560), (2516, -3400, -4063)), 1, 3, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0035 : BasePool := (.leaf ⟨((-2273, -2564, 4760), (964,
    -5273, -2380), (5320, -140, 2465)), 2, 1, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0036 : BasePool := (.node gPool2p49_pool49Part0034
    gPool2p49_pool49Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0037 : BasePool := (.node gPool2p49_pool49Part0033
    gPool2p49_pool49Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0038 : BasePool := (.leaf ⟨((-4249, -940, -3932), (3668,
    -3295, -3176), (-1700, -4760, 2975)), 2, 2, 5,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0039 : BasePool := (.leaf ⟨((-1705, -4840, -2840),
    (-3944,
    3145, -2992), (3992, 1040, -4169)), 2, 2, 14,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0040 : BasePool := (.node gPool2p49_pool49Part0038
    gPool2p49_pool49Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0041 : BasePool := (.leaf ⟨((-2401, 4132, -3400), (-1820,
    -4135, -3740), (-5032, -476, 2975)), 3, 1,
    4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0042 : BasePool := (.leaf ⟨((-3743, -4060, -1976),
    (-2140,
    -665, 5420), (-3976, 4180, -1057)), 3, 3, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0043 : BasePool := (.node gPool2p49_pool49Part0041
    gPool2p49_pool49Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0044 : BasePool := (.node gPool2p49_pool49Part0040
    gPool2p49_pool49Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0045 : BasePool := (.node gPool2p49_pool49Part0037
    gPool2p49_pool49Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0046 : BasePool := (.leaf ⟨((-1025, -4708, -3344), (5500,
    -1831, 892), (-1760,
    -2980, 4735)), 3, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0047 : BasePool := (.leaf ⟨((-1855, -5012, -2416), (4660,
    -2791, 2212), (-3040,
    -1220, 4865)), 3, 5, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0048 : BasePool := (.node gPool2p49_pool49Part0046
    gPool2p49_pool49Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0049 : BasePool := (.leaf ⟨((2335, -4280, -3260), (-5240,
    -2615, -320),
    (-1220, 3040, -4865)), 1, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0050 : BasePool := (.leaf ⟨((-4895, -2840, 1540), (-760,
    -1705, -5560),
    (3140, -4840, 1055)), 1, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0051 : BasePool := (.node gPool2p49_pool49Part0049
    gPool2p49_pool49Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0052 : BasePool := (.node gPool2p49_pool49Part0048
    gPool2p49_pool49Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0053 : BasePool := (.leaf ⟨((2835, 4230, 2910), (5094,
    -2733, -990), (642, 3006, -4995)), 0, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0054 : BasePool := (.leaf ⟨((-1865, 1480, 5360), (-3272,
    4279,
    -2320), (-4496, -3728, -535)), 2, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0055 : BasePool := (.node gPool2p49_pool49Part0053
    gPool2p49_pool49Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0056 : BasePool := (.leaf ⟨((-1433, -5644, 700), (-4844,
    833, -3200), (2980, -1360, -4865)), 3, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0057 : BasePool := (.leaf ⟨((4505, -3740, -340), (3644,
    4225,
    1808), (-908, -1600, 5569)), 3, 3, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0058 : BasePool := (.node gPool2p49_pool49Part0056
    gPool2p49_pool49Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0059 : BasePool := (.node gPool2p49_pool49Part0055
    gPool2p49_pool49Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0060 : BasePool := (.node gPool2p49_pool49Part0052
    gPool2p49_pool49Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0061 : BasePool := (.node gPool2p49_pool49Part0045
    gPool2p49_pool49Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0062 : BasePool := (.node gPool2p49_pool49Part0030
    gPool2p49_pool49Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0063 : BasePool := (.leaf ⟨((2215, -4540, 2980), (796,
    3455,
    4672), (-5372, -1360, 1921)), 3, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0064 : BasePool := (.leaf ⟨((3647,
    4496, 940), (-1504, 2303, -5180), (-4340, 2980, 2585)), 2, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0065 : BasePool := (.node gPool2p49_pool49Part0063
    gPool2p49_pool49Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0066 : BasePool := (.leaf ⟨((-115,
    -4370, -3910), (2714, 3427, -3910), (5198, -1886, 1955)), 3, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0067 : BasePool := (.leaf ⟨((-457, 4576,
    -3640), (4576, -1993, -3080), (-3640, -3080, -3415)), 3, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0068 : BasePool := (.node gPool2p49_pool49Part0066
    gPool2p49_pool49Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0069 : BasePool := (.node gPool2p49_pool49Part0065
    gPool2p49_pool49Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0070 : BasePool := (.leaf ⟨((4097, -1904, -3740), (-2720,
    -5185, -340), (-3196, 1972, -4505)), 4, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0071 : BasePool := (.leaf ⟨((3545, 3460, -3140), (-4660,
    2905, -2060), (340, 3740, 4505)), 4, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0072 : BasePool := (.node gPool2p49_pool49Part0070
    gPool2p49_pool49Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0073 : BasePool := (.leaf ⟨((-3745, 4340, -1240), (4340,
    3905, 560), (1240, -560, -5705)), 1, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0074 : BasePool := (.leaf ⟨((4415, -2720, 2740), (-3040,
    -5015, -80), (2380, -1360, -5185)), 4, 0, 2, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0075 : BasePool := (.node gPool2p49_pool49Part0073
    gPool2p49_pool49Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0076 : BasePool := (.node gPool2p49_pool49Part0072
    gPool2p49_pool49Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0077 : BasePool := (.node gPool2p49_pool49Part0069
    gPool2p49_pool49Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0078 : BasePool := (.leaf ⟨((4029, 4230, -522), (1530,
    -765,
    5610), (3978, -3990, -1629)), 0, 3,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0079 : BasePool := (.leaf ⟨((4279, -3272, 2320), (1480,
    -1865, -5360), (3728, 4496, -535)), 1, 4, 7,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0080 : BasePool := (.node gPool2p49_pool49Part0078
    gPool2p49_pool49Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0081 : BasePool := (.leaf ⟨((4505, -3460, -1460), (2788,
    4609, -2320), (2516, 1088, 5185)), 2, 1,
    17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0082 : BasePool := (.leaf ⟨((353, -1720, 5596), (5800,
    865,
    -100), (-796, 5540, 1753)), 2, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0083 : BasePool := (.node gPool2p49_pool49Part0081
    gPool2p49_pool49Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0084 : BasePool := (.node gPool2p49_pool49Part0080
    gPool2p49_pool49Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0085 : BasePool := (.leaf ⟨((5785, -740, 620), (-964,
    -4225,
    3952), (-52, -4000, -4289)), 2, 3, 8,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0086 : BasePool := (.leaf ⟨((-1705, 2840, 4840), (-4904,
    1705, -2728), (-2728, -4840, 1879)), 2, 3, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0087 : BasePool := (.node gPool2p49_pool49Part0085
    gPool2p49_pool49Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0088 : BasePool := (.leaf ⟨((-4225, 3524, 2032), (-740,
    2215, -5380), (-4000, -4132, -1151)), 2, 5, 16,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0089 : BasePool := (.leaf ⟨((5695, -340, 1360), (1292,
    3481,
    -4540), (-544, 4708, 3455)), 3, 1, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0090 : BasePool := (.node gPool2p49_pool49Part0088
    gPool2p49_pool49Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0091 : BasePool := (.node gPool2p49_pool49Part0087
    gPool2p49_pool49Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0092 : BasePool := (.node gPool2p49_pool49Part0084
    gPool2p49_pool49Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0093 : BasePool := (.node gPool2p49_pool49Part0077
    gPool2p49_pool49Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0094 : BasePool := (.leaf ⟨((4697, 604, -3460), (3004,
    2303,
    4480), (1820, -5360,
    1535)), 3, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0095 : BasePool := (.leaf ⟨((3745, -1240, 4340), (4216,
    2975, -2788), (-1612, 4900, 2791)),
    4, 3, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0096 : BasePool := (.node gPool2p49_pool49Part0094
    gPool2p49_pool49Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0097 : BasePool := (.leaf ⟨((5375, 700, -2240), (-2212,
    -359, -5420), (-784, 5812, -65)),
    4, 4, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0098 : BasePool := (.leaf ⟨((-3647, -1504, 4340), (-4496,
    2303, -2980), (-940, -5180, -2585)), 4,
    4, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0099 : BasePool := (.node gPool2p49_pool49Part0097
    gPool2p49_pool49Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0100 : BasePool := (.node gPool2p49_pool49Part0096
    gPool2p49_pool49Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0101 : BasePool := (.leaf ⟨((-5735, 476, -1132), (740,
    -2975, -5000), (-980, -5032,
    2849)), 4, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0102 : BasePool := (.leaf ⟨((-5015, -1360, 2720), (-80,
    5303, 2504), (-3040, 2104, -4553)),
    4, 5, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0103 : BasePool := (.node gPool2p49_pool49Part0101
    gPool2p49_pool49Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0104 : BasePool := (.leaf ⟨((4135, -4084, 788), (2860,
    1985,
    -4720), (3020, 3712, 3391)),
    4, 5, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0105 : BasePool := (.leaf ⟨((-3455, 4672, 796), (-1360,
    -1921, 5372), (4540, 2980, 2215)), 1, 5,
    8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0106 : BasePool := (.node gPool2p49_pool49Part0104
    gPool2p49_pool49Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0107 : BasePool := (.node gPool2p49_pool49Part0103
    gPool2p49_pool49Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0108 : BasePool := (.node gPool2p49_pool49Part0100
    gPool2p49_pool49Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0109 : BasePool := (.leaf ⟨((-4135, 3700, -1900), (-1900,
    703, 5504), (3700,
    4496, 703)), 3, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0110 : BasePool := (.leaf ⟨((-1993, -4576, 3080), (-4576,
    -457, -3640), (3080, -3640,
    -3415)), 1, 4, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0111 : BasePool := (.node gPool2p49_pool49Part0109
    gPool2p49_pool49Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0112 : BasePool := (.leaf ⟨((5215, 2060, -1720), (2380,
    -5287, 884), (-1240,
    -1484, -5537)), 4, 5, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0113 : BasePool := (.leaf ⟨((2615, 4384, -2888), (3040,
    -3895, -3160), (-4280, -88,
    -4009)), 4, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0114 : BasePool := (.node gPool2p49_pool49Part0112
    gPool2p49_pool49Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0115 : BasePool := (.node gPool2p49_pool49Part0111
    gPool2p49_pool49Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0116 : BasePool := (.leaf ⟨((-5705, 296, 1328), (-1240,
    1225, -5600),
    (-560, -5728, -1129)), 4, 5, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0117 : BasePool := (.leaf ⟨((-115, 2530, -5290), (506,
    -5267, -2530),
    (-5842, -506, -115)), 3, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0118 : BasePool := (.node gPool2p49_pool49Part0116
    gPool2p49_pool49Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0119 : BasePool := (.leaf ⟨((415, -3640, 4580), (3304,
    3935,
    2828),
    (-4828, 2380, 2329)), 4, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0120 : BasePool := (.leaf ⟨((3295, -2104, -4372), (-4840,
    -1055, -3140),
    (340, 5372, -2329)), 4, 5, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0121 : BasePool := (.node gPool2p49_pool49Part0119
    gPool2p49_pool49Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0122 : BasePool := (.node gPool2p49_pool49Part0118
    gPool2p49_pool49Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0123 : BasePool := (.node gPool2p49_pool49Part0115
    gPool2p49_pool49Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0124 : BasePool := (.node gPool2p49_pool49Part0108
    gPool2p49_pool49Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0125 : BasePool := (.node gPool2p49_pool49Part0093
    gPool2p49_pool49Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0126 : BasePool := (.node gPool2p49_pool49Part0062
    gPool2p49_pool49Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0127 : BasePool := (.leaf ⟨((865, -5800, -100), (1720,
    353,
    -5596), (5540, 796, 1753)), 4, 5, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0128 : BasePool := (.leaf ⟨((-1869,
    5130, 2142), (-3690, -2835, 3570), (4158, -210, 4131)), 0, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0129 : BasePool := (.node gPool2p49_pool49Part0127
    gPool2p49_pool49Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0130 : BasePool := (.leaf ⟨((4995,
    2790, -1290), (-2538, 2355, -4734), (-1734, 4590, 3213)), 0, 2, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0131 : BasePool := (.leaf ⟨((1485, -3570,
    -4410), (-3570, -4131, 2142), (-4410, 2142, -3219)), 0, 5, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0132 : BasePool := (.node gPool2p49_pool49Part0130
    gPool2p49_pool49Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0133 : BasePool := (.node gPool2p49_pool49Part0129
    gPool2p49_pool49Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0134 : BasePool := (.leaf ⟨((-2777, -140, 5164), (2420,
    -5215, 1160), (4564, 2680, 2527)), 1, 2, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0135 : BasePool := (.leaf ⟨((3391,
    4720, 788), (3712, -1985, -4084), (-3020, 2860, -4135)), 2, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0136 : BasePool := (.node gPool2p49_pool49Part0134
    gPool2p49_pool49Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0137 : BasePool := (.leaf ⟨((2215,
    -3524, -4132), (-740, 4225, -4000), (5380, 2032, 1151)), 2, 5, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0138 : BasePool := (.leaf ⟨((-289, 952,
    -5780), (-5848, 289, 340), (340, 5780, 935)), 4, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0139 : BasePool := (.node gPool2p49_pool49Part0137
    gPool2p49_pool49Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0140 : BasePool := (.node gPool2p49_pool49Part0136
    gPool2p49_pool49Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0141 : BasePool := (.node gPool2p49_pool49Part0133
    gPool2p49_pool49Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0142 : BasePool := (.leaf ⟨((-1955, 782, -5474), (1610,
    5635, 230), (5290, -1426, -2093)), 3, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0143 : BasePool := (.leaf ⟨((4375,
    2240, -3200), (2240, -5375, -700), (-3200, -700, -4865)), 3, 0, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0144 : BasePool := (.node gPool2p49_pool49Part0142
    gPool2p49_pool49Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0145 : BasePool := (.leaf ⟨((-1825, -2900, -4760),
    (-1900,
    -4385, 3400), (-5240, 2600, 425)), 4, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0146 : BasePool := (.leaf ⟨((1155, -3690, -4410), (3366,
    -3213, 3570), (-4662, -3234, 1485)), 0, 4, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0147 : BasePool := (.node gPool2p49_pool49Part0145
    gPool2p49_pool49Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0148 : BasePool := (.node gPool2p49_pool49Part0144
    gPool2p49_pool49Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0149 : BasePool := (.leaf ⟨((-2585, -220, -5260), (-4708,
    2719, 2200), (2356, 5192, -1375)), 4, 4, 14,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0150 : BasePool := (.leaf ⟨((-5635, -1426, 782), (230,
    2093,
    5474), (-1610, 5290, -1955)), 1, 5, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0151 : BasePool := (.node gPool2p49_pool49Part0149
    gPool2p49_pool49Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0152 : BasePool := (.leaf ⟨((5185, 2516, 1088), (2380,
    -5287, 884), (1360, -340, -5695)), 4, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0153 : BasePool := (.leaf ⟨((425, 5576, 1768), (3400,
    1207,
    -4624), (-4760, 1360, -3145)), 2, 5, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0154 : BasePool := (.node gPool2p49_pool49Part0152
    gPool2p49_pool49Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0155 : BasePool := (.node gPool2p49_pool49Part0151
    gPool2p49_pool49Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0156 : BasePool := (.node gPool2p49_pool49Part0148
    gPool2p49_pool49Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0157 : BasePool := (.node gPool2p49_pool49Part0141
    gPool2p49_pool49Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0158 : BasePool := (.leaf ⟨((-935, 5780, -340), (2140,
    665,
    5420), (5380, 740,
    -2215)), 4, 0, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0159 : BasePool := (.leaf ⟨((-935, -5780, 340), (-2140,
    665,
    5420), (-5380, 740, -2215)),
    1, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0160 : BasePool := (.node gPool2p49_pool49Part0158
    gPool2p49_pool49Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0161 : BasePool := (.leaf ⟨((-1827, -2490, -4986),
    (-5514,
    45, 1998), (-810, 5310, -2355)),
    0, 2, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0162 : BasePool := (.leaf ⟨((-765, 4590, 3570), (5778,
    1005,
    -54), (-654, 3510, -4653)), 0, 3, 13,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0163 : BasePool := (.node gPool2p49_pool49Part0161
    gPool2p49_pool49Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0164 : BasePool := (.node gPool2p49_pool49Part0160
    gPool2p49_pool49Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0165 : BasePool := (.leaf ⟨((1395, -2574, -5082), (-990,
    5043, -2826), (5610, 1530, 765)), 0,
    5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0166 : BasePool := (.leaf ⟨((-4609, -3460, 1088), (-2788,
    4505, 2516), (-2320, 1460, -5185)), 1, 2, 1,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0167 : BasePool := (.node gPool2p49_pool49Part0165
    gPool2p49_pool49Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0168 : BasePool := (.leaf ⟨((217, 2380, 5356), (1580,
    -5185,
    2240), (5644, 1360, -833)), 1, 2, 3,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0169 : BasePool := (.leaf ⟨((-3145, 4760, -1360), (3736,
    1225, -4352), (-3248, -3200, -3689)), 1, 2, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0170 : BasePool := (.node gPool2p49_pool49Part0168
    gPool2p49_pool49Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0171 : BasePool := (.node gPool2p49_pool49Part0167
    gPool2p49_pool49Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0172 : BasePool := (.node gPool2p49_pool49Part0164
    gPool2p49_pool49Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0173 : BasePool := (.leaf ⟨((-415, 5540, 1880), (164,
    1895,
    -5548), (-5848, -340,
    -289)), 1, 2, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0174 : BasePool := (.leaf ⟨((745, 3040, 4960), (544,
    -5015,
    2992), (5792, 80, -919)), 1, 2,
    12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0175 : BasePool := (.node gPool2p49_pool49Part0173
    gPool2p49_pool49Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0176 : BasePool := (.leaf ⟨((1207, 5560, -1424), (-3400,
    1865, 4400), (4624, -80, 3607)), 1, 2,
    18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0177 : BasePool := (.leaf ⟨((2135, 4760, -2680), (4184,
    425,
    4088), (3512, -3400, -3241)), 1, 3, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0178 : BasePool := (.node gPool2p49_pool49Part0176
    gPool2p49_pool49Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0179 : BasePool := (.node gPool2p49_pool49Part0175
    gPool2p49_pool49Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0180 : BasePool := (.leaf ⟨((-1855, 4940, -2560), (364,
    -2585, -5252), (-5552, -1820, 511)),
    1, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0181 : BasePool := (.leaf ⟨((-863, 4120, 4084), (4280,
    -2335, 3260), (3916, 3460, -2663)), 1, 3, 9,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0182 : BasePool := (.node gPool2p49_pool49Part0180
    gPool2p49_pool49Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0183 : BasePool := (.leaf ⟨((-65, 5680, -1460), (-5120,
    -767, -2756), (-2860, 1244, 4967)), 1, 5, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0184 : BasePool := (.leaf ⟨((1825, 5548, -536), (-1900,
    89,
    -5548), (-5240, 1900, 1825)), 1, 5, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0185 : BasePool := (.node gPool2p49_pool49Part0183
    gPool2p49_pool49Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0186 : BasePool := (.node gPool2p49_pool49Part0182
    gPool2p49_pool49Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0187 : BasePool := (.node gPool2p49_pool49Part0179
    gPool2p49_pool49Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0188 : BasePool := (.node gPool2p49_pool49Part0172
    gPool2p49_pool49Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0189 : BasePool := (.node gPool2p49_pool49Part0157
    gPool2p49_pool49Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0190 : BasePool := (.leaf ⟨((-2585, 2356, 4708), (5260,
    1375, 2200), (-220,
    5192, -2719)), 1, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0191 : BasePool := (.leaf ⟨((1975, 616, 5488), (4760,
    -3145,
    -1360), (2800, 4912,
    -1559)), 1, 5, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0192 : BasePool := (.node gPool2p49_pool49Part0190
    gPool2p49_pool49Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0193 : BasePool := (.leaf ⟨((3145, 4912, 616), (-1360,
    1559,
    -5488), (-4760, 2800,
    1975)), 1, 5, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0194 : BasePool := (.leaf ⟨((5185, 2608, 844), (2720,
    -5119,
    -892), (340, 1180, -5735)),
    1, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0195 : BasePool := (.node gPool2p49_pool49Part0193
    gPool2p49_pool49Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0196 : BasePool := (.node gPool2p49_pool49Part0192
    gPool2p49_pool49Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0197 : BasePool := (.leaf ⟨((-3545, 4588, -884), (-4660,
    -3391, 1088), (340, 1360,
    5695)), 1, 6, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0198 : BasePool := (.leaf ⟨((-3145, -4624, -1768),
    (-3440,
    535, 4720), (-3560, 3568,
    -2999)), 1, 6, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0199 : BasePool := (.node gPool2p49_pool49Part0197
    gPool2p49_pool49Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0200 : BasePool := (.leaf ⟨((5185, 844, 2608), (340,
    -5735,
    1180), (2720, -892,
    -5119)), 1, 6, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0201 : BasePool := (.leaf ⟨((2777, 3836, 3460), (1636,
    3073,
    -4720), (-4900, 3200, 385)),
    2, 1, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0202 : BasePool := (.node gPool2p49_pool49Part0200
    gPool2p49_pool49Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0203 : BasePool := (.node gPool2p49_pool49Part0199
    gPool2p49_pool49Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0204 : BasePool := (.node gPool2p49_pool49Part0196
    gPool2p49_pool49Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0205 : BasePool := (.leaf ⟨((511, -5552, 1820), (-2560,
    -1855, -4940),
    (5252, -364, -2585)), 2, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0206 : BasePool := (.leaf ⟨((865, 1720, 5540), (-1528,
    5471,
    -1460), (-5596,
    -1228, 1255)), 2, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0207 : BasePool := (.node gPool2p49_pool49Part0205
    gPool2p49_pool49Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0208 : BasePool := (.leaf ⟨((1129, 5680, -928), (-5072,
    535,
    -2896),
    (-2720, 1360, 5015)), 2, 2, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0209 : BasePool := (.leaf ⟨((-4097, -3740, 1904), (-1540,
    3815, 4180), (-3904,
    2420, -3647)), 2, 2, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0210 : BasePool := (.node gPool2p49_pool49Part0208
    gPool2p49_pool49Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0211 : BasePool := (.node gPool2p49_pool49Part0207
    gPool2p49_pool49Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0212 : BasePool := (.leaf ⟨((1207, -2480, -5176), (-1360,
    5015,
    -2720), (5576, 1760, 457)), 2, 3, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0213 : BasePool := (.leaf ⟨((-5785, -388, -884), (220,
    -5759, 1088),
    (-940, 1040, 5695)), 2, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0214 : BasePool := (.node gPool2p49_pool49Part0212
    gPool2p49_pool49Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0215 : BasePool := (.leaf ⟨((-4385, -872, -3796), (3880,
    -479, -4372),
    (340, -5780, 935)), 2, 5, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0216 : BasePool := (.leaf ⟨((985, 5764, 452), (4540,
    -1055,
    3560), (3580, -248,
    -4639)), 2, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0217 : BasePool := (.node gPool2p49_pool49Part0215
    gPool2p49_pool49Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0218 : BasePool := (.node gPool2p49_pool49Part0214
    gPool2p49_pool49Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0219 : BasePool := (.node gPool2p49_pool49Part0211
    gPool2p49_pool49Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0220 : BasePool := (.node gPool2p49_pool49Part0204
    gPool2p49_pool49Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0221 : BasePool := (.leaf ⟨((-3455, 4708, -544), (-4540,
    -3481, -1292), (-1360, -340, 5695)), 2, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0222 : BasePool := (.leaf ⟨((-2585, 3580, 3860), (-220,
    4223,
    -4064), (-5260, -1936, -1727)), 2, 6, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0223 : BasePool := (.node gPool2p49_pool49Part0221
    gPool2p49_pool49Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0224 : BasePool := (.leaf ⟨((5471, 1528, 1460), (-1720,
    865, 5540), (1228, -5596, 1255)), 3, 1, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0225 : BasePool := (.leaf ⟨((287, -4184, 4100), (5816,
    -287,
    -700), (700, 4100, 4135)), 3, 1, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0226 : BasePool := (.node gPool2p49_pool49Part0224
    gPool2p49_pool49Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0227 : BasePool := (.node gPool2p49_pool49Part0223
    gPool2p49_pool49Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0228 : BasePool := (.leaf ⟨((289, -5848, 340), (-1880,
    -415, -5540), (5548, 164, -1895)), 3, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0229 : BasePool := (.leaf ⟨((-4951, -2600, -1768),
    (-1768,
    -425, 5576), (-2600, 5240, -425)), 3, 2, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0230 : BasePool := (.node gPool2p49_pool49Part0228
    gPool2p49_pool49Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0231 : BasePool := (.leaf ⟨((-2327, -2560, -4736),
    (2560, -5065, 1480), (-4736, -1480, 3127)), 3, 2, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0232 : BasePool := (.leaf ⟨((-3145, 4840, 1040),
    (-3944, -1705, -3992), (-2992, -2840, 4169)), 3, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0233 : BasePool := (.node gPool2p49_pool49Part0231
    gPool2p49_pool49Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0234 : BasePool := (.node gPool2p49_pool49Part0230
    gPool2p49_pool49Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0235 : BasePool := (.node gPool2p49_pool49Part0227
    gPool2p49_pool49Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0236 : BasePool := (.leaf ⟨((935, -3740, -4420), (5660,
    -353, 1496), (-1220, -4504, 3553)), 3, 5, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0237 : BasePool := (.leaf ⟨((4265, 808, 3944), (1880,
    4681,
    -2992), (-3560, 3440, 3145)), 3, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0238 : BasePool := (.node gPool2p49_pool49Part0236
    gPool2p49_pool49Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0239 : BasePool := (.leaf ⟨((4135, 788, 4084), (3020,
    3391,
    -3712), (-2860, 4720, 1985)), 3, 5, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0240 : BasePool := (.leaf ⟨((-1895,
    3596, 4228), (-4340, -3745, 1240), (3460, -2728, 3871)), 3, 5, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0241 : BasePool := (.node gPool2p49_pool49Part0239
    gPool2p49_pool49Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0242 : BasePool := (.node gPool2p49_pool49Part0238
    gPool2p49_pool49Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0243 : BasePool := (.leaf ⟨((935, -5780, -340), (2420,
    703,
    -5296), (5260, 704, 2497)), 3, 5, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0244 : BasePool := (.leaf ⟨((-1255,
    -3740, -4340), (-5308, 2431, -560), (2156, 3808, -3905)), 4, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0245 : BasePool := (.node gPool2p49_pool49Part0243
    gPool2p49_pool49Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0246 : BasePool := (.leaf ⟨((703,
    5504, -1900), (4496, 703, 3700), (3700, -1900, -4135)), 4, 1, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0247 : BasePool := (.leaf ⟨((-415, 5560,
    -1820), (5416, 1055, 1988), (2212, -1540, -5209)), 4, 2, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0248 : BasePool := (.node gPool2p49_pool49Part0246
    gPool2p49_pool49Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0249 : BasePool := (.node gPool2p49_pool49Part0245
    gPool2p49_pool49Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0250 : BasePool := (.node gPool2p49_pool49Part0242
    gPool2p49_pool49Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0251 : BasePool := (.node gPool2p49_pool49Part0235
    gPool2p49_pool49Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0252 : BasePool := (.node gPool2p49_pool49Part0220
    gPool2p49_pool49Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0253 : BasePool := (.node gPool2p49_pool49Part0189
    gPool2p49_pool49Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0254 : BasePool := (.node gPool2p49_pool49Part0126
    gPool2p49_pool49Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0255 : BasePool := (.leaf ⟨((3689, 4480, -848), (4352,
    -3785, -1064), (-1360, 40,
    -5705)), 4, 2, 18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0256 : BasePool := (.leaf ⟨((-1921, 5380, -1328), (-4828,
    -935, 3196), (2720, 2140,
    4735)), 4, 2, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0257 : BasePool := (.node gPool2p49_pool49Part0255
    gPool2p49_pool49Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0258 : BasePool := (.leaf ⟨((-5471, -760, -1972), (472,
    4895, -3196), (2060,
    -3140, -4505)), 4, 3, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0259 : BasePool := (.leaf ⟨((217, -2380, -5356), (-1580,
    -5185, 2240), (-5644, 1360,
    -833)), 4, 3, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0260 : BasePool := (.node gPool2p49_pool49Part0258
    gPool2p49_pool49Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0261 : BasePool := (.node gPool2p49_pool49Part0257
    gPool2p49_pool49Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0262 : BasePool := (.leaf ⟨((2177, -5360, 964), (-2240,
    65,
    5420), (-4964,
    -2380, -2023)), 4, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0263 : BasePool := (.leaf ⟨((-73, -5840, -536), (-80,
    -535,
    5840), (-5864, 80,
    -73)), 4, 3, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0264 : BasePool := (.node gPool2p49_pool49Part0262
    gPool2p49_pool49Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0265 : BasePool := (.leaf ⟨((-3679, -1460, -4328), (1972,
    4505, -3196), (4120, -3460,
    -2335)), 4, 3, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0266 : BasePool := (.leaf ⟨((-1865, -3400, 4400), (5560,
    -1207, 1424), (80, 4624, 3607)),
    4, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0267 : BasePool := (.node gPool2p49_pool49Part0265
    gPool2p49_pool49Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0268 : BasePool := (.node gPool2p49_pool49Part0264
    gPool2p49_pool49Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0269 : BasePool := (.node gPool2p49_pool49Part0261
    gPool2p49_pool49Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0270 : BasePool := (.leaf ⟨((665, -5780, -740), (5620,
    833,
    -1456), (1540,
    -544, 5633)), 4, 5, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0271 : BasePool := (.leaf ⟨((-665, -5068, 2876), (5420,
    -1601, -1568), (2140, 2480,
    4865)), 4, 5, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0272 : BasePool := (.node gPool2p49_pool49Part0270
    gPool2p49_pool49Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0273 : BasePool := (.leaf ⟨((-2615, 5240, 320), (5000,
    2377,
    1936), (1600, 1136,
    -5527)), 4, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0274 : BasePool := (.leaf ⟨((2975, -3932, -3176), (1700,
    4249, -3668), (4760, 940,
    3295)), 4, 5, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0275 : BasePool := (.node gPool2p49_pool49Part0273
    gPool2p49_pool49Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0276 : BasePool := (.node gPool2p49_pool49Part0272
    gPool2p49_pool49Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0277 : BasePool := (.leaf ⟨((-3545, -4588, 884), (4660,
    -3391, 1088),
    (-340, 1360, 5695)), 4, 6, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0278 : BasePool := (.leaf ⟨((3175, 4652, -1636), (3700,
    -961, 4448), (3260,
    -3440, -3455)), 4, 6, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0279 : BasePool := (.node gPool2p49_pool49Part0277
    gPool2p49_pool49Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0280 : BasePool := (.leaf ⟨((-1025, 5456, 1892), (1760,
    -1535, 5380), (5500,
    1508, -1369)), 4, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0281 : BasePool := (.leaf ⟨((2975, -3176, -3932), (4760,
    3295, 940), (1700, -3668,
    4249)), 4, 6, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0282 : BasePool := (.node gPool2p49_pool49Part0280
    gPool2p49_pool49Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0283 : BasePool := (.node gPool2p49_pool49Part0279
    gPool2p49_pool49Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0284 : BasePool := (.node gPool2p49_pool49Part0276
    gPool2p49_pool49Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0285 : BasePool := (.node gPool2p49_pool49Part0269
    gPool2p49_pool49Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0286 : BasePool := (.leaf ⟨((3565, 2530, 3910), (3910,
    -4301, -782), (2530, 3082, -4301)), 1, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0287 : BasePool := (.leaf ⟨((3815, 3740, 2420), (-1540,
    4097,
    -3904), (-4180, 1904, 3647)), 1, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0288 : BasePool := (.node gPool2p49_pool49Part0286
    gPool2p49_pool49Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0289 : BasePool := (.leaf ⟨((-289, -5780, 952), (-2452,
    985,
    5236), (-5320, -140, -2465)), 4, 3, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0290 : BasePool := (.leaf ⟨((-3545, 884, -4588), (-340,
    5695, 1360),
    (4660, 1088, -3391)), 4, 5, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0291 : BasePool := (.node gPool2p49_pool49Part0289
    gPool2p49_pool49Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0292 : BasePool := (.node gPool2p49_pool49Part0288
    gPool2p49_pool49Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0293 : BasePool := (.leaf ⟨((3815, -3740, -2420), (1540,
    4097, -3904), (4180, 1904, 3647)), 4, 5, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0294 : BasePool := (.leaf ⟨((4265, -1880, -3560), (3560,
    4183,
    2056), (1880, -3656, 4183)), 4, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0295 : BasePool := (.node gPool2p49_pool49Part0293
    gPool2p49_pool49Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0296 : BasePool := (.leaf ⟨((935, 3740, 4420), (-5660,
    -353,
    1496), (1220, -4504, 3553)), 2, 5, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0297 : BasePool := (.leaf ⟨((3565, -2530, -3910), (-3910,
    -4301,
    -782), (-2530, 3082, -4301)), 4, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0298 : BasePool := (.node gPool2p49_pool49Part0296
    gPool2p49_pool49Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0299 : BasePool := (.node gPool2p49_pool49Part0295
    gPool2p49_pool49Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0300 : BasePool := (.node gPool2p49_pool49Part0292
    gPool2p49_pool49Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0301 : BasePool := (.leaf ⟨((-1955, 3266,
    -4462), (-3910, -4163, -1334), (-3910, 2530, 3565)), 4, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0302 : BasePool := (.leaf ⟨((-4275, 1026,
    -3882), (-450, -5757, -1026), (-3990, -450, 4275)), 0, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0303 : BasePool := (.node gPool2p49_pool49Part0301
    gPool2p49_pool49Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0304 : BasePool := (.leaf ⟨((1395, 2574,
    5082), (990, 5043, -2826), (-5610, 1530, 765)), 0, 5, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0305 : BasePool := (.leaf ⟨((1155, 5418, 1926),
    (3690, -2205, 3990), (4410, 426, -3843)), 0, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0306 : BasePool := (.node gPool2p49_pool49Part0304
    gPool2p49_pool49Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0307 : BasePool := (.node gPool2p49_pool49Part0303
    gPool2p49_pool49Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0308 : BasePool := (.leaf ⟨((765, 5406,
    -2142), (5730, -333, 1206), (990, -2250, -5325)), 0, 5, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0309 : BasePool := (.leaf ⟨((-1225, 4760, 3200),
    (-3736, -3145, 3248), (4352, -1360, 3689)), 1, 3, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0310 : BasePool := (.node gPool2p49_pool49Part0308
    gPool2p49_pool49Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0311 : BasePool := (.leaf ⟨((3295, -3176,
    -3668), (4760, 2975, 1700), (940, -3932, 4249)), 1, 5, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0312 : BasePool := (.leaf ⟨((3295, 2632, 4076),
    (4760, -799, -3332), (-940, 5180, -2585)), 2, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0313 : BasePool := (.node gPool2p49_pool49Part0311
    gPool2p49_pool49Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0314 : BasePool := (.node gPool2p49_pool49Part0310
    gPool2p49_pool49Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0315 : BasePool := (.node gPool2p49_pool49Part0307
    gPool2p49_pool49Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0316 : BasePool := (.node gPool2p49_pool49Part0300
    gPool2p49_pool49Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0317 : BasePool := (.node gPool2p49_pool49Part0285
    gPool2p49_pool49Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0318 : BasePool := (.leaf ⟨((-1535, -5456, 1508), (1760,
    1025, 5500), (-5380, 1892, 1369)), 2, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0319 : BasePool := (.leaf ⟨((1985, -4960, -2420), (-4720,
    -193, -3476), (2860, 3124, -4057)), 2, 6, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0320 : BasePool := (.node gPool2p49_pool49Part0318
    gPool2p49_pool49Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0321 : BasePool := (.leaf ⟨((-3073, -560, -4964), (-3040,
    -4415, 2380), (-3964, 3820, 2023)), 4, 2, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0322 : BasePool := (.leaf ⟨((1367, 5320, 2056), (-5000,
    2135, -2200), (-2744, -1240, 5033)), 4, 2, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0323 : BasePool := (.node gPool2p49_pool49Part0321
    gPool2p49_pool49Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0324 : BasePool := (.node gPool2p49_pool49Part0320
    gPool2p49_pool49Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0325 : BasePool := (.leaf ⟨((-5273, 140, 2564), (2380,
    2465,
    4760), (-964, 5320, -2273)), 4, 3, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0326 : BasePool := (.leaf ⟨((935, 4828, 3196), (-5380,
    1921,
    -1328), (-2140, -2720, 4735)), 4, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0327 : BasePool := (.node gPool2p49_pool49Part0325
    gPool2p49_pool49Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0328 : BasePool := (.leaf ⟨((-3937, 2600, 3484), (520,
    -4385, 3860), (4316, 2900, 2713)), 2, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0329 : BasePool := (.leaf ⟨((4417, -3200, 2156), (-2480,
    -4865, -2140), (2956, 700, -5017)), 2, 2, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0330 : BasePool := (.node gPool2p49_pool49Part0328
    gPool2p49_pool49Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0331 : BasePool := (.node gPool2p49_pool49Part0327
    gPool2p49_pool49Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0332 : BasePool := (.node gPool2p49_pool49Part0324
    gPool2p49_pool49Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0333 : BasePool := (.leaf ⟨((2135, -4760, 2680), (-4184,
    425, 4088), (-3512, -3400, -3241)),
    4, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0334 : BasePool := (.leaf ⟨((-5635, 1426, -782), (-230,
    2093, 5474), (1610, 5290, -1955)), 4, 5, 1,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0335 : BasePool := (.node gPool2p49_pool49Part0333
    gPool2p49_pool49Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0336 : BasePool := (.leaf ⟨((1225, 1888, -5416), (-5600,
    1591, -712), (1240, 5320, 2135)), 2, 5, 12,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0337 : BasePool := (.leaf ⟨((2975, 3400, -3740), (-5000,
    2615, -1600), (740, 4000, 4225)), 4, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0338 : BasePool := (.node gPool2p49_pool49Part0336
    gPool2p49_pool49Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0339 : BasePool := (.node gPool2p49_pool49Part0335
    gPool2p49_pool49Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0340 : BasePool := (.leaf ⟨((-1965, -4410, -3330), (3798,
    -3645, 2586), (-4014, -1290, 4077)), 0,
    3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0341 : BasePool := (.leaf ⟨((-4895, -3140, 760), (1540,
    -1055, 5560), (-2840, 4840, 1705)), 1, 0, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0342 : BasePool := (.node gPool2p49_pool49Part0340
    gPool2p49_pool49Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0343 : BasePool := (.leaf ⟨((-1965, 4410, 3330), (-3798,
    -3645, 2586), (4014, -1290, 4077)), 0, 2,
    12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0344 : BasePool := (.leaf ⟨((-2905, -4660, 2060), (-916,
    -1855, -5488), (5012, -3040, 191)), 1, 2, 13,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0345 : BasePool := (.node gPool2p49_pool49Part0343
    gPool2p49_pool49Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0346 : BasePool := (.node gPool2p49_pool49Part0342
    gPool2p49_pool49Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0347 : BasePool := (.node gPool2p49_pool49Part0339
    gPool2p49_pool49Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0348 : BasePool := (.node gPool2p49_pool49Part0332
    gPool2p49_pool49Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0349 : BasePool := (.leaf ⟨((353, 5660, 1496), (-3740,
    -935,
    4420), (4504,
    -1220, 3553)), 1, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0350 : BasePool := (.leaf ⟨((-4279, 3728, 1480), (2320,
    535,
    5360), (3272, 4496,
    -1865)), 2, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0351 : BasePool := (.node gPool2p49_pool49Part0349
    gPool2p49_pool49Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0352 : BasePool := (.leaf ⟨((4007, -2980, 3076), (-3460,
    -4735, -80), (2524,
    -1760, -4993)), 2, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0353 : BasePool := (.leaf ⟨((-3161, 4540, -1948), (-1852,
    1055, 5464), (4580, 3560,
    865)), 2, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0354 : BasePool := (.node gPool2p49_pool49Part0352
    gPool2p49_pool49Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0355 : BasePool := (.node gPool2p49_pool49Part0351
    gPool2p49_pool49Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0356 : BasePool := (.leaf ⟨((-4681, 2992, 1880), (3440,
    3145, 3560), (808,
    3944, -4265)), 3, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0357 : BasePool := (.leaf ⟨((-5015, -2992, 544), (-80,
    -919,
    -5792), (3040, -4960,
    745)), 3, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0358 : BasePool := (.node gPool2p49_pool49Part0356
    gPool2p49_pool49Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0359 : BasePool := (.leaf ⟨((-1255, 4492, 3556), (-4340,
    1631, -3592), (-3740, -3400,
    2975)), 4, 5, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0360 : BasePool := (.leaf ⟨((-1025, -3740, -4400),
    (-1276,
    4505, -3532), (5632, 340,
    -1601)), 1, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0361 : BasePool := (.node gPool2p49_pool49Part0359
    gPool2p49_pool49Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0362 : BasePool := (.node gPool2p49_pool49Part0358
    gPool2p49_pool49Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0363 : BasePool := (.node gPool2p49_pool49Part0355
    gPool2p49_pool49Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0364 : BasePool := (.leaf ⟨((-3455, 3260, 3440), (-1636,
    3175,
    -4652), (-4448, -3700, -961)), 4, 3, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0365 : BasePool := (.leaf ⟨((-4225, -740, 4000), (964,
    -5785, -52),
    (3952, 620, 4289)), 4, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0366 : BasePool := (.node gPool2p49_pool49Part0364
    gPool2p49_pool49Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0367 : BasePool := (.leaf ⟨((-1895, -4228, 3596), (-3460,
    3871, 2728),
    (-4340, -1240, -3745)), 4, 5, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0368 : BasePool := (.leaf ⟨((1895, 5540, 340), (-4340,
    1255,
    3740), (3460,
    -1460, 4505)), 2, 0, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0369 : BasePool := (.node gPool2p49_pool49Part0367
    gPool2p49_pool49Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0370 : BasePool := (.node gPool2p49_pool49Part0366
    gPool2p49_pool49Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0371 : BasePool := (.leaf ⟨((2585, 4940, 1820), (-4940,
    2977, -1064),
    (-1820, -1064, 5473)), 1, 5, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0372 : BasePool := (.leaf ⟨((765, -5406, 2142), (-5730,
    -333, 1206), (-990,
    -2250, -5325)), 0, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0373 : BasePool := (.node gPool2p49_pool49Part0371
    gPool2p49_pool49Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0374 : BasePool := (.leaf ⟨((-4735, 1760, -2980), (2720,
    5015, -1360),
    (2140, -2480, -4865)), 1, 0, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0375 : BasePool := (.leaf ⟨((-4895, 3140, -760), (-1540,
    -1055, 5560),
    (2840, 4840, 1705)), 4, 0, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0376 : BasePool := (.node gPool2p49_pool49Part0374
    gPool2p49_pool49Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0377 : BasePool := (.node gPool2p49_pool49Part0373
    gPool2p49_pool49Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0378 : BasePool := (.node gPool2p49_pool49Part0370
    gPool2p49_pool49Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0379 : BasePool := (.node gPool2p49_pool49Part0363
    gPool2p49_pool49Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0380 : BasePool := (.node gPool2p49_pool49Part0348
    gPool2p49_pool49Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0381 : BasePool := (.node gPool2p49_pool49Part0317
    gPool2p49_pool49Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0382 : BasePool := (.leaf ⟨((-2905, 4660, -2060), (916,
    -1855, -5488), (-5012, -3040, 191)), 4, 3, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0383 : BasePool := (.leaf ⟨((2623, 2800, 4436), (-320,
    -4865, 3260), (5236, -1700, -2023)), 2, 3, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0384 : BasePool := (.node gPool2p49_pool49Part0382
    gPool2p49_pool49Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0385 : BasePool := (.leaf ⟨((-415, -5540, -1880), (-164,
    1895, -5548), (5848, -340, -289)), 4, 3, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0386 : BasePool := (.leaf ⟨((3145, -4912, -616), (1360,
    1559, -5488), (4760, 2800, 1975)), 4, 5, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0387 : BasePool := (.node gPool2p49_pool49Part0385
    gPool2p49_pool49Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0388 : BasePool := (.node gPool2p49_pool49Part0384
    gPool2p49_pool49Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0389 : BasePool := (.leaf ⟨((4505, 3196, 1972), (-3140,
    4895, -760), (-2060, -472, 5471)), 4, 6, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0390 : BasePool := (.leaf ⟨((5065, -1160, 2720), (-1480,
    -5665, 340), (2560, -980, -5185)), 2, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0391 : BasePool := (.node gPool2p49_pool49Part0389
    gPool2p49_pool49Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0392 : BasePool := (.leaf ⟨((3415, 2632, 3976), (-3080,
    4951, -632), (-3640, -1720, 4265)), 1, 5, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0393 : BasePool := (.leaf ⟨((-4225, -964, -3952), (-740,
    5785, -620), (4000, 52, -4289)), 1, 5, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0394 : BasePool := (.node gPool2p49_pool49Part0392
    gPool2p49_pool49Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0395 : BasePool := (.node gPool2p49_pool49Part0391
    gPool2p49_pool49Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0396 : BasePool := (.node gPool2p49_pool49Part0388
    gPool2p49_pool49Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0397 : BasePool := (.leaf ⟨((1975, -616, -5488), (-4760,
    -3145, -1360), (-2800, 4912, -1559)), 4, 5, 9,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0398 : BasePool := (.leaf ⟨((-45, -1998, -5514), (-5310,
    2355, -810), (2490, 4986, -1827)), 0, 5, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0399 : BasePool := (.node gPool2p49_pool49Part0397
    gPool2p49_pool49Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0400 : BasePool := (.leaf ⟨((-5635, -782, 1426), (1610,
    -1955, 5290), (-230, 5474, 2093)), 4, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0401 : BasePool := (.leaf ⟨((289, 340, -5848), (5780,
    935,
    340), (952, -5780, -289)), 2, 2, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0402 : BasePool := (.node gPool2p49_pool49Part0400
    gPool2p49_pool49Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0403 : BasePool := (.node gPool2p49_pool49Part0399
    gPool2p49_pool49Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0404 : BasePool := (.leaf ⟨((-65, -5680, -1460), (5360,
    535,
    -2320), (2380, -1360, 5185)), 3, 0, 7, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0405 : BasePool := (.leaf ⟨((-5735, 140, 1220), (1180,
    -985,
    5660), (340, 5780, 935)), 4, 0, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0406 : BasePool := (.node gPool2p49_pool49Part0404
    gPool2p49_pool49Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0407 : BasePool := (.leaf ⟨((-3145, 3560, -3440), (4760,
    1055, -3260), (-1360, -4540, -3455)), 2, 0, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0408 : BasePool := (.leaf ⟨((5185, 340, -2720), (1580,
    4385,
    3560), (2240, -3880, 3785)), 1, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0409 : BasePool := (.node gPool2p49_pool49Part0407
    gPool2p49_pool49Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0410 : BasePool := (.node gPool2p49_pool49Part0406
    gPool2p49_pool49Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0411 : BasePool := (.node gPool2p49_pool49Part0403
    gPool2p49_pool49Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0412 : BasePool := (.node gPool2p49_pool49Part0396
    gPool2p49_pool49Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0413 : BasePool := (.leaf ⟨((2975, -3400, 3740), (5000,
    2615, -1600), (-740, 4000,
    4225)), 1, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0414 : BasePool := (.leaf ⟨((2397, -5346, -270), (-4590,
    -2205, 2910), (-2754, -978,
    -5085)), 0, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0415 : BasePool := (.node gPool2p49_pool49Part0413
    gPool2p49_pool49Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0416 : BasePool := (.leaf ⟨((1683, 4050, 3894), (306,
    -4125,
    4158), (5610, -990,
    -1395)), 0, 2, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0417 : BasePool := (.leaf ⟨((-935, 4420, -3740), (-5092,
    -2431, -1600), (-2756, 2992,
    4225)), 1, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0418 : BasePool := (.node gPool2p49_pool49Part0416
    gPool2p49_pool49Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0419 : BasePool := (.node gPool2p49_pool49Part0415
    gPool2p49_pool49Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0420 : BasePool := (.leaf ⟨((1025, -5500, 1760), (1892,
    -1369, -5380),
    (5456, 1508, 1535)), 1, 1, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0421 : BasePool := (.leaf ⟨((-2465, 2380, -4760), (5068,
    -551, -2900), (-1624,
    -5332, -1825)), 1, 1, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0422 : BasePool := (.node gPool2p49_pool49Part0420
    gPool2p49_pool49Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0423 : BasePool := (.leaf ⟨((353, -5596, -1720), (-796,
    -1753, 5540),
    (-5800, -100, -865)), 1, 1, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0424 : BasePool := (.leaf ⟨((-3425, -4700, 760), (3868,
    -2201, 3820), (-2776,
    2732, 4385)), 1, 1, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0425 : BasePool := (.node gPool2p49_pool49Part0423
    gPool2p49_pool49Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0426 : BasePool := (.node gPool2p49_pool49Part0422
    gPool2p49_pool49Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0427 : BasePool := (.node gPool2p49_pool49Part0419
    gPool2p49_pool49Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0428 : BasePool := (.leaf ⟨((-2335, -5380, -40), (5372,
    -2329, -340), (296, -172, 5855)), 1, 1, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0429 : BasePool := (.leaf ⟨((3169, 4792, 1180), (1480,
    415,
    -5660), (-4708, 3356, -985)), 1, 1, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0430 : BasePool := (.node gPool2p49_pool49Part0428
    gPool2p49_pool49Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0431 : BasePool := (.leaf ⟨((-5281, -2200, 1292), (808,
    1375, 5644), (-2420, 5260, -935)), 1, 2, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0432 : BasePool := (.leaf ⟨((703, 3700, -4496), (-1900,
    -4135,
    -3700), (-5504, 1900, 703)), 1, 2, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0433 : BasePool := (.node gPool2p49_pool49Part0431
    gPool2p49_pool49Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0434 : BasePool := (.node gPool2p49_pool49Part0430
    gPool2p49_pool49Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0435 : BasePool := (.leaf ⟨((-2329, 3140, -4372),
    (5372, 1055, -2104), (-340, -4840, -3295)), 1, 2, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0436 : BasePool := (.leaf ⟨((3545, -4660, -340),
    (-4588, -3391, -1360), (884, 1088, -5695)), 1, 4, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0437 : BasePool := (.node gPool2p49_pool49Part0435
    gPool2p49_pool49Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0438 : BasePool := (.leaf ⟨((-415, 1820,
    -5560), (-2212, -5209, -1540), (-5416, 1988, 1055)), 1, 4, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0439 : BasePool := (.leaf ⟨((-985, -3820,
    4340), (-5588, 1759, 280), (-1484, -4088, -3935)), 1, 4, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0440 : BasePool := (.node gPool2p49_pool49Part0438
    gPool2p49_pool49Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0441 : BasePool := (.node gPool2p49_pool49Part0437
    gPool2p49_pool49Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0442 : BasePool := (.node gPool2p49_pool49Part0434
    gPool2p49_pool49Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0443 : BasePool := (.node gPool2p49_pool49Part0427
    gPool2p49_pool49Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0444 : BasePool := (.node gPool2p49_pool49Part0412
    gPool2p49_pool49Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0445 : BasePool := (.leaf ⟨((-5185, -1972, 1904), (-1580,
    5479, 1372), (-2240, 700, -5375)), 1, 5,
    7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0446 : BasePool := (.leaf ⟨((-535, 1712, -5584), (80,
    5609,
    1712), (5840, 80, -535)), 1, 5, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0447 : BasePool := (.node gPool2p49_pool49Part0445
    gPool2p49_pool49Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0448 : BasePool := (.leaf ⟨((-865, 4700, -3400), (-4580,
    -2663, -2516), (-3560, 2284, 4063)), 1, 6, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0449 : BasePool := (.leaf ⟨((415, -5660, 1480), (5540,
    857,
    1724), (-1880, 1276, 5407)), 1, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0450 : BasePool := (.node gPool2p49_pool49Part0448
    gPool2p49_pool49Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0451 : BasePool := (.node gPool2p49_pool49Part0447
    gPool2p49_pool49Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0452 : BasePool := (.leaf ⟨((985, -5660, 1180), (-3580,
    -1537, -4384), (4540, 16, -3713)), 1, 6,
    13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0453 : BasePool := (.leaf ⟨((-2905, 5012, -916), (-2060,
    -191, 5488), (4660, 3040, 1855)), 1, 6, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0454 : BasePool := (.node gPool2p49_pool49Part0452
    gPool2p49_pool49Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0455 : BasePool := (.leaf ⟨((-5185, -2560, 980), (1360,
    -4223, -3836), (2380, -3164, 4327)), 1, 6,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0456 : BasePool := (.leaf ⟨((5215, 1720, 2060), (-2632,
    2399, 4660), (524, -5068, 2905)), 2, 1, 5,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0457 : BasePool := (.node gPool2p49_pool49Part0455
    gPool2p49_pool49Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0458 : BasePool := (.node gPool2p49_pool49Part0454
    gPool2p49_pool49Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0459 : BasePool := (.node gPool2p49_pool49Part0451
    gPool2p49_pool49Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0460 : BasePool := (.leaf ⟨((-3295, 4760, 940), (-3176,
    -2975, 3932), (3668, 1700,
    4249)), 2, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0461 : BasePool := (.leaf ⟨((-2273, 5380, 536), (-4540,
    -2215, 2980), (2936, 740, 5023)),
    2, 2, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0462 : BasePool := (.node gPool2p49_pool49Part0460
    gPool2p49_pool49Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0463 : BasePool := (.leaf ⟨((-985, 4340, 3820), (-1484,
    -3935, 4088), (5588, -280, 1759)),
    2, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0464 : BasePool := (.leaf ⟨((833, -1360, 5644), (-3200,
    -4865, -700), (4844, -2980, -1433)), 2, 2,
    8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0465 : BasePool := (.node gPool2p49_pool49Part0463
    gPool2p49_pool49Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0466 : BasePool := (.node gPool2p49_pool49Part0462
    gPool2p49_pool49Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0467 : BasePool := (.leaf ⟨((-1631, 5620, 392), (-908,
    -665,
    5756), (5560, 1540, 1055)),
    2, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0468 : BasePool := (.leaf ⟨((-2537, 4720, 2384), (3440,
    -535, 4720), (4016, 3440, -2537)), 2, 2,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0469 : BasePool := (.node gPool2p49_pool49Part0467
    gPool2p49_pool49Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0470 : BasePool := (.leaf ⟨((1559, -2800, 4912), (-5488,
    -1975, 616), (1360, -4760, -3145)), 2,
    2, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0471 : BasePool := (.leaf ⟨((-1225, 3200, -4760), (4352,
    3689, 1360), (3736, -3248, -3145)), 2, 4, 1,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0472 : BasePool := (.node gPool2p49_pool49Part0470
    gPool2p49_pool49Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0473 : BasePool := (.node gPool2p49_pool49Part0469
    gPool2p49_pool49Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0474 : BasePool := (.node gPool2p49_pool49Part0466
    gPool2p49_pool49Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0475 : BasePool := (.node gPool2p49_pool49Part0459
    gPool2p49_pool49Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0476 : BasePool := (.leaf ⟨((-4681, -2992, -1880),
    (-3440,
    3145, 3560),
    (-808, 3944, -4265)), 2, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0477 : BasePool := (.leaf ⟨((-5119, -2608, 1180), (2720,
    -5185, 340), (892,
    844, 5735)), 2, 4, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0478 : BasePool := (.node gPool2p49_pool49Part0476
    gPool2p49_pool49Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0479 : BasePool := (.leaf ⟨((-1207, -4624, 3400), (1424,
    -3607, -4400), (5560,
    -80, 1865)), 2, 4, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0480 : BasePool := (.leaf ⟨((191, -5488, -2060), (3040,
    1855, -4660), (5012, -916,
    2905)), 2, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0481 : BasePool := (.node gPool2p49_pool49Part0479
    gPool2p49_pool49Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0482 : BasePool := (.node gPool2p49_pool49Part0478
    gPool2p49_pool49Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0483 : BasePool := (.leaf ⟨((1367, 2744, -5000), (2056,
    -5033, -2200),
    (-5320, -1240, -2135)), 2, 4, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0484 : BasePool := (.leaf ⟨((289, 5848, -340), (1880,
    -415,
    -5540), (-5548,
    164, -1895)), 2, 4, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0485 : BasePool := (.node gPool2p49_pool49Part0483
    gPool2p49_pool49Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0486 : BasePool := (.leaf ⟨((1129, 928, -5680), (2720,
    5015,
    1360), (5072,
    -2896, 535)), 2, 4, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0487 : BasePool := (.leaf ⟨((-4505, -2060, 3140), (-1972,
    5471, 760), (-3196, -472,
    -4895)), 2, 4, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0488 : BasePool := (.node gPool2p49_pool49Part0486
    gPool2p49_pool49Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0489 : BasePool := (.node gPool2p49_pool49Part0485
    gPool2p49_pool49Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0490 : BasePool := (.node gPool2p49_pool49Part0482
    gPool2p49_pool49Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0491 : BasePool := (.leaf ⟨((-65, -5360, -2380), (2240,
    2177,
    -4964), (5420, -964, 2023)), 2, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0492 : BasePool := (.leaf ⟨((-5015, -2720, -1360),
    (-1760,
    457, 5576),
    (-2480, 5176, -1207)), 2, 5, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0493 : BasePool := (.node gPool2p49_pool49Part0491
    gPool2p49_pool49Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0494 : BasePool := (.leaf ⟨((2465, 4760, 2380), (5320,
    -2273, -964),
    (140, 2564, -5273)), 2, 5, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0495 : BasePool := (.leaf ⟨((-65, 5812, -784), (-5420,
    -359,
    -2212), (-2240,
    700, 5375)), 2, 5, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0496 : BasePool := (.node gPool2p49_pool49Part0494
    gPool2p49_pool49Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0497 : BasePool := (.node gPool2p49_pool49Part0493
    gPool2p49_pool49Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0498 : BasePool := (.leaf ⟨((-4865, -3260, 320), (1700,
    -2023, 5236),
    (-2800, 4436, 2623)), 2, 5, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0499 : BasePool := (.leaf ⟨((-3425, 3868, -2776), (4700,
    2201, -2732), (-760,
    -3820, -4385)), 2, 5, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0500 : BasePool := (.node gPool2p49_pool49Part0498
    gPool2p49_pool49Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0501 : BasePool := (.leaf ⟨((-1255, -3556, 4492), (3740,
    2975, 3400),
    (-4340, 3592, 1631)), 2, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0502 : BasePool := (.leaf ⟨((3785, 1064, -4352), (40,
    -5705,
    -1360), (-4480,
    848, -3689)), 2, 6, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0503 : BasePool := (.node gPool2p49_pool49Part0501
    gPool2p49_pool49Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0504 : BasePool := (.node gPool2p49_pool49Part0500
    gPool2p49_pool49Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0505 : BasePool := (.node gPool2p49_pool49Part0497
    gPool2p49_pool49Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0506 : BasePool := (.node gPool2p49_pool49Part0490
    gPool2p49_pool49Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0507 : BasePool := (.node gPool2p49_pool49Part0475
    gPool2p49_pool49Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0508 : BasePool := (.node gPool2p49_pool49Part0444
    gPool2p49_pool49Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0509 : BasePool := (.node gPool2p49_pool49Part0381
    gPool2p49_pool49Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p49_pool49Part0510 : BasePool := (.node gPool2p49_pool49Part0254
    gPool2p49_pool49Part0509)

/-- Generated certificate root. -/
noncomputable def pool49 : BasePool := gPool2p49_pool49Part0510

theorem pool49_ok : poolValid 17 23 dirs17 dirs23 pool49 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
