/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p54 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool54` for the quad geo pool2p54 case. -/
noncomputable abbrev gPool2p54_pool54Part0000 : BasePool := (.leaf ⟨((-1369, 5380, -1892), (-1508,
    1535, 5456), (5500, 1760, 1025)), 4, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0001 : BasePool := (.leaf ⟨((-3425, -760, 4700), (-2776,
    -4385,
    -2732), (3868, -3820, 2201)), 4, 3, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0002 : BasePool := (.node gPool2p54_pool54Part0000
    gPool2p54_pool54Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0003 : BasePool := (.leaf ⟨((-65, -5812, -784), (5420,
    -359,
    2212), (-2240, -700, 5375)), 4, 6, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0004 : BasePool := (.leaf ⟨((-4865, -320, 3260), (2800,
    2623, 4436),
    (-1700, 5236, -2023)), 2, 6, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0005 : BasePool := (.node gPool2p54_pool54Part0003
    gPool2p54_pool54Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0006 : BasePool := (.node gPool2p54_pool54Part0002
    gPool2p54_pool54Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0007 : BasePool := (.leaf ⟨((-4735, -3440, -380), (2816,
    -3455, -3812), (2012, -3260, 4441)), 4, 2, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0008 : BasePool := (.leaf ⟨((-2137, 4340, -3316), (2380,
    -2465,
    -4760), (-4916, -3080, -863)), 1, 2, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0009 : BasePool := (.node gPool2p54_pool54Part0007
    gPool2p54_pool54Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0010 : BasePool := (.leaf ⟨((985, 5588, -1484), (-3820,
    1759, 4088), (4340, 280, 3935)), 3, 6, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0011 : BasePool := (.leaf ⟨((-2849, 2840, 4268), (-2968,
    -4895,
    1276), (4180, -1540, 3815)), 4, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0012 : BasePool := (.node gPool2p54_pool54Part0010
    gPool2p54_pool54Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0013 : BasePool := (.node gPool2p54_pool54Part0009
    gPool2p54_pool54Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0014 : BasePool := (.node gPool2p54_pool54Part0006
    gPool2p54_pool54Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0015 : BasePool := (.leaf ⟨((3105, -2760,
    -4140), (1656, 5175, -2208), (4692, 0, 3519)), 0, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0016 : BasePool := (.leaf ⟨((-4135, 3740, 1820),
    (3020, 935, 4940), (2860, 4420, -2585)), 1, 0, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0017 : BasePool := (.node gPool2p54_pool54Part0015
    gPool2p54_pool54Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0018 : BasePool := (.leaf ⟨((4225, -740, -4000),
    (3740, 2975, 3400), (1600, -5000, 2615)), 2, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0019 : BasePool := (.leaf ⟨((-765, -3570, -4590), (654,
    -4653, 3510), (-5778, -54, 1005)), 0, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0020 : BasePool := (.node gPool2p54_pool54Part0018
    gPool2p54_pool54Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0021 : BasePool := (.node gPool2p54_pool54Part0017
    gPool2p54_pool54Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0022 : BasePool := (.leaf ⟨((-1965, 5094,
    2142), (-1530, 1683, -5406), (-5310, -2370, 765)), 0, 5, 4, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0023 : BasePool := (.leaf ⟨((669, -990, -5742),
    (-990, -5715, 870), (-5742, 870, -819)), 0, 3, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0024 : BasePool := (.node gPool2p54_pool54Part0022
    gPool2p54_pool54Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0025 : BasePool := (.leaf ⟨((-45, -1194, -5742),
    (5610, -1683, 306), (-1710, -5490, 1155)), 0, 5, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0026 : BasePool := (.leaf ⟨((-5833, -544, -280), (-544,
    3383, 4760), (-280, 4760, -3415)), 1, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0027 : BasePool := (.node gPool2p54_pool54Part0025
    gPool2p54_pool54Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0028 : BasePool := (.node gPool2p54_pool54Part0024
    gPool2p54_pool54Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0029 : BasePool := (.node gPool2p54_pool54Part0021
    gPool2p54_pool54Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0030 : BasePool := (.node gPool2p54_pool54Part0014
    gPool2p54_pool54Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0031 : BasePool := (.leaf ⟨((-2719, 3608, 3740), (-4840,
    -3295, -340), (1892, -3244, 4505)), 1, 1, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0032 : BasePool := (.leaf ⟨((2177, -964, 5360), (-4964,
    2023, 2380), (-2240, -5420, -65)), 1, 1, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0033 : BasePool := (.node gPool2p54_pool54Part0031
    gPool2p54_pool54Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0034 : BasePool := (.leaf ⟨((-3679, 4328, 1460), (4120,
    2335, 3460), (1972, 3196, -4505)), 1, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0035 : BasePool := (.leaf ⟨((-1255, 4340, 3740), (2156,
    3905, -3808), (-5308, 560, -2431)), 1, 3, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0036 : BasePool := (.node gPool2p54_pool54Part0034
    gPool2p54_pool54Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0037 : BasePool := (.node gPool2p54_pool54Part0033
    gPool2p54_pool54Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0038 : BasePool := (.leaf ⟨((703, 1900, -5504), (-3700,
    -4135, -1900), (-4496, 3700, 703)), 1, 3, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0039 : BasePool := (.leaf ⟨((2399, -4660, -2632), (5068,
    2905, -524), (1720, -2060, 5215)), 1, 3, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0040 : BasePool := (.node gPool2p54_pool54Part0038
    gPool2p54_pool54Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0041 : BasePool := (.leaf ⟨((-4265, -1880, -3560), (808,
    4681, -3440), (3944, -2992, -3145)), 1, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0042 : BasePool := (.leaf ⟨((-2585, -1820, -4940),
    (-5252,
    511, 2560), (-364, 5552, -1855)), 1, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0043 : BasePool := (.node gPool2p54_pool54Part0041
    gPool2p54_pool54Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0044 : BasePool := (.node gPool2p54_pool54Part0040
    gPool2p54_pool54Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0045 : BasePool := (.node gPool2p54_pool54Part0037
    gPool2p54_pool54Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0046 : BasePool := (.leaf ⟨((-1921, 1328, -5380), (-2720,
    4735, 2140), (4828, 3196, -935)),
    1, 4, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0047 : BasePool := (.leaf ⟨((3175, 1636, -4652), (-3260,
    -3455, -3440), (-3700, 4448, -961)), 1,
    5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0048 : BasePool := (.node gPool2p54_pool54Part0046
    gPool2p54_pool54Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0049 : BasePool := (.leaf ⟨((-2615, -320, -5240), (-1600,
    -5527, 1136), (-5000, 1936, 2377)),
    1, 6, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0050 : BasePool := (.leaf ⟨((4735, -2720, -2140), (1328,
    -1921, 5380), (-3196, -4828, -935)), 2, 1,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0051 : BasePool := (.node gPool2p54_pool54Part0049
    gPool2p54_pool54Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0052 : BasePool := (.node gPool2p54_pool54Part0048
    gPool2p54_pool54Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0053 : BasePool := (.leaf ⟨((3241, -1112, 4760), (40,
    -5705,
    -1360), (4888, 784, -3145)),
    2, 1, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0054 : BasePool := (.leaf ⟨((425, -3400, -4760), (-5752,
    -1111, 280), (-1064, 4648, -3415)), 2, 1,
    11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0055 : BasePool := (.node gPool2p54_pool54Part0053
    gPool2p54_pool54Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0056 : BasePool := (.leaf ⟨((1207, 5176, 2480), (5576,
    -457,
    -1760), (-1360, 2720, -5015)), 2,
    1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0057 : BasePool := (.leaf ⟨((-5015, 1360, 2720), (2384,
    5015, 1888), (-1888, 2720, -4841)), 2, 3, 2,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0058 : BasePool := (.node gPool2p54_pool54Part0056
    gPool2p54_pool54Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0059 : BasePool := (.node gPool2p54_pool54Part0055
    gPool2p54_pool54Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0060 : BasePool := (.node gPool2p54_pool54Part0052
    gPool2p54_pool54Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0061 : BasePool := (.node gPool2p54_pool54Part0045
    gPool2p54_pool54Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0062 : BasePool := (.node gPool2p54_pool54Part0030
    gPool2p54_pool54Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0063 : BasePool := (.leaf ⟨((-4097, -1904, 3740), (3904,
    -3647,
    2420), (1540, 4180, 3815)), 2, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0064 : BasePool := (.leaf ⟨((-935, -1220, 5660), (-4828,
    3329, -80),
    (-3196, -4672, -1535)), 2, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0065 : BasePool := (.node gPool2p54_pool54Part0063
    gPool2p54_pool54Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0066 : BasePool := (.leaf ⟨((535, 4720, 3440), (-3440,
    -2537,
    4016), (4720, -2384, 2537)), 2, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0067 : BasePool := (.leaf ⟨((5695, -1292, -544), (340,
    3481,
    -4708),
    (1360, 4540, 3455)), 2, 6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0068 : BasePool := (.node gPool2p54_pool54Part0066
    gPool2p54_pool54Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0069 : BasePool := (.node gPool2p54_pool54Part0065
    gPool2p54_pool54Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0070 : BasePool := (.leaf ⟨((5471, -1460, -1528), (-1228,
    1255, -5596), (1720, 5540, 865)), 3, 3, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0071 : BasePool := (.leaf ⟨((287, -4100, 4184), (-700,
    4135,
    4100), (-5816, -700, -287)), 3, 3, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0072 : BasePool := (.node gPool2p54_pool54Part0070
    gPool2p54_pool54Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0073 : BasePool := (.leaf ⟨((-1895, -3460, -4340), (4636,
    1535, -3248), (3052, -4480, 2239)), 3, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0074 : BasePool := (.leaf ⟨((-4951, 1768, 2600), (-2600,
    425,
    -5240), (-1768, -5576, 425)), 3, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0075 : BasePool := (.node gPool2p54_pool54Part0073
    gPool2p54_pool54Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0076 : BasePool := (.node gPool2p54_pool54Part0072
    gPool2p54_pool54Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0077 : BasePool := (.node gPool2p54_pool54Part0069
    gPool2p54_pool54Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0078 : BasePool := (.leaf ⟨((4505, -3740,
    -340), (-1892, -2719, 4840), (-3244, -3608, -3295)), 3, 4, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0079 : BasePool := (.leaf ⟨((-3145, -1040,
    -4840), (-2992, -4169, 2840), (-3944, 3992, 1705)), 3, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0080 : BasePool := (.node gPool2p54_pool54Part0078
    gPool2p54_pool54Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0081 : BasePool := (.leaf ⟨((4265,
    -3944, -808), (3560, 3145, 3440), (-1880, -2992, 4681)), 3, 6, 2, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0082 : BasePool := (.leaf ⟨((-4865, 1220,
    3040), (-1700, -5593, -476), (2800, -1276, 4993)), 3, 6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0083 : BasePool := (.node gPool2p54_pool54Part0081
    gPool2p54_pool54Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0084 : BasePool := (.node gPool2p54_pool54Part0080
    gPool2p54_pool54Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0085 : BasePool := (.leaf ⟨((-1855, 2560, -4940), (5552,
    511, -1820), (-364, -5252, -2585)), 4, 1, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0086 : BasePool := (.leaf ⟨((2839, 4352, 2720), (-2560,
    3895, -3560), (-4448, 536, 3785)), 4, 1, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0087 : BasePool := (.node gPool2p54_pool54Part0085
    gPool2p54_pool54Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0088 : BasePool := (.leaf ⟨((2377, 1136, 5240), (-1936,
    5527, -320), (-5000, -1600, 2615)), 4, 1, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0089 : BasePool := (.leaf ⟨((-863, -4084, -4120), (-3916,
    -2663, 3460), (-4280, 3260, -2335)), 4, 1, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0090 : BasePool := (.node gPool2p54_pool54Part0088
    gPool2p54_pool54Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0091 : BasePool := (.node gPool2p54_pool54Part0087
    gPool2p54_pool54Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0092 : BasePool := (.node gPool2p54_pool54Part0084
    gPool2p54_pool54Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0093 : BasePool := (.node gPool2p54_pool54Part0077
    gPool2p54_pool54Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0094 : BasePool := (.leaf ⟨((-3145, 1360, -4760), (-3248,
    3689, 3200), (3736, 4352, -1225)),
    4, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0095 : BasePool := (.leaf ⟨((-4609, -1088, 3460), (-2320,
    5185, -1460), (-2788, -2516, -4505)), 4,
    4, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0096 : BasePool := (.node gPool2p54_pool54Part0094
    gPool2p54_pool54Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0097 : BasePool := (.leaf ⟨((4825, -1900, -2740), (-2188,
    -5441, -80), (-2516, 1088, -5185)),
    4, 4, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0098 : BasePool := (.leaf ⟨((745, -4960, -3040), (5792,
    919,
    -80), (544, -2992, 5015)), 4, 4, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0099 : BasePool := (.node gPool2p54_pool54Part0097
    gPool2p54_pool54Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0100 : BasePool := (.node gPool2p54_pool54Part0096
    gPool2p54_pool54Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0101 : BasePool := (.leaf ⟨((1055, -1988, 5416), (1540,
    -5209, -2212), (5560, 1820, -415)),
    4, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0102 : BasePool := (.leaf ⟨((-3145, 1768, 4624), (3560,
    -2999, 3568), (3440, 4720, 535)), 4, 5,
    14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0103 : BasePool := (.node gPool2p54_pool54Part0101
    gPool2p54_pool54Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0104 : BasePool := (.leaf ⟨((5695, 128, -1396), (1360,
    -1921, 5372), (-340, -5540, -1895)), 4,
    5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0105 : BasePool := (.leaf ⟨((985, -5236, -2452), (-140,
    2465, -5320), (5780, 952, 289)), 4, 6, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0106 : BasePool := (.node gPool2p54_pool54Part0104
    gPool2p54_pool54Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0107 : BasePool := (.node gPool2p54_pool54Part0103
    gPool2p54_pool54Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0108 : BasePool := (.node gPool2p54_pool54Part0100
    gPool2p54_pool54Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0109 : BasePool := (.leaf ⟨((-65, 1460, -5680), (2860,
    4967,
    1244), (5120, -2756,
    -767)), 4, 6, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0110 : BasePool := (.leaf ⟨((1825, 536, -5548), (5240,
    1825,
    1900), (1900, -5548, 89)), 4,
    6, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0111 : BasePool := (.node gPool2p54_pool54Part0109
    gPool2p54_pool54Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0112 : BasePool := (.leaf ⟨((3785, 1216, 4312), (2240,
    4375,
    -3200), (-3880, 3712, 2359)), 4,
    6, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0113 : BasePool := (.leaf ⟨((-1255, -5596, 1228), (-5540,
    865, -1720), (1460, -1528, -5471)), 2, 6,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0114 : BasePool := (.node gPool2p54_pool54Part0112
    gPool2p54_pool54Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0115 : BasePool := (.node gPool2p54_pool54Part0111
    gPool2p54_pool54Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0116 : BasePool := (.leaf ⟨((-3425, -2936, 3748), (760,
    -4895, -3140), (4700, -1348,
    3239)), 1, 6, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0117 : BasePool := (.leaf ⟨((-4125, 4050, -990), (306,
    1683,
    5610), (4158, 3894, -1395)),
    0, 1, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0118 : BasePool := (.node gPool2p54_pool54Part0116
    gPool2p54_pool54Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0119 : BasePool := (.leaf ⟨((2335, -1220, -5240), (1468,
    -5351, 1900), (-5176, -2068,
    -1825)), 1, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0120 : BasePool := (.leaf ⟨((-3161, 1948, -4540), (-4580,
    865, 3560), (1852, 5464, 1055)),
    2, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0121 : BasePool := (.node gPool2p54_pool54Part0119
    gPool2p54_pool54Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0122 : BasePool := (.node gPool2p54_pool54Part0118
    gPool2p54_pool54Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0123 : BasePool := (.node gPool2p54_pool54Part0115
    gPool2p54_pool54Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0124 : BasePool := (.node gPool2p54_pool54Part0108
    gPool2p54_pool54Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0125 : BasePool := (.node gPool2p54_pool54Part0093
    gPool2p54_pool54Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0126 : BasePool := (.node gPool2p54_pool54Part0062
    gPool2p54_pool54Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0127 : BasePool := (.leaf ⟨((-2585, -3332, 4076),
    (-5180, 799, -2632), (940, -4760, -3295)), 2, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0128 : BasePool := (.leaf ⟨((-865, -1720, -5540), (5800,
    -353, -796), (-100, -5596, 1753)), 2, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0129 : BasePool := (.node gPool2p54_pool54Part0127
    gPool2p54_pool54Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0130 : BasePool := (.leaf ⟨((5303, 1360, -2104), (80,
    -5015, -3040), (-2504, 2720, -4553)), 3, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0131 : BasePool := (.leaf ⟨((-4057, -2420, 3476), (2860,
    1985,
    4720), (-3124, 4960, -193)), 3, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0132 : BasePool := (.node gPool2p54_pool54Part0130
    gPool2p54_pool54Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0133 : BasePool := (.node gPool2p54_pool54Part0129
    gPool2p54_pool54Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0134 : BasePool := (.leaf ⟨((-3241, 2680, 4088),
    (-3512, 2135, -4184), (-3400, -4760, 425)), 3, 3, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0135 : BasePool := (.leaf ⟨((-5281, -1292, -2200),
    (-2420, 935, 5260), (-808, 5644, -1375)), 3, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0136 : BasePool := (.node gPool2p54_pool54Part0134
    gPool2p54_pool54Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0137 : BasePool := (.leaf ⟨((-2975, 1700, 4760),
    (2788, 5159, -100), (-4216, 2212, -3425)), 4, 1, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0138 : BasePool := (.leaf ⟨((2215, 2636, 4748), (340,
    -5185, 2720), (5420, -752, -2111)), 4, 5, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0139 : BasePool := (.node gPool2p54_pool54Part0137
    gPool2p54_pool54Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0140 : BasePool := (.node gPool2p54_pool54Part0136
    gPool2p54_pool54Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0141 : BasePool := (.node gPool2p54_pool54Part0133
    gPool2p54_pool54Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0142 : BasePool := (.leaf ⟨((5215,
    -1240, -2380), (1720, 5537, 884), (2060, -1484, 5287)), 4, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0143 : BasePool := (.leaf ⟨((767, 1244,
    -5680), (2756, 4967, 1460), (5120, -2860, 65)), 1, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0144 : BasePool := (.node gPool2p54_pool54Part0142
    gPool2p54_pool54Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0145 : BasePool := (.leaf ⟨((3175, 1636,
    4652), (-3260, -3455, 3440), (3700, -4448, -961)), 2, 6, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0146 : BasePool := (.leaf ⟨((5225, -2000,
    -1760), (208, 4169, -4120), (2656, 3608, 3785)), 4, 1, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0147 : BasePool := (.node gPool2p54_pool54Part0145
    gPool2p54_pool54Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0148 : BasePool := (.node gPool2p54_pool54Part0144
    gPool2p54_pool54Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0149 : BasePool := (.leaf ⟨((-4947, -2646, 1710), (-1530,
    -765, -5610), (2754, -5178, -45)), 0, 1, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0150 : BasePool := (.leaf ⟨((-4225, -4000, 740), (-3952,
    4289, 620), (-964, -52, -5785)), 1, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0151 : BasePool := (.node gPool2p54_pool54Part0149
    gPool2p54_pool54Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0152 : BasePool := (.leaf ⟨((-1895, -3596, 4228), (4340,
    -3745, -1240), (3460, 2728, 3871)), 1, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0153 : BasePool := (.leaf ⟨((3565, -1610, -4370), (-4370,
    -3059, -2438), (-1610, 4738, -3059)), 1, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0154 : BasePool := (.node gPool2p54_pool54Part0152
    gPool2p54_pool54Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0155 : BasePool := (.node gPool2p54_pool54Part0151
    gPool2p54_pool54Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0156 : BasePool := (.node gPool2p54_pool54Part0148
    gPool2p54_pool54Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0157 : BasePool := (.node gPool2p54_pool54Part0141
    gPool2p54_pool54Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0158 : BasePool := (.leaf ⟨((-4865, 3040, -1220), (2800,
    4993, 1276), (1700, 476, -5593)),
    1, 6, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0159 : BasePool := (.leaf ⟨((-4553, -2504, 2720), (-2104,
    5303, 1360), (-3040, 80, -5015)), 2, 1,
    4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0160 : BasePool := (.node gPool2p54_pool54Part0158
    gPool2p54_pool54Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0161 : BasePool := (.leaf ⟨((5449, -2168, 80), (-760,
    -1705,
    5560), (-2032, -5176, -1865)), 2, 1,
    14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0162 : BasePool := (.leaf ⟨((-65, 2380, 5360), (-3668,
    -4199, 1820), (4576, -3332, 1535)), 2, 1, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0163 : BasePool := (.node gPool2p54_pool54Part0161
    gPool2p54_pool54Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0164 : BasePool := (.node gPool2p54_pool54Part0160
    gPool2p54_pool54Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0165 : BasePool := (.leaf ⟨((4385, -340, -3880), (1580,
    -5185, 2240), (-3560, -2720,
    -3785)), 1, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0166 : BasePool := (.leaf ⟨((-5441, -1088, 1900), (-80,
    5185, 2740), (-2188, 2516,
    -4825)), 1, 1, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0167 : BasePool := (.node gPool2p54_pool54Part0165
    gPool2p54_pool54Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0168 : BasePool := (.leaf ⟨((-3073, 4964, 560), (3964,
    2023,
    3820), (3040, 2380,
    -4415)), 1, 4, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0169 : BasePool := (.leaf ⟨((935, -3196, -4828), (2140,
    4735, -2720), (5380, -1328,
    1921)), 1, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0170 : BasePool := (.node gPool2p54_pool54Part0168
    gPool2p54_pool54Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0171 : BasePool := (.node gPool2p54_pool54Part0167
    gPool2p54_pool54Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0172 : BasePool := (.node gPool2p54_pool54Part0164
    gPool2p54_pool54Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0173 : BasePool := (.leaf ⟨((3295, 3668, 3176), (-940,
    4249,
    -3932),
    (-4760, 1700, 2975)), 4, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0174 : BasePool := (.leaf ⟨((-3383, 544, -4760), (-2720,
    -5015, 1360),
    (-3944, 2992, 3145)), 1, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0175 : BasePool := (.node gPool2p54_pool54Part0173
    gPool2p54_pool54Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0176 : BasePool := (.leaf ⟨((-2975, -4760, 1700), (-1240,
    -1225,
    -5600), (4900, -3200, -385)), 2, 0, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0177 : BasePool := (.leaf ⟨((1535, 80, -5660), (5360,
    1865,
    1480),
    (1820, -5560, 415)), 2, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0178 : BasePool := (.node gPool2p54_pool54Part0176
    gPool2p54_pool54Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0179 : BasePool := (.node gPool2p54_pool54Part0175
    gPool2p54_pool54Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0180 : BasePool := (.leaf ⟨((-65, 1460, 5680), (-2380,
    5185,
    -1360), (-5360, -2320, 535)), 3, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0181 : BasePool := (.leaf ⟨((1485, -4410, 3570), (4410,
    3219, 2142),
    (-3570, 2142, 4131)), 0, 5, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0182 : BasePool := (.node gPool2p54_pool54Part0180
    gPool2p54_pool54Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0183 : BasePool := (.leaf ⟨((-4375, 2240, 3200), (1216,
    -3785, 4312),
    (3712, 3880, 2359)), 1, 3, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0184 : BasePool := (.leaf ⟨((-703, 704, 5780), (5296,
    2497,
    340), (-2420,
    5260, -935)), 1, 4, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0185 : BasePool := (.node gPool2p54_pool54Part0183
    gPool2p54_pool54Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0186 : BasePool := (.node gPool2p54_pool54Part0182
    gPool2p54_pool54Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0187 : BasePool := (.node gPool2p54_pool54Part0179
    gPool2p54_pool54Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0188 : BasePool := (.node gPool2p54_pool54Part0172
    gPool2p54_pool54Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0189 : BasePool := (.node gPool2p54_pool54Part0157
    gPool2p54_pool54Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0190 : BasePool := (.leaf ⟨((4265, 3944,
    -808), (-3560, 3145, -3440), (-1880, 2992, 4681)), 1, 5, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0191 : BasePool := (.leaf ⟨((2945, 4604, -2128),
    (-4060, 665, -4180), (-3040, 3572, 3521)), 1, 5, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0192 : BasePool := (.node gPool2p54_pool54Part0190
    gPool2p54_pool54Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0193 : BasePool := (.leaf ⟨((1705, -4904, 2728),
    (2840, -1705, -4840), (4840, 2728, 1879)), 1, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0194 : BasePool := (.leaf ⟨((-4735, 2012, 2816), (380,
    -4441, 3812), (3440, 3260, 3455)), 1, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0195 : BasePool := (.node gPool2p54_pool54Part0193
    gPool2p54_pool54Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0196 : BasePool := (.node gPool2p54_pool54Part0192
    gPool2p54_pool54Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0197 : BasePool := (.leaf ⟨((-4225, 1808, 3644),
    (-1600, -5569, 908), (3740, -340, 4505)), 1, 5, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0198 : BasePool := (.leaf ⟨((665, 908, 5756), (-5620,
    1631, 392), (-1540, -5560, 1055)), 1, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0199 : BasePool := (.node gPool2p54_pool54Part0197
    gPool2p54_pool54Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0200 : BasePool := (.leaf ⟨((-1055, 1852, 5464), (-4540,
    3161, -1948), (-3560, -4580, 865)), 1, 6, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0201 : BasePool := (.leaf ⟨((4735, 3460, -80), (2980,
    -4007,
    3076), (1760, -2524, -4993)), 1, 6, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0202 : BasePool := (.node gPool2p54_pool54Part0200
    gPool2p54_pool54Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0203 : BasePool := (.node gPool2p54_pool54Part0199
    gPool2p54_pool54Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0204 : BasePool := (.node gPool2p54_pool54Part0196
    gPool2p54_pool54Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0205 : BasePool := (.leaf ⟨((-2135, 2200,
    -5000), (4760, 3383, -544), (2680, -4256, -3017)), 1, 6, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0206 : BasePool := (.leaf ⟨((-1225, 4760,
    -3200), (-3736, -3145, -3248), (-4352, 1360, 3689)), 2, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0207 : BasePool := (.node gPool2p54_pool54Part0205
    gPool2p54_pool54Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0208 : BasePool := (.leaf ⟨((-5119,
    -1180, 2608), (892, -5735, -844), (2720, -340, 5185)), 2, 2, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0209 : BasePool := (.leaf ⟨((-1207, -3400,
    4624), (-5560, 1865, -80), (-1424, -4400, -3607)), 2, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0210 : BasePool := (.node gPool2p54_pool54Part0208
    gPool2p54_pool54Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0211 : BasePool := (.node gPool2p54_pool54Part0207
    gPool2p54_pool54Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0212 : BasePool := (.leaf ⟨((2329, 340, 5372), (-4372,
    -3295, 2104), (3140, -4840, -1055)), 2, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0213 : BasePool := (.leaf ⟨((-289, 3560, -4652), (5848,
    -95,
    -436), (-340, -4660, -3545)), 2, 2, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0214 : BasePool := (.node gPool2p54_pool54Part0212
    gPool2p54_pool54Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0215 : BasePool := (.leaf ⟨((3481, 340, -4708), (-1292,
    5695, -544), (4540, 1360, 3455)), 2, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0216 : BasePool := (.leaf ⟨((5215,
    -2060, -1720), (524, -2905, 5068), (-2632, -4660, -2399)), 2, 3, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0217 : BasePool := (.node gPool2p54_pool54Part0215
    gPool2p54_pool54Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0218 : BasePool := (.node gPool2p54_pool54Part0214
    gPool2p54_pool54Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0219 : BasePool := (.node gPool2p54_pool54Part0211
    gPool2p54_pool54Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0220 : BasePool := (.node gPool2p54_pool54Part0204
    gPool2p54_pool54Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0221 : BasePool := (.leaf ⟨((-985, -3820, -4340), (-5588,
    1759, -280), (1484, 4088, -3935)), 2, 4,
    7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0222 : BasePool := (.leaf ⟨((1855, 4660, -3040), (-5012,
    2791, 1220), (2416, 2212, 4865)), 2, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0223 : BasePool := (.node gPool2p54_pool54Part0221
    gPool2p54_pool54Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0224 : BasePool := (.leaf ⟨((-2537, -2384, -4720),
    (-4016,
    -2537, 3440), (-3440, 4720, -535)), 2, 4, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0225 : BasePool := (.leaf ⟨((-4583, -3356, 1460), (3644,
    -3967, 2320), (-340, 2720, 5185)), 2, 4, 14, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0226 : BasePool := (.node gPool2p54_pool54Part0224
    gPool2p54_pool54Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0227 : BasePool := (.node gPool2p54_pool54Part0223
    gPool2p54_pool54Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0228 : BasePool := (.leaf ⟨((-2615, 3400, -4000), (1720,
    4777, 2936), (4960, 136, -3127)), 2, 5, 3,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0229 : BasePool := (.leaf ⟨((3415, -3080, -3640), (-3080,
    1993, -4576), (3640, 4576, -457)), 2, 5, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0230 : BasePool := (.node gPool2p54_pool54Part0228
    gPool2p54_pool54Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0231 : BasePool := (.leaf ⟨((-4385, 2056, 3308), (3560,
    95,
    4660), (1580, 5492, -1319)), 2, 5, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0232 : BasePool := (.leaf ⟨((-5015, 1360, 2720), (2480,
    -1207, 5176), (1760, 5576, 457)), 2, 6, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0233 : BasePool := (.node gPool2p54_pool54Part0231
    gPool2p54_pool54Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0234 : BasePool := (.node gPool2p54_pool54Part0230
    gPool2p54_pool54Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0235 : BasePool := (.node gPool2p54_pool54Part0227
    gPool2p54_pool54Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0236 : BasePool := (.leaf ⟨((-65, 2380, 5360), (-5420,
    2023,
    -964), (-2240, -4964, 2177)), 2, 6, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0237 : BasePool := (.leaf ⟨((-65, 784, -5812), (2240,
    5375,
    700), (5420, -2212, -359)), 2, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0238 : BasePool := (.node gPool2p54_pool54Part0236
    gPool2p54_pool54Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0239 : BasePool := (.leaf ⟨((2465, -2380, -4760), (-140,
    -5273, 2564), (-5320, -964, -2273)), 2, 6, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0240 : BasePool := (.leaf ⟨((-1255, -4492, 3556), (4340,
    1631, 3592), (-3740, 3400, 2975)), 2, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0241 : BasePool := (.node gPool2p54_pool54Part0239
    gPool2p54_pool54Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0242 : BasePool := (.node gPool2p54_pool54Part0238
    gPool2p54_pool54Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0243 : BasePool := (.leaf ⟨((-3425, 2776, -3868), (760,
    -4385, -3820), (-4700, -2732, 2201)), 2, 6,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0244 : BasePool := (.leaf ⟨((865, 5596, -1528), (-5540,
    1255, 1460), (1720, 1228, 5471)), 2, 6, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0245 : BasePool := (.node gPool2p54_pool54Part0243
    gPool2p54_pool54Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0246 : BasePool := (.leaf ⟨((2359, -3880, 3712), (4312,
    3785, 1216), (-3200, 2240, 4375)), 3, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0247 : BasePool := (.leaf ⟨((3367, 1820, 4444), (4580,
    415,
    -3640), (-1444, 5560, -1183)), 3, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0248 : BasePool := (.node gPool2p54_pool54Part0246
    gPool2p54_pool54Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0249 : BasePool := (.node gPool2p54_pool54Part0245
    gPool2p54_pool54Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0250 : BasePool := (.node gPool2p54_pool54Part0242
    gPool2p54_pool54Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0251 : BasePool := (.node gPool2p54_pool54Part0235
    gPool2p54_pool54Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0252 : BasePool := (.node gPool2p54_pool54Part0220
    gPool2p54_pool54Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0253 : BasePool := (.node gPool2p54_pool54Part0189
    gPool2p54_pool54Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0254 : BasePool := (.node gPool2p54_pool54Part0126
    gPool2p54_pool54Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0255 : BasePool := (.leaf ⟨((-5527, -1664, 1040), (1664,
    -2327,
    5120), (-1040, 5120, 2665)), 3, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0256 : BasePool := (.leaf ⟨((1207, 1424, 5560), (4624,
    -3607, -80),
    (3400, 4400, -1865)), 3, 4, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0257 : BasePool := (.node gPool2p54_pool54Part0255
    gPool2p54_pool54Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0258 : BasePool := (.leaf ⟨((535, 3728, -4496), (2320,
    -4279,
    -3272), (-5360, -1480, -1865)), 3, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0259 : BasePool := (.leaf ⟨((-935, 1292, 5644), (-3020,
    4769,
    -1592), (-4940, -3160, -95)), 3, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0260 : BasePool := (.node gPool2p54_pool54Part0258
    gPool2p54_pool54Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0261 : BasePool := (.node gPool2p54_pool54Part0257
    gPool2p54_pool54Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0262 : BasePool := (.leaf ⟨((-1865, 80, 5560),
    (-4400, -3607, -1424), (3400, -4624, 1207)), 3, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0263 : BasePool := (.leaf ⟨((-1601, 2480, -5068),
    (-1568, 4865, 2876), (5420, 2140, -665)), 4, 2, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0264 : BasePool := (.node gPool2p54_pool54Part0262
    gPool2p54_pool54Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0265 : BasePool := (.leaf ⟨((-985, -4340, 3820),
    (1484, -3935, -4088), (5588, 280, 1759)), 4, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0266 : BasePool := (.leaf ⟨((-1129, -560, 5728), (1328,
    -5705, -296), (5600, 1240, 1225)), 4, 2, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0267 : BasePool := (.node gPool2p54_pool54Part0265
    gPool2p54_pool54Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0268 : BasePool := (.node gPool2p54_pool54Part0264
    gPool2p54_pool54Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0269 : BasePool := (.node gPool2p54_pool54Part0261
    gPool2p54_pool54Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0270 : BasePool := (.leaf ⟨((-935, 3740,
    -4420), (-2756, -4225, -2992), (-5092, 1600, 2431)), 4, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0271 : BasePool := (.leaf ⟨((353, 1720, 5596),
    (-5800, 865, 100), (-796, -5540, 1753)), 4, 3, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0272 : BasePool := (.node gPool2p54_pool54Part0270
    gPool2p54_pool54Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0273 : BasePool := (.leaf ⟨((-2335, 40, 5380),
    (296, -5855, 172), (5372, 340, 2329)), 4, 3, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0274 : BasePool := (.leaf ⟨((-65, -2380, 5360), (3668,
    -4199, -1820), (4576, 3332, 1535)), 4, 4, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0275 : BasePool := (.node gPool2p54_pool54Part0273
    gPool2p54_pool54Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0276 : BasePool := (.node gPool2p54_pool54Part0272
    gPool2p54_pool54Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0277 : BasePool := (.leaf ⟨((703, 4496, -3700),
    (5504, 703, 1900), (1900, -3700, -4135)), 4, 4, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0278 : BasePool := (.leaf ⟨((415, -1480, 5660), (-1880,
    -5407, -1276), (5540, -1724, -857)), 4, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0279 : BasePool := (.node gPool2p54_pool54Part0277
    gPool2p54_pool54Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0280 : BasePool := (.leaf ⟨((-385, 4900, -3200), (3460,
    2777, 3836), (4720, -1636, -3073)), 4, 5, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0281 : BasePool := (.leaf ⟨((-2905, 916, -5012), (-4660,
    1855,
    3040), (2060, 5488, -191)), 4, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0282 : BasePool := (.node gPool2p54_pool54Part0280
    gPool2p54_pool54Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0283 : BasePool := (.node gPool2p54_pool54Part0279
    gPool2p54_pool54Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0284 : BasePool := (.node gPool2p54_pool54Part0276
    gPool2p54_pool54Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0285 : BasePool := (.node gPool2p54_pool54Part0269
    gPool2p54_pool54Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0286 : BasePool := (.leaf ⟨((1055,
    -392, -5756), (5560, 1631, 908), (1540, -5620, 665)), 4, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0287 : BasePool := (.leaf ⟨((985, -1180,
    5660), (-4540, -3713, 16), (3580, -4384, -1537)), 4, 5, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0288 : BasePool := (.node gPool2p54_pool54Part0286
    gPool2p54_pool54Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0289 : BasePool := (.leaf ⟨((425, -5576,
    1768), (760, -1705, -5560), (5800, 632, 599)), 4, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0290 : BasePool := (.leaf ⟨((-535, 5584, -1712),
    (-5840, -535, 80), (-80, 1712, 5609)), 4, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0291 : BasePool := (.node gPool2p54_pool54Part0289
    gPool2p54_pool54Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0292 : BasePool := (.node gPool2p54_pool54Part0288
    gPool2p54_pool54Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0293 : BasePool := (.leaf ⟨((1225, 296,
    -5728), (1240, 5705, 560), (5600, -1328, 1129)), 4, 6, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0294 : BasePool := (.leaf ⟨((5635, -230, -1610),
    (-1150, -4669, -3358), (-1150, 3542, -4531)), 1, 6, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0295 : BasePool := (.node gPool2p54_pool54Part0293
    gPool2p54_pool54Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0296 : BasePool := (.leaf ⟨((-95, 3560,
    -4660), (3160, -3895, -3040), (-4940, -2560, -1855)), 4, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0297 : BasePool := (.leaf ⟨((-1943, 3040,
    4624), (4000, -2615, 3400), (3824, 4280, -1207)), 1, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0298 : BasePool := (.node gPool2p54_pool54Part0296
    gPool2p54_pool54Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0299 : BasePool := (.node gPool2p54_pool54Part0295
    gPool2p54_pool54Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0300 : BasePool := (.node gPool2p54_pool54Part0292
    gPool2p54_pool54Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0301 : BasePool := (.leaf ⟨((-2665, 1040, 5120), (4624,
    3145, 1768), (-2432, 4840, -2249)), 1, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0302 : BasePool := (.leaf ⟨((2023, 2380, -4964), (-5420,
    -65, -2240), (-964, 5360, 2177)), 1, 3, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0303 : BasePool := (.node gPool2p54_pool54Part0301
    gPool2p54_pool54Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0304 : BasePool := (.leaf ⟨((-1985, 4960, -2420), (-1424,
    -2945, -4868), (-5332, -1060, 2201)), 1, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0305 : BasePool := (.leaf ⟨((-833, 544, -5780), (1456,
    -5633, -740), (-5620, -1540, 665)), 1, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0306 : BasePool := (.node gPool2p54_pool54Part0304
    gPool2p54_pool54Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0307 : BasePool := (.node gPool2p54_pool54Part0303
    gPool2p54_pool54Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0308 : BasePool := (.leaf ⟨((-1985, -1040, -5420),
    (-5120,
    2497, 1396), (2060, 5204, -1753)), 1, 5, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0309 : BasePool := (.leaf ⟨((-4825, -124, 3332), (-3260,
    -1055, -4760), (700, -5768, 799)), 1, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0310 : BasePool := (.node gPool2p54_pool54Part0308
    gPool2p54_pool54Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0311 : BasePool := (.leaf ⟨((-1063, 5684, -980), (5684,
    863,
    -1160), (-980, -1160, -5665)), 2, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0312 : BasePool := (.leaf ⟨((863, -4280, 3916), (-4120,
    2335, 3460), (-4084, -3260, -2663)), 4, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0313 : BasePool := (.node gPool2p54_pool54Part0311
    gPool2p54_pool54Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0314 : BasePool := (.node gPool2p54_pool54Part0310
    gPool2p54_pool54Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0315 : BasePool := (.node gPool2p54_pool54Part0307
    gPool2p54_pool54Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0316 : BasePool := (.node gPool2p54_pool54Part0300
    gPool2p54_pool54Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0317 : BasePool := (.node gPool2p54_pool54Part0285
    gPool2p54_pool54Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0318 : BasePool := (.leaf ⟨((-2327, 4736, -2560), (-4736,
    -3127, -1480),
    (-2560, 1480, 5065)), 4, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0319 : BasePool := (.leaf ⟨((-1151, -4132, -4000), (5380,
    -2215, 740),
    (-2032, -3524, 4225)), 4, 4, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0320 : BasePool := (.node gPool2p54_pool54Part0318
    gPool2p54_pool54Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0321 : BasePool := (.leaf ⟨((2431, -5308, 560), (-3740,
    -1255,
    4340), (-3808, -2156, -3905)), 4, 4, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0322 : BasePool := (.leaf ⟨((2665, -3904, -3472), (2240,
    4375,
    -3200), (4720, 128, 3479)), 4, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0323 : BasePool := (.node gPool2p54_pool54Part0321
    gPool2p54_pool54Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0324 : BasePool := (.node gPool2p54_pool54Part0320
    gPool2p54_pool54Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0325 : BasePool := (.leaf ⟨((-4681, 1880, -2992), (808,
    -4265, -3944), (-3440, -3560, 3145)), 1, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0326 : BasePool := (.leaf ⟨((-4505, -3740, 340), (-1460,
    1255, -5540), (3460, -4340, -1895)), 1, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0327 : BasePool := (.node gPool2p54_pool54Part0325
    gPool2p54_pool54Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0328 : BasePool := (.leaf ⟨((5815, -752, 136), (80,
    -439, -5848), (760, 5800, -425)), 1, 6, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0329 : BasePool := (.leaf ⟨((4865, 2800, -1700), (-320,
    -2623,
    -5236), (-3260, 4436, -2023)), 4, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0330 : BasePool := (.node gPool2p54_pool54Part0328
    gPool2p54_pool54Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0331 : BasePool := (.node gPool2p54_pool54Part0327
    gPool2p54_pool54Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0332 : BasePool := (.node gPool2p54_pool54Part0324
    gPool2p54_pool54Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0333 : BasePool := (.leaf ⟨((-985, 5780,
    140), (-5660, -935, -1220), (-1180, -340, 5735)), 1, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0334 : BasePool := (.leaf ⟨((-1369, -5380, 1892),
    (1508, 1535, 5456), (-5500, 1760, 1025)), 1, 3, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0335 : BasePool := (.node gPool2p54_pool54Part0333
    gPool2p54_pool54Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0336 : BasePool := (.leaf ⟨((-65, 5812, 784),
    (-5420, -359, 2212), (2240, -700, 5375)), 1, 6, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0337 : BasePool := (.leaf ⟨((863, 3080, -4916), (-4760,
    -2465, -2380), (-3316, 4340, 2137)), 2, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0338 : BasePool := (.node gPool2p54_pool54Part0336
    gPool2p54_pool54Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0339 : BasePool := (.node gPool2p54_pool54Part0335
    gPool2p54_pool54Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0340 : BasePool := (.leaf ⟨((3785, -40, 4480),
    (3880, -2903, -3304), (2240, 5096, -1847)), 2, 5, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0341 : BasePool := (.leaf ⟨((2329, -5380, 172),
    (-5372, -2335, -296), (340, -40, -5855)), 3, 2, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0342 : BasePool := (.node gPool2p54_pool54Part0340
    gPool2p54_pool54Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0343 : BasePool := (.leaf ⟨((-353, -5800, -796),
    (1720, -865, 5540), (-5596, 100, 1753)), 4, 3, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0344 : BasePool := (.leaf ⟨((2135, -4760, 2680), (-2200,
    -3383, -4256), (5000, 544, -3017)), 4, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0345 : BasePool := (.node gPool2p54_pool54Part0343
    gPool2p54_pool54Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0346 : BasePool := (.node gPool2p54_pool54Part0342
    gPool2p54_pool54Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0347 : BasePool := (.node gPool2p54_pool54Part0339
    gPool2p54_pool54Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0348 : BasePool := (.node gPool2p54_pool54Part0332
    gPool2p54_pool54Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0349 : BasePool := (.leaf ⟨((-5705, -1192, 656), (-1240,
    5719, -392), (-560, -520, -5815)), 4, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0350 : BasePool := (.leaf ⟨((-2849, -2840, -4268), (2968,
    -4895, 1276), (-4180, -1540, 3815)), 1, 3, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0351 : BasePool := (.node gPool2p54_pool54Part0349
    gPool2p54_pool54Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0352 : BasePool := (.leaf ⟨((-4735, 3440, 380), (-2816,
    -3455, -3812), (-2012, -3260, 4441)), 1, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0353 : BasePool := (.leaf ⟨((-5065, 2720, 1160), (352,
    2839,
    -5120), (-2936, -4352, -2615)), 1, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0354 : BasePool := (.node gPool2p54_pool54Part0352
    gPool2p54_pool54Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0355 : BasePool := (.node gPool2p54_pool54Part0351
    gPool2p54_pool54Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0356 : BasePool := (.leaf ⟨((4609, 2788, 2320), (-3460,
    4505, 1460), (-1088, -2516, 5185)), 1, 4,
    3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0357 : BasePool := (.leaf ⟨((-5567, -1844, 80), (-556,
    1433,
    -5660), (1760, -5380, -1535)), 2, 4, 12,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0358 : BasePool := (.node gPool2p54_pool54Part0356
    gPool2p54_pool54Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0359 : BasePool := (.leaf ⟨((3383, -2200, 4256), (-4760,
    -2135, 2680), (544, -5000, -3017)), 1, 3,
    18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0360 : BasePool := (.leaf ⟨((1193, -5000, -2824), (-1160,
    2615, -5120), (5624, 1600, -457)), 3, 3, 8,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0361 : BasePool := (.node gPool2p54_pool54Part0359
    gPool2p54_pool54Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0362 : BasePool := (.node gPool2p54_pool54Part0358
    gPool2p54_pool54Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0363 : BasePool := (.node gPool2p54_pool54Part0355
    gPool2p54_pool54Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0364 : BasePool := (.leaf ⟨((-935, -5660, -1220), (3196,
    -1535, 4672), (-4828, 80,
    3329)), 1, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0365 : BasePool := (.leaf ⟨((4327, 2380, 3164), (980,
    -5185,
    2560), (3836, -1360, -4223)),
    2, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0366 : BasePool := (.node gPool2p54_pool54Part0364
    gPool2p54_pool54Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0367 : BasePool := (.leaf ⟨((-2355, 2790, -4590), (3834,
    -2637, -3570), (-3762, -4434,
    -765)), 0, 4, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0368 : BasePool := (.leaf ⟨((2359, -3200, 4312), (3712,
    4375, 1216), (-3880, 2240, 3785)),
    1, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0369 : BasePool := (.node gPool2p54_pool54Part0367
    gPool2p54_pool54Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0370 : BasePool := (.node gPool2p54_pool54Part0366
    gPool2p54_pool54Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0371 : BasePool := (.leaf ⟨((-4385, 1900, 3400), (3820,
    3097, 3196), (-760, 4604,
    -3553)), 1, 5, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0372 : BasePool := (.leaf ⟨((-1985, 4960, 2420), (-1424,
    -2945, 4868), (5332, 1060,
    2201)), 2, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0373 : BasePool := (.node gPool2p54_pool54Part0371
    gPool2p54_pool54Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0374 : BasePool := (.leaf ⟨((-2593, -5176, 940), (5224,
    -2657, -220), (620, 740,
    5785)), 2, 4, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0375 : BasePool := (.leaf ⟨((4223, 220, -4064), (-3580,
    -2585, -3860), (-1936, 5260,
    -1727)), 4, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0376 : BasePool := (.node gPool2p54_pool54Part0374
    gPool2p54_pool54Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0377 : BasePool := (.node gPool2p54_pool54Part0373
    gPool2p54_pool54Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0378 : BasePool := (.node gPool2p54_pool54Part0370
    gPool2p54_pool54Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0379 : BasePool := (.node gPool2p54_pool54Part0363
    gPool2p54_pool54Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0380 : BasePool := (.node gPool2p54_pool54Part0348
    gPool2p54_pool54Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0381 : BasePool := (.node gPool2p54_pool54Part0317
    gPool2p54_pool54Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0382 : BasePool := (.leaf ⟨((-487, 5716,
    -1220), (-2284, -1313, -5240), (-5380, 40, 2335)), 4, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0383 : BasePool := (.leaf ⟨((4513, 2216, 3020),
    (584, -5087, 2860), (3700, -1900, -4135)), 4, 4, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0384 : BasePool := (.node gPool2p54_pool54Part0382
    gPool2p54_pool54Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0385 : BasePool := (.leaf ⟨((-3161, -1852,
    4580), (-4540, -1055, -3560), (1948, -5464, -865)), 4, 4, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0386 : BasePool := (.leaf ⟨((-665, 1540, 5620),
    (-5756, -1055, -392), (908, -5560, 1631)), 1, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0387 : BasePool := (.node gPool2p54_pool54Part0385
    gPool2p54_pool54Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0388 : BasePool := (.node gPool2p54_pool54Part0384
    gPool2p54_pool54Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0389 : BasePool := (.leaf ⟨((3785,
    -4480, -40), (-4352, -3689, 1360), (-1064, -848, -5705)), 1, 4, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0390 : BasePool := (.leaf ⟨((1111, 280,
    -5752), (-4648, -3415, -1064), (-3400, 4760, -425)), 2, 2, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0391 : BasePool := (.node gPool2p54_pool54Part0389
    gPool2p54_pool54Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0392 : BasePool := (.leaf ⟨((1985,
    4720, -2860), (3712, -3391, -3020), (-4084, -788, -4135)), 3, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0393 : BasePool := (.leaf ⟨((765, 4230,
    -3990), (5814, -627, 450), (-102, -4014, -4275)), 0, 4, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0394 : BasePool := (.node gPool2p54_pool54Part0392
    gPool2p54_pool54Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0395 : BasePool := (.node gPool2p54_pool54Part0391
    gPool2p54_pool54Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0396 : BasePool := (.node gPool2p54_pool54Part0388
    gPool2p54_pool54Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0397 : BasePool := (.leaf ⟨((1683, -1194, -5490), (5610,
    45,
    1710), (-306, -5742, 1155)), 0, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0398 : BasePool := (.leaf ⟨((4275,
    3978, -546), (3510, -3315, 3330), (1950, -2754, -4797)), 0, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0399 : BasePool := (.node gPool2p54_pool54Part0397
    gPool2p54_pool54Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0400 : BasePool := (.leaf ⟨((1683,
    1194, 5490), (-5610, 45, 1710), (306, -5742, 1155)), 0, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0401 : BasePool := (.leaf ⟨((2835, 3690,
    -3570), (-1638, 4515, 3366), (4866, -630, 3213)), 0, 2, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0402 : BasePool := (.node gPool2p54_pool54Part0400
    gPool2p54_pool54Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0403 : BasePool := (.node gPool2p54_pool54Part0399
    gPool2p54_pool54Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0404 : BasePool := (.leaf ⟨((-5209, -2212, 1540), (1820,
    -415, 5560), (-1988, 5416, 1055)), 2, 1, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0405 : BasePool := (.leaf ⟨((2975, 5000, -740), (5032,
    -2849, 980), (476, -1132, -5735)), 2, 1, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0406 : BasePool := (.node gPool2p54_pool54Part0404
    gPool2p54_pool54Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0407 : BasePool := (.leaf ⟨((-3295, -340, 4840), (-3244,
    4505, -1892), (-3608, -3740, -2719)), 2, 2, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0408 : BasePool := (.leaf ⟨((3295, 940, 4760), (4076,
    2585,
    -3332), (-2632, 5180, 799)), 2, 2, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0409 : BasePool := (.node gPool2p54_pool54Part0407
    gPool2p54_pool54Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0410 : BasePool := (.node gPool2p54_pool54Part0406
    gPool2p54_pool54Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0411 : BasePool := (.node gPool2p54_pool54Part0403
    gPool2p54_pool54Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0412 : BasePool := (.node gPool2p54_pool54Part0396
    gPool2p54_pool54Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0413 : BasePool := (.leaf ⟨((-3553, -3400, 3196), (760,
    -4385, -3820), (4604, -1900, 3097)), 2, 2,
    10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0414 : BasePool := (.leaf ⟨((-3937, -2140, 3784), (-3740,
    -935, -4420), (2216, -5380, -737)), 2, 2, 10,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0415 : BasePool := (.node gPool2p54_pool54Part0413
    gPool2p54_pool54Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0416 : BasePool := (.leaf ⟨((3895, 3160, -3040), (4184,
    -3895, 1312), (-1312, -3040, -4841)), 2, 2,
    13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0417 : BasePool := (.leaf ⟨((4063, 3880, -1684), (3400,
    -4385, -1900), (-2516, 340, -5287)), 2, 3, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0418 : BasePool := (.node gPool2p54_pool54Part0416
    gPool2p54_pool54Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0419 : BasePool := (.node gPool2p54_pool54Part0415
    gPool2p54_pool54Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0420 : BasePool := (.leaf ⟨((-3895, 3560, 2560), (-4328,
    -3671, -1480), (704, -2872, 5065)),
    2, 4, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0421 : BasePool := (.leaf ⟨((1367, -2056, 5320), (2744,
    5033, 1240), (-5000, 2200, 2135)), 2, 4, 7,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0422 : BasePool := (.node gPool2p54_pool54Part0420
    gPool2p54_pool54Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0423 : BasePool := (.leaf ⟨((2399, -2632, 4660), (1720,
    5215, 2060), (-5068, 524, 2905)), 2, 4, 9,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0424 : BasePool := (.leaf ⟨((-1753, -5596, 100), (796,
    -353,
    -5800), (5540, -1720, 865)), 2, 4, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0425 : BasePool := (.node gPool2p54_pool54Part0423
    gPool2p54_pool54Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0426 : BasePool := (.node gPool2p54_pool54Part0422
    gPool2p54_pool54Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0427 : BasePool := (.node gPool2p54_pool54Part0419
    gPool2p54_pool54Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0428 : BasePool := (.leaf ⟨((935, 2420, 5260), (1292,
    -5281,
    2200), (5644, 808, -1375)), 2,
    4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0429 : BasePool := (.leaf ⟨((425, 2600, -5240), (-1768,
    -4951, -2600), (-5576, 1768, 425)), 2, 4, 18,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0430 : BasePool := (.node gPool2p54_pool54Part0428
    gPool2p54_pool54Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0431 : BasePool := (.leaf ⟨((-745, 2144, -5408), (-4960,
    2615, 1720), (3040, 4792, 1481)), 2, 5, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0432 : BasePool := (.leaf ⟨((2135, -5320, 1240), (-5000,
    -1367, 2744), (-2200, -2056, -5033)), 2, 5, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0433 : BasePool := (.node gPool2p54_pool54Part0431
    gPool2p54_pool54Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0434 : BasePool := (.node gPool2p54_pool54Part0430
    gPool2p54_pool54Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0435 : BasePool := (.leaf ⟨((-3785, -4448, 536), (2720,
    -2839, -4352), (3560, -2560, 3895)),
    2, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0436 : BasePool := (.leaf ⟨((985, 4540, -3580), (1180,
    -3713, -4384), (-5660, 16, -1537)), 2, 5,
    13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0437 : BasePool := (.node gPool2p54_pool54Part0435
    gPool2p54_pool54Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0438 : BasePool := (.leaf ⟨((-5185, 1904, 1972), (2560,
    1855, 4940), (980, 5228, -2471)), 2, 5,
    15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0439 : BasePool := (.leaf ⟨((415, 4828, -3304), (-4580,
    2329, 2828), (3640, 2380, 3935)), 2, 6, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0440 : BasePool := (.node gPool2p54_pool54Part0438
    gPool2p54_pool54Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0441 : BasePool := (.node gPool2p54_pool54Part0437
    gPool2p54_pool54Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0442 : BasePool := (.node gPool2p54_pool54Part0434
    gPool2p54_pool54Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0443 : BasePool := (.node gPool2p54_pool54Part0427
    gPool2p54_pool54Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0444 : BasePool := (.node gPool2p54_pool54Part0412
    gPool2p54_pool54Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0445 : BasePool := (.leaf ⟨((4895, -1348, -2936), (3140,
    3239,
    3748), (760, -4700, 3425)), 2, 6, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0446 : BasePool := (.leaf ⟨((-4135, -700, -4100), (-1820,
    5503, 896),
    (3740, 1904, -4097)), 2, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0447 : BasePool := (.node gPool2p54_pool54Part0445
    gPool2p54_pool54Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0448 : BasePool := (.leaf ⟨((-2135, 2200, 5000), (-1240,
    5033,
    -2744), (-5320, -2056, -1367)), 2, 6, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0449 : BasePool := (.leaf ⟨((1985, -4084, 3712), (-2860,
    -4135,
    -3020), (4720, -788, -3391)), 2, 6, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0450 : BasePool := (.node gPool2p54_pool54Part0448
    gPool2p54_pool54Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0451 : BasePool := (.node gPool2p54_pool54Part0447
    gPool2p54_pool54Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0452 : BasePool := (.leaf ⟨((-935, 340, 5780),
    (-4940, 3007, -976), (-3020, -5024, -193)), 2, 6, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0453 : BasePool := (.leaf ⟨((-2585, 2356, -4708),
    (5260, 1375, -2200), (220, -5192, -2719)), 2, 6, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0454 : BasePool := (.node gPool2p54_pool54Part0452
    gPool2p54_pool54Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0455 : BasePool := (.leaf ⟨((-1375, 2200,
    -5260), (-808, 5281, 2420), (5644, 1292, -935)), 3, 1, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0456 : BasePool := (.leaf ⟨((-2665, -5120, 1040),
    (2432, -2249, -4840), (4624, -1768, 3145)), 3, 1, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0457 : BasePool := (.node gPool2p54_pool54Part0455
    gPool2p54_pool54Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0458 : BasePool := (.node gPool2p54_pool54Part0454
    gPool2p54_pool54Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0459 : BasePool := (.node gPool2p54_pool54Part0451
    gPool2p54_pool54Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0460 : BasePool := (.leaf ⟨((-3241, 3400, 3512), (4088,
    -425, 4184), (2680, 4760, -2135)), 3, 2, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0461 : BasePool := (.leaf ⟨((-3295, 340, -4840), (3244,
    4505, -1892), (3608, -3740, -2719)), 3, 3, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0462 : BasePool := (.node gPool2p54_pool54Part0460
    gPool2p54_pool54Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0463 : BasePool := (.leaf ⟨((1535, 3460, -4480), (4636,
    1895, 3052), (3248, -4340, -2239)), 3, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0464 : BasePool := (.leaf ⟨((-4265, -3640, 1720), (3976,
    -3415, 2632), (-632, 3080, 4951)), 3, 3, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0465 : BasePool := (.node gPool2p54_pool54Part0463
    gPool2p54_pool54Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0466 : BasePool := (.node gPool2p54_pool54Part0462
    gPool2p54_pool54Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0467 : BasePool := (.leaf ⟨((-3937, 520, 4316), (-2600,
    4385, -2900), (-3484, -3860, -2713)), 3, 3, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0468 : BasePool := (.leaf ⟨((2135, 5320, -1240), (5000,
    -1367, 2744), (2200, -2056, -5033)), 3, 5, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0469 : BasePool := (.node gPool2p54_pool54Part0467
    gPool2p54_pool54Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0470 : BasePool := (.leaf ⟨((-2335, 1468, -5176), (-1220,
    5351, 2068), (5240, 1900, -1825)), 3, 5, 14,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0471 : BasePool := (.leaf ⟨((415, 164, 5848), (-5540,
    1895,
    340), (-1880, -5548, 289)), 3, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0472 : BasePool := (.node gPool2p54_pool54Part0470
    gPool2p54_pool54Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0473 : BasePool := (.node gPool2p54_pool54Part0469
    gPool2p54_pool54Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0474 : BasePool := (.node gPool2p54_pool54Part0466
    gPool2p54_pool54Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0475 : BasePool := (.node gPool2p54_pool54Part0459
    gPool2p54_pool54Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0476 : BasePool := (.leaf ⟨((-865, -3560, 4580), (3400,
    -4063, -2516), (4700, 2284,
    2663)), 3, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0477 : BasePool := (.leaf ⟨((-1053, 4770, 3246), (2754,
    3315, -3978), (-5070, 810, -2835)),
    0, 2, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0478 : BasePool := (.node gPool2p54_pool54Part0476
    gPool2p54_pool54Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0479 : BasePool := (.leaf ⟨((-3607, -4624, -80), (-1424,
    1207, -5560), (4400, -3400,
    -1865)), 2, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0480 : BasePool := (.leaf ⟨((-679, -4828, -3260), (1700,
    2975, -4760), (5572, -1496,
    1055)), 2, 4, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0481 : BasePool := (.node gPool2p54_pool54Part0479
    gPool2p54_pool54Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0482 : BasePool := (.node gPool2p54_pool54Part0478
    gPool2p54_pool54Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0483 : BasePool := (.leaf ⟨((-5849, -340, 268), (-268,
    5695,
    1376), (-340,
    1360, -5695)), 3, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0484 : BasePool := (.leaf ⟨((-3679, 4120, -1972), (4328,
    2335, -3196), (-1460,
    -3460, -4505)), 3, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0485 : BasePool := (.node gPool2p54_pool54Part0483
    gPool2p54_pool54Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0486 : BasePool := (.leaf ⟨((-2177, -4964, 2240), (-964,
    -2023, -5420),
    (5360, -2380, -65)), 2, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0487 : BasePool := (.leaf ⟨((5695, -1360, 340), (-1040,
    -3145, 4840), (-940,
    -4760, -3295)), 3, 0, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0488 : BasePool := (.node gPool2p54_pool54Part0486
    gPool2p54_pool54Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0489 : BasePool := (.node gPool2p54_pool54Part0485
    gPool2p54_pool54Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0490 : BasePool := (.node gPool2p54_pool54Part0482
    gPool2p54_pool54Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0491 : BasePool := (.leaf ⟨((-5569, 1600, 908), (-1808,
    -4225, -3644), (-340, -3740, 4505)), 3, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0492 : BasePool := (.leaf ⟨((-1865, -3400, -4400), (5560,
    -1207, -1424), (-80, -4624, 3607)), 3, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0493 : BasePool := (.node gPool2p54_pool54Part0491
    gPool2p54_pool54Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0494 : BasePool := (.leaf ⟨((-5185, -1708, -2144),
    (2380, -5081, -1708), (-1360, -2380, 5185)), 2, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0495 : BasePool := (.leaf ⟨((-1855, -4660, 3040),
    (-4940, -95, -3160), (2560, -3560, -3895)), 2, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0496 : BasePool := (.node gPool2p54_pool54Part0494
    gPool2p54_pool54Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0497 : BasePool := (.node gPool2p54_pool54Part0493
    gPool2p54_pool54Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0498 : BasePool := (.leaf ⟨((3105,
    -1656, -4692), (-2760, -5175, 0), (-4140, 2208, -3519)), 0, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0499 : BasePool := (.leaf ⟨((3815, -2420,
    3740), (4180, 3647, -1904), (-1540, 3904, 4097)), 3, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0500 : BasePool := (.node gPool2p54_pool54Part0498
    gPool2p54_pool54Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0501 : BasePool := (.leaf ⟨((-1375, -2200,
    5260), (808, 5281, 2420), (-5644, 1292, -935)), 2, 4, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0502 : BasePool := (.leaf ⟨((-115, 2714, -5198),
    (4370, -3427, -1886), (-3910, -3910, -1955)), 2, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0503 : BasePool := (.node gPool2p54_pool54Part0501
    gPool2p54_pool54Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0504 : BasePool := (.node gPool2p54_pool54Part0500
    gPool2p54_pool54Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0505 : BasePool := (.node gPool2p54_pool54Part0497
    gPool2p54_pool54Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0506 : BasePool := (.node gPool2p54_pool54Part0490
    gPool2p54_pool54Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0507 : BasePool := (.node gPool2p54_pool54Part0475
    gPool2p54_pool54Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0508 : BasePool := (.node gPool2p54_pool54Part0444
    gPool2p54_pool54Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0509 : BasePool := (.node gPool2p54_pool54Part0381
    gPool2p54_pool54Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p54_pool54Part0510 : BasePool := (.node gPool2p54_pool54Part0254
    gPool2p54_pool54Part0509)

/-- Generated certificate root. -/
noncomputable def pool54 : BasePool := gPool2p54_pool54Part0510

theorem pool54_ok : poolValid 17 23 dirs17 dirs23 pool54 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
