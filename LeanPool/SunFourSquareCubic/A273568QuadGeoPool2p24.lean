/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p24 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool24` for the quad geo pool2p24 case. -/
noncomputable abbrev gPool2p24_pool24_part_0000 : BasePool := (.leaf ⟨((-5427, 2214, 210), (1530,
    3315, 4590), (1614, 4302, -3645)), 0, 1, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0001 : BasePool := (.leaf ⟨((3789, -2910, 3402), (-2370,
    -5085,
    -1710), (3798, -270, -4461)), 0, 2, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0002 : BasePool := (.node gPool2p24_pool24_part_0000
    gPool2p24_pool24_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0003 : BasePool := (.leaf ⟨((-2355, -4590, 2790), (-3762,
    -765, -4434), (3834, -3570, -2637)), 0, 3, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0004 : BasePool := (.leaf ⟨((4131, -3570, 2142), (210,
    -2835,
    -5130), (4158, 3690, -1869)), 0, 3, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0005 : BasePool := (.node gPool2p24_pool24_part_0003
    gPool2p24_pool24_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0006 : BasePool := (.node gPool2p24_pool24_part_0002
    gPool2p24_pool24_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0007 : BasePool := (.leaf ⟨((4639, -1148, -3400),
    (3460, 2905, 3740), (952, -4964, 2975)), 2, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0008 : BasePool := (.leaf ⟨((-5441, -1088, -1900), (-80,
    5185, -2740), (2188, -2516, -4825)), 2, 1, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0009 : BasePool := (.node gPool2p24_pool24_part_0007
    gPool2p24_pool24_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0010 : BasePool := (.leaf ⟨((-2465, 2380, 4760), (5068,
    -551, 2900), (1624, 5332, -1825)), 2, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0011 : BasePool := (.leaf ⟨((641, 5120, 2788), (-4912,
    1985,
    -2516), (-3140, -2060, 4505)), 2, 2, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0012 : BasePool := (.node gPool2p24_pool24_part_0010
    gPool2p24_pool24_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0013 : BasePool := (.node gPool2p24_pool24_part_0009
    gPool2p24_pool24_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0014 : BasePool := (.node gPool2p24_pool24_part_0006
    gPool2p24_pool24_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0015 : BasePool := (.leaf ⟨((4505, -3460,
    -1460), (-3196, -2335, -4328), (1972, 4120, -3679)), 2, 2, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0016 : BasePool := (.leaf ⟨((5287, 340, 2516),
    (-340, -5665, 1480), (2516, -1480, -5087)), 2, 2, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0017 : BasePool := (.node gPool2p24_pool24_part_0015
    gPool2p24_pool24_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0018 : BasePool := (.leaf ⟨((4279, -3272,
    -2320), (1480, -1865, 5360), (-3728, -4496, -535)), 2, 4, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0019 : BasePool := (.leaf ⟨((-415, -5540, 1880),
    (-164, 1895, 5548), (-5848, 340, -289)), 3, 2, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0020 : BasePool := (.node gPool2p24_pool24_part_0018
    gPool2p24_pool24_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0021 : BasePool := (.node gPool2p24_pool24_part_0017
    gPool2p24_pool24_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0022 : BasePool := (.leaf ⟨((-2839, 2560,
    4448), (-4352, -3895, -536), (2720, -3560, 3785)), 3, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0023 : BasePool := (.leaf ⟨((4097, -3440,
    -2404), (-2720, -4735, 2140), (-3196, -380, -4903)), 3, 2, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0024 : BasePool := (.node gPool2p24_pool24_part_0022
    gPool2p24_pool24_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0025 : BasePool := (.leaf ⟨((4841,
    -2720, -1888), (-1888, -5015, 2384), (-2720, -1360, -5015)), 3, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0026 : BasePool := (.leaf ⟨((193,
    3020, -5024), (-5780, 935, 340), (976, 4940, 3007)), 3, 3, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0027 : BasePool := (.node gPool2p24_pool24_part_0025
    gPool2p24_pool24_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0028 : BasePool := (.node gPool2p24_pool24_part_0024
    gPool2p24_pool24_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0029 : BasePool := (.node gPool2p24_pool24_part_0021
    gPool2p24_pool24_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0030 : BasePool := (.node gPool2p24_pool24_part_0014
    gPool2p24_pool24_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0031 : BasePool := (.leaf ⟨((289, -340, 5848), (-5548,
    -1895, 164), (1880, -5540, -415)), 3, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0032 : BasePool := (.leaf ⟨((1367, -5000, 2744), (-5320,
    -2135, -1240), (2056, -2200, -5033)), 3, 3, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0033 : BasePool := (.node gPool2p24_pool24_part_0031
    gPool2p24_pool24_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0034 : BasePool := (.leaf ⟨((3943, -124, -4340), (124,
    -5857, 280), (-4340, -280, -3935)), 3, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0035 : BasePool := (.leaf ⟨((-5449, 2032, -760), (80,
    -1865,
    -5560), (-2168, -5176, 1705)), 3, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0036 : BasePool := (.node gPool2p24_pool24_part_0034
    gPool2p24_pool24_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0037 : BasePool := (.node gPool2p24_pool24_part_0033
    gPool2p24_pool24_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0038 : BasePool := (.leaf ⟨((-2777, -4564, -2420), (5164,
    -2527, -1160), (-140, -2680, 5215)), 3,
    4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0039 : BasePool := (.leaf ⟨((-5015, -1360, -2720), (-80,
    5303, -2504), (3040, -2104, -4553)), 3, 6,
    10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0040 : BasePool := (.node gPool2p24_pool24_part_0038
    gPool2p24_pool24_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0041 : BasePool := (.leaf ⟨((2585, -5252, -364), (1820,
    511,
    5552), (-4940, -2560, 1855)), 3, 6,
    11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0042 : BasePool := (.leaf ⟨((-2465, -5068, 1624), (2380,
    551, 5332), (-4760, 2900, 1825)), 3, 6, 18,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0043 : BasePool := (.node gPool2p24_pool24_part_0041
    gPool2p24_pool24_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0044 : BasePool := (.node gPool2p24_pool24_part_0040
    gPool2p24_pool24_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0045 : BasePool := (.node gPool2p24_pool24_part_0037
    gPool2p24_pool24_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0046 : BasePool := (.leaf ⟨((-2401, 4132, 3400), (-1820,
    -4135, 3740), (5032, 476,
    2975)), 4, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0047 : BasePool := (.leaf ⟨((-4385, -760, -3820), (-2776,
    -3425, 3868), (-2732, 4700,
    2201)), 4, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0048 : BasePool := (.node gPool2p24_pool24_part_0046
    gPool2p24_pool24_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0049 : BasePool := (.leaf ⟨((-1865, 5360, -1480), (4496,
    535, -3728), (-3272, -2320,
    -4279)), 4, 3, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0050 : BasePool := (.leaf ⟨((4351, -2368, 3140), (80,
    4735,
    3460), (-3932, -2524, 3545)),
    4, 4, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0051 : BasePool := (.node gPool2p24_pool24_part_0049
    gPool2p24_pool24_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0052 : BasePool := (.node gPool2p24_pool24_part_0048
    gPool2p24_pool24_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0053 : BasePool := (.leaf ⟨((-5015, -1360, 2720), (2992,
    -3145, 3944), (544, 4760,
    3383)), 4, 3, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0054 : BasePool := (.leaf ⟨((4707, -2574, -2370), (-3330,
    -4515, -1710), (-1074, 2718,
    -5085)), 0, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0055 : BasePool := (.node gPool2p24_pool24_part_0053
    gPool2p24_pool24_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0056 : BasePool := (.leaf ⟨((5085, 2490, 1530), (-2922,
    4275, 2754), (54, -3150,
    4947)), 0, 2, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0057 : BasePool := (.leaf ⟨((4995, 1290, -2790), (1734,
    3213, 4590), (2538, -4734, 2355)),
    0, 4, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0058 : BasePool := (.node gPool2p24_pool24_part_0056
    gPool2p24_pool24_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0059 : BasePool := (.node gPool2p24_pool24_part_0055
    gPool2p24_pool24_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0060 : BasePool := (.node gPool2p24_pool24_part_0052
    gPool2p24_pool24_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0061 : BasePool := (.node gPool2p24_pool24_part_0045
    gPool2p24_pool24_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0062 : BasePool := (.node gPool2p24_pool24_part_0030
    gPool2p24_pool24_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0063 : BasePool := (.leaf ⟨((2019, 1458, -5310), (3042,
    4419, 2370), (4590, -3570, 765)), 0, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0064 : BasePool := (.leaf ⟨((5735, 1220, -140), (-1148,
    5089,
    -2680), (-436, 2648, 5215)), 2, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0065 : BasePool := (.node gPool2p24_pool24_part_0063
    gPool2p24_pool24_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0066 : BasePool := (.leaf ⟨((5479, 1580, 1372), (1972,
    -5185,
    -1904), (700, 2240, -5375)), 3, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0067 : BasePool := (.leaf ⟨((-5633, 740, 1456), (-1540,
    -665, -5620),
    (-544, -5780, 833)), 3, 2, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0068 : BasePool := (.node gPool2p24_pool24_part_0066
    gPool2p24_pool24_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0069 : BasePool := (.node gPool2p24_pool24_part_0065
    gPool2p24_pool24_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0070 : BasePool := (.leaf ⟨((4967, -2756, 1460), (-1244,
    767,
    5680), (-2860, -5120, 65)), 3, 4, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0071 : BasePool := (.leaf ⟨((2111, -4748, -2720), (-5420,
    -2215, -340),
    (-752, 2636, -5185)), 4, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0072 : BasePool := (.node gPool2p24_pool24_part_0070
    gPool2p24_pool24_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0073 : BasePool := (.leaf ⟨((4505, -3740, -340), (3196,
    4097, -2720),
    (1972, 1904, 5185)), 3, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0074 : BasePool := (.leaf ⟨((-2461, 5198, 1150), (-598,
    989,
    -5750), (-5290,
    -2530, 115)), 2, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0075 : BasePool := (.node gPool2p24_pool24_part_0073
    gPool2p24_pool24_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0076 : BasePool := (.node gPool2p24_pool24_part_0072
    gPool2p24_pool24_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0077 : BasePool := (.node gPool2p24_pool24_part_0069
    gPool2p24_pool24_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0078 : BasePool := (.leaf ⟨((385, -4720, -3460), (-5840,
    -535, 80), (-380, 3440, -4735)), 4, 0, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0079 : BasePool := (.leaf ⟨((3645, -4410, -1290), (210,
    -1485,
    5670), (-4590, -3570, -765)), 0, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0080 : BasePool := (.node gPool2p24_pool24_part_0078
    gPool2p24_pool24_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0081 : BasePool := (.leaf ⟨((-1485, 210, -5670), (-4410,
    3645, 1290), (3570, 4590, -765)), 0, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0082 : BasePool := (.leaf ⟨((2839, -4352, 2720), (4352,
    3689,
    1360), (-2720, 1360, 5015)), 2, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0083 : BasePool := (.node gPool2p24_pool24_part_0081
    gPool2p24_pool24_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0084 : BasePool := (.node gPool2p24_pool24_part_0080
    gPool2p24_pool24_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0085 : BasePool := (.leaf ⟨((-1055, 3140, 4840),
    (-1540, -4895, 2840), (5560, -760, 1705)), 3, 0, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0086 : BasePool := (.leaf ⟨((-2205, 3690, -3990), (5418,
    1155, -1926), (-426, -4410, -3843)), 0, 2, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0087 : BasePool := (.node gPool2p24_pool24_part_0085
    gPool2p24_pool24_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0088 : BasePool := (.leaf ⟨((4275, -3510, 1950),
    (-3978, -3315, 2754), (-546, -3330, -4797)), 0, 3, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0089 : BasePool := (.leaf ⟨((3789, 2910, -3402),
    (2370, -5085, -1710), (-3798, -270, -4461)), 0, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0090 : BasePool := (.node gPool2p24_pool24_part_0088
    gPool2p24_pool24_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0091 : BasePool := (.node gPool2p24_pool24_part_0087
    gPool2p24_pool24_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0092 : BasePool := (.node gPool2p24_pool24_part_0084
    gPool2p24_pool24_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0093 : BasePool := (.node gPool2p24_pool24_part_0077
    gPool2p24_pool24_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0094 : BasePool := (.leaf ⟨((-3315, -4770, 810), (-4590,
    3411, 1302), (-1530, 102, -5661)), 0, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0095 : BasePool := (.leaf ⟨((-1433, -1844, -5380), (556,
    -5567, 1760), (-5660, -80, 1535)), 2, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0096 : BasePool := (.node gPool2p24_pool24_part_0094
    gPool2p24_pool24_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0097 : BasePool := (.leaf ⟨((5185, 2608, -844), (2720,
    -5119, 892), (-340, -1180, -5735)), 2, 6, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0098 : BasePool := (.leaf ⟨((5185,
    2740, 80), (340, -473, -5836), (-2720, 5164, -577)), 2, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0099 : BasePool := (.node gPool2p24_pool24_part_0097
    gPool2p24_pool24_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0100 : BasePool := (.node gPool2p24_pool24_part_0096
    gPool2p24_pool24_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0101 : BasePool := (.leaf ⟨((4351, 3932, -80), (3140,
    -3545,
    -3460), (-2368, 2524, -4735)), 3, 4, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0102 : BasePool := (.leaf ⟨((-1705, 4840, 2840), (-2728,
    1879, -4840), (-4904, -2728, 1705)), 3, 4, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0103 : BasePool := (.node gPool2p24_pool24_part_0101
    gPool2p24_pool24_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0104 : BasePool := (.leaf ⟨((-3815, -4180, 1540), (4268,
    -2849, 2840), (-1276, 2968, 4895)), 3, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0105 : BasePool := (.leaf ⟨((-5119, 2608, 1180), (-2720,
    -5185, -340), (892, -844, 5735)), 4, 1, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0106 : BasePool := (.node gPool2p24_pool24_part_0104
    gPool2p24_pool24_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0107 : BasePool := (.node gPool2p24_pool24_part_0103
    gPool2p24_pool24_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0108 : BasePool := (.node gPool2p24_pool24_part_0100
    gPool2p24_pool24_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0109 : BasePool := (.leaf ⟨((3391, 788, -4720), (3020,
    4135,
    2860), (3712, -4084, 1985)), 4, 1, 8,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0110 : BasePool := (.leaf ⟨((3935, -1484, -4088), (4340,
    985, 3820), (-280, -5588, 1759)), 4, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0111 : BasePool := (.node gPool2p24_pool24_part_0109
    gPool2p24_pool24_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0112 : BasePool := (.leaf ⟨((-1225, 1240, 5600), (4760,
    -2975, 1700), (3200, 4900, -385)), 3, 0, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0113 : BasePool := (.leaf ⟨((-935, 5780, -340), (-5660,
    -985, -1180), (-1220, 140, 5735)), 4, 0, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0114 : BasePool := (.node gPool2p24_pool24_part_0112
    gPool2p24_pool24_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0115 : BasePool := (.node gPool2p24_pool24_part_0111
    gPool2p24_pool24_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0116 : BasePool := (.leaf ⟨((4897, 2860, 1496), (-2860,
    2585, 4420), (1496, -4420, 3553)), 2, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0117 : BasePool := (.leaf ⟨((-863, 4120, -4084), (4280,
    -2335, -3260), (-3916, -3460, -2663)), 2, 2, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0118 : BasePool := (.node gPool2p24_pool24_part_0116
    gPool2p24_pool24_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0119 : BasePool := (.leaf ⟨((1151, 2032, -5380), (4000,
    -4225, -740), (-4132, -3524, -2215)), 3, 4, 8,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0120 : BasePool := (.leaf ⟨((-115, 5290, -2530), (-1150,
    2461, 5198), (5750, 598, 989)), 3, 5, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0121 : BasePool := (.node gPool2p24_pool24_part_0119
    gPool2p24_pool24_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0122 : BasePool := (.node gPool2p24_pool24_part_0118
    gPool2p24_pool24_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0123 : BasePool := (.node gPool2p24_pool24_part_0115
    gPool2p24_pool24_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0124 : BasePool := (.node gPool2p24_pool24_part_0108
    gPool2p24_pool24_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0125 : BasePool := (.node gPool2p24_pool24_part_0093
    gPool2p24_pool24_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0126 : BasePool := (.node gPool2p24_pool24_part_0062
    gPool2p24_pool24_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0127 : BasePool := (.leaf ⟨((-3415, 4760, 280), (3080,
    2465,
    -4340),
    (-3640, -2380, -3935)), 2, 0, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0128 : BasePool := (.leaf ⟨((-1055, -3140, -4840), (1540,
    -4895, 2840),
    (-5560, -760, 1705)), 2, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0129 : BasePool := (.node gPool2p24_pool24_part_0127
    gPool2p24_pool24_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0130 : BasePool := (.leaf ⟨((-2465, 4760, 2380), (5320,
    2135, 1240),
    (140, 2680, -5215)), 3, 0, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0131 : BasePool := (.leaf ⟨((-985, 5780, -140), (-5660,
    -935, 1220), (1180,
    340, 5735)), 2, 0, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0132 : BasePool := (.node gPool2p24_pool24_part_0130
    gPool2p24_pool24_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0133 : BasePool := (.node gPool2p24_pool24_part_0129
    gPool2p24_pool24_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0134 : BasePool := (.leaf ⟨((-1985, -1040, 5420), (4720,
    2665, 2240),
    (-2860, 5120, -65)), 2, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0135 : BasePool := (.leaf ⟨((-1975, -4760, -2800), (4760,
    -2975, 1700),
    (-2800, -1700, 4865)), 3, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0136 : BasePool := (.node gPool2p24_pool24_part_0134
    gPool2p24_pool24_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0137 : BasePool := (.leaf ⟨((-3295, 4840, -340), (4760,
    3145,
    -1360), (-940, -1040, -5695)), 3, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0138 : BasePool := (.leaf ⟨((1255, 3740, 4340), (-1460,
    4505,
    -3460), (-5540, -340, 1895)), 4, 0, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0139 : BasePool := (.node gPool2p24_pool24_part_0137
    gPool2p24_pool24_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0140 : BasePool := (.node gPool2p24_pool24_part_0136
    gPool2p24_pool24_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0141 : BasePool := (.node gPool2p24_pool24_part_0133
    gPool2p24_pool24_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0142 : BasePool := (.leaf ⟨((-1025, 4400,
    -3740), (-4400, 1865, 3400), (3740, 3400, 2975)), 3, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0143 : BasePool := (.leaf ⟨((3145, 4760, 1360),
    (-3560, 1055, 4540), (3440, -3260, 3455)), 3, 0, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0144 : BasePool := (.node gPool2p24_pool24_part_0142
    gPool2p24_pool24_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0145 : BasePool := (.leaf ⟨((765, -3570, 4590),
    (-2370, -4419, -3042), (5310, -1458, -2019)), 0, 5, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0146 : BasePool := (.leaf ⟨((5085, -2790, -870),
    (1530, 4029, -3978), (2490, 3222, 4221)), 0, 5, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0147 : BasePool := (.node gPool2p24_pool24_part_0145
    gPool2p24_pool24_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0148 : BasePool := (.node gPool2p24_pool24_part_0144
    gPool2p24_pool24_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0149 : BasePool := (.leaf ⟨((-765, 5730,
    990), (3570, 1251, -4482), (-4590, 18, -3651)), 0, 5, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0150 : BasePool := (.leaf ⟨((723, 5814, -270),
    (5670, -765, -1290), (-1314, -102, -5715)), 0, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0151 : BasePool := (.node gPool2p24_pool24_part_0149
    gPool2p24_pool24_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0152 : BasePool := (.leaf ⟨((2355, 4590, 2790),
    (4734, -3213, 1290), (2538, 1734, -4995)), 0, 1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0153 : BasePool := (.leaf ⟨((-5043, 1530, 2574), (-2826,
    -765, -5082), (-990, -5610, 1395)), 0, 3, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0154 : BasePool := (.node gPool2p24_pool24_part_0152
    gPool2p24_pool24_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0155 : BasePool := (.node gPool2p24_pool24_part_0151
    gPool2p24_pool24_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0156 : BasePool := (.node gPool2p24_pool24_part_0148
    gPool2p24_pool24_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0157 : BasePool := (.node gPool2p24_pool24_part_0141
    gPool2p24_pool24_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0158 : BasePool := (.leaf ⟨((-1005, -3510, 4590), (-5562,
    -675, -1734), (1566, -4650, -3213)), 0, 3, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0159 : BasePool := (.leaf ⟨((-2925, -3990, 3150), (1302,
    2925, 4914), (-4914, 3150, -573)), 0, 3, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0160 : BasePool := (.node gPool2p24_pool24_part_0158
    gPool2p24_pool24_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0161 : BasePool := (.leaf ⟨((1965, -5490, 630), (-18,
    -675,
    -5826), (5526, 1950, -243)), 0, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0162 : BasePool := (.leaf ⟨((-1485,
    -3570, -4410), (3234, 3213, -3690), (4662, -3366, 1155)), 0, 4, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0163 : BasePool := (.node gPool2p24_pool24_part_0161
    gPool2p24_pool24_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0164 : BasePool := (.node gPool2p24_pool24_part_0160
    gPool2p24_pool24_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0165 : BasePool := (.leaf ⟨((-333, -5406, -2250), (-5730,
    765, -990), (1206, 2142, -5325)), 0, 4, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0166 : BasePool := (.leaf ⟨((4125, -4050, -990), (-3906,
    -3267, -2910), (1458, 2706, -4995)), 0, 4, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0167 : BasePool := (.node gPool2p24_pool24_part_0165
    gPool2p24_pool24_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0168 : BasePool := (.leaf ⟨((-5085, 2754, -978), (270,
    2397,
    5346), (2910, 4590, -2205)), 0, 5, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0169 : BasePool := (.leaf ⟨((2925, -5082, -126), (-3990,
    -2205, -3690), (3150, 1926, -4557)), 0, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0170 : BasePool := (.node gPool2p24_pool24_part_0168
    gPool2p24_pool24_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0171 : BasePool := (.node gPool2p24_pool24_part_0167
    gPool2p24_pool24_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0172 : BasePool := (.node gPool2p24_pool24_part_0164
    gPool2p24_pool24_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0173 : BasePool := (.leaf ⟨((4515, -1710, -3330), (-1710,
    3699, -4218), (3330, 4218, 2349)), 0, 5,
    14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0174 : BasePool := (.leaf ⟨((2925, 5082, 126), (3990,
    -2205,
    -3690), (-3150, 1926, -4557)), 0, 5, 14,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0175 : BasePool := (.node gPool2p24_pool24_part_0173
    gPool2p24_pool24_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0176 : BasePool := (.leaf ⟨((4275, -2754, 2922), (-3150,
    -4947, -54), (2490, -1530, -5085)), 0, 6,
    3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0177 : BasePool := (.leaf ⟨((765, 3570, 4590), (-5730,
    1251,
    -18), (-990, -4482, 3651)), 0, 6, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0178 : BasePool := (.node gPool2p24_pool24_part_0176
    gPool2p24_pool24_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0179 : BasePool := (.node gPool2p24_pool24_part_0175
    gPool2p24_pool24_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0180 : BasePool := (.leaf ⟨((-919, -2992, 4960), (-80,
    -5015, -3040), (5792, -544, 745)), 2, 1, 3,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0181 : BasePool := (.leaf ⟨((-1825, 4760, -2900), (-1624,
    2465, 5068), (5332, 2380, 551)), 2, 2, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0182 : BasePool := (.node gPool2p24_pool24_part_0180
    gPool2p24_pool24_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0183 : BasePool := (.leaf ⟨((-3713, 4540, -16), (1180,
    985,
    5660), (4384, 3580, -1537)), 2, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0184 : BasePool := (.leaf ⟨((2201, -1060, 5332), (4868,
    2945, -1424), (-2420, 4960, 1985)), 2, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0185 : BasePool := (.node gPool2p24_pool24_part_0183
    gPool2p24_pool24_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0186 : BasePool := (.node gPool2p24_pool24_part_0182
    gPool2p24_pool24_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0187 : BasePool := (.node gPool2p24_pool24_part_0179
    gPool2p24_pool24_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0188 : BasePool := (.node gPool2p24_pool24_part_0172
    gPool2p24_pool24_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0189 : BasePool := (.node gPool2p24_pool24_part_0157
    gPool2p24_pool24_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0190 : BasePool := (.leaf ⟨((-2465, -4760, -2380), (1624,
    1825, -5332), (5068,
    -2900, 551)), 2, 3, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0191 : BasePool := (.leaf ⟨((-1537, 5660, 16), (3580,
    985,
    -4540), (-4384, -1180,
    -3713)), 2, 3, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0192 : BasePool := (.node gPool2p24_pool24_part_0190
    gPool2p24_pool24_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0193 : BasePool := (.leaf ⟨((2497, 5260, 704), (-340,
    935,
    -5780), (-5296, 2420,
    703)), 2, 3, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0194 : BasePool := (.leaf ⟨((-415, 5540, -1880), (164,
    1895,
    5548), (5848, 340, -289)), 2,
    3, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0195 : BasePool := (.node gPool2p24_pool24_part_0193
    gPool2p24_pool24_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0196 : BasePool := (.node gPool2p24_pool24_part_0192
    gPool2p24_pool24_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0197 : BasePool := (.leaf ⟨((2975, 4760, -1700), (-1496,
    -1055, -5572), (-4828, 3260,
    679)), 2, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0198 : BasePool := (.leaf ⟨((-4183, 3944, -1160), (3944,
    3383, -2720), (-1160, -2720,
    -5065)), 2, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0199 : BasePool := (.node gPool2p24_pool24_part_0197
    gPool2p24_pool24_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0200 : BasePool := (.leaf ⟨((-3145, 3560, -3440), (-1768,
    2999, 4720), (4624,
    3568, -535)), 2, 4, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0201 : BasePool := (.leaf ⟨((3935, -3640, 2380), (3640,
    4513, 884), (-2380, 884,
    5287)), 2, 5, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0202 : BasePool := (.node gPool2p24_pool24_part_0200
    gPool2p24_pool24_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0203 : BasePool := (.node gPool2p24_pool24_part_0199
    gPool2p24_pool24_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0204 : BasePool := (.node gPool2p24_pool24_part_0196
    gPool2p24_pool24_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0205 : BasePool := (.leaf ⟨((-2665, 2432, 4624), (-5120,
    -2249,
    -1768), (1040, -4840, 3145)), 2, 6, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0206 : BasePool := (.leaf ⟨((935, -3196, 4828), (2140,
    4735,
    2720),
    (-5380, 1328, 1921)), 2, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0207 : BasePool := (.node gPool2p24_pool24_part_0205
    gPool2p24_pool24_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0208 : BasePool := (.leaf ⟨((2975, -4760, 1700), (1496,
    -1055,
    -5572), (4828, 3260, 679)), 3, 2, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0209 : BasePool := (.leaf ⟨((-2401, 3400, -4132), (5032,
    2975, -476),
    (1820, -3740, -4135)), 3, 3, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0210 : BasePool := (.node gPool2p24_pool24_part_0208
    gPool2p24_pool24_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0211 : BasePool := (.node gPool2p24_pool24_part_0207
    gPool2p24_pool24_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0212 : BasePool := (.leaf ⟨((4895, -3140, -760), (3196,
    4505, 1972), (-472, -2060, 5471)), 3, 3, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0213 : BasePool := (.leaf ⟨((3329, 4828, 80), (1220,
    -935,
    5660),
    (4672, -3196, -1535)), 3, 4, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0214 : BasePool := (.node gPool2p24_pool24_part_0212
    gPool2p24_pool24_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0215 : BasePool := (.leaf ⟨((4249, 3668, -1700), (940,
    -3295,
    -4760), (-3932, 3176, -2975)), 3, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0216 : BasePool := (.leaf ⟨((4375, 3200, -2240), (128,
    -3479,
    -4720), (-3904, 3472, -2665)), 3, 4, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0217 : BasePool := (.node gPool2p24_pool24_part_0215
    gPool2p24_pool24_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0218 : BasePool := (.node gPool2p24_pool24_part_0214
    gPool2p24_pool24_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0219 : BasePool := (.node gPool2p24_pool24_part_0211
    gPool2p24_pool24_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0220 : BasePool := (.node gPool2p24_pool24_part_0204
    gPool2p24_pool24_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0221 : BasePool := (.leaf ⟨((-2585,
    3860, 3580), (-5260, -1727, -1936), (-220, -4064, 4223)), 3, 5, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0222 : BasePool := (.leaf ⟨((1825, -5548,
    -536), (1900, 89, 5548), (-5240, -1900, 1825)), 3, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0223 : BasePool := (.node gPool2p24_pool24_part_0221
    gPool2p24_pool24_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0224 : BasePool := (.leaf ⟨((3689, 1360,
    -4352), (3248, 3145, 3736), (3200, -4760, 1225)), 4, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0225 : BasePool := (.leaf ⟨((675, -3510, 4650),
    (1950, -4275, -3510), (5490, 1950, 675)), 0, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0226 : BasePool := (.node gPool2p24_pool24_part_0224
    gPool2p24_pool24_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0227 : BasePool := (.node gPool2p24_pool24_part_0223
    gPool2p24_pool24_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0228 : BasePool := (.leaf ⟨((-2355, 4590,
    -2790), (810, 3315, 4770), (5310, 1530, -1965)), 0, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0229 : BasePool := (.leaf ⟨((-1985, 1040, -5420),
    (-4720, 2665, 2240), (2860, 5120, -65)), 3, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0230 : BasePool := (.node gPool2p24_pool24_part_0228
    gPool2p24_pool24_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0231 : BasePool := (.leaf ⟨((-1485, 1386, 5502),
    (-5670, -573, -1386), (210, -5670, 1485)), 0, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0232 : BasePool := (.leaf ⟨((-4057, -2860, 3124),
    (2420, 1985, 4960), (-3476, 4720, -193)), 2, 2, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0233 : BasePool := (.node gPool2p24_pool24_part_0231
    gPool2p24_pool24_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0234 : BasePool := (.node gPool2p24_pool24_part_0230
    gPool2p24_pool24_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0235 : BasePool := (.node gPool2p24_pool24_part_0227
    gPool2p24_pool24_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0236 : BasePool := (.leaf ⟨((-935, -1220, 5660), (-4420,
    -3553, -1496), (3740, -4504, -353)), 2, 6, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0237 : BasePool := (.leaf ⟨((-3455, -1360, 4540), (-4672,
    1921, -2980), (-796, -5372, -2215)), 3, 4, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0238 : BasePool := (.node gPool2p24_pool24_part_0236
    gPool2p24_pool24_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0239 : BasePool := (.leaf ⟨((4415, -2720, -2740), (-3728,
    -1921, -4100), (1004, 4828, -3175)), 3, 4, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0240 : BasePool := (.leaf ⟨((-4841, -1312, 3040), (-3040,
    3895, -3160), (-1312, -4184, -3895)), 3, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0241 : BasePool := (.node gPool2p24_pool24_part_0239
    gPool2p24_pool24_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0242 : BasePool := (.node gPool2p24_pool24_part_0238
    gPool2p24_pool24_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0243 : BasePool := (.leaf ⟨((857, 1276, -5660), (1724,
    5407,
    1480), (5540, -1880, 415)), 4, 1, 8,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0244 : BasePool := (.leaf ⟨((765, -5670, 1290), (-5814,
    -723, 270), (-102, -1314, -5715)), 0, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0245 : BasePool := (.node gPool2p24_pool24_part_0243
    gPool2p24_pool24_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0246 : BasePool := (.leaf ⟨((3007, -5024, -340), (-976,
    -193, -5780), (4940, 3020, -935)), 2, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0247 : BasePool := (.leaf ⟨((3295, -4076, -2632), (940,
    -2585, 5180), (-4760, -3332, -799)), 2, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0248 : BasePool := (.node gPool2p24_pool24_part_0246
    gPool2p24_pool24_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0249 : BasePool := (.node gPool2p24_pool24_part_0245
    gPool2p24_pool24_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0250 : BasePool := (.node gPool2p24_pool24_part_0242
    gPool2p24_pool24_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0251 : BasePool := (.node gPool2p24_pool24_part_0235
    gPool2p24_pool24_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0252 : BasePool := (.node gPool2p24_pool24_part_0220
    gPool2p24_pool24_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0253 : BasePool := (.node gPool2p24_pool24_part_0189
    gPool2p24_pool24_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0254 : BasePool := (.node gPool2p24_pool24_part_0126
    gPool2p24_pool24_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0255 : BasePool := (.leaf ⟨((-2329, -3140, -4372),
    (-5372,
    1055,
    2104), (-340, 4840, -3295)), 3, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0256 : BasePool := (.leaf ⟨((-115, -5290, 2530), (1150,
    2461, 5198),
    (-5750, 598, 989)), 2, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0257 : BasePool := (.node gPool2p24_pool24_part_0255
    gPool2p24_pool24_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0258 : BasePool := (.leaf ⟨((-5635, -1426, -782), (230,
    2093, -5474),
    (1610, -5290, -1955)), 2, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0259 : BasePool := (.leaf ⟨((3315, 810, -4770), (4590,
    -2355, 2790), (-1530,
    -5310, -1965)), 0, 0, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0260 : BasePool := (.node gPool2p24_pool24_part_0258
    gPool2p24_pool24_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0261 : BasePool := (.node gPool2p24_pool24_part_0257
    gPool2p24_pool24_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0262 : BasePool := (.leaf ⟨((1053, -5070, 2754), (3246,
    2835,
    3978), (-4770, 810, 3315)), 0, 2, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0263 : BasePool := (.leaf ⟨((-4505, -3740, -340), (-2060,
    2905, -4660),
    (3140, -3460, -3545)), 2, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0264 : BasePool := (.node gPool2p24_pool24_part_0262
    gPool2p24_pool24_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0265 : BasePool := (.leaf ⟨((4125, 4050, 990), (3906,
    -3267,
    -2910),
    (-1458, 2706, -4995)), 0, 1, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0266 : BasePool := (.leaf ⟨((5043, -990, -2826), (-2574,
    1395, -5082),
    (1530, 5610, 765)), 0, 2, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0267 : BasePool := (.node gPool2p24_pool24_part_0265
    gPool2p24_pool24_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0268 : BasePool := (.node gPool2p24_pool24_part_0264
    gPool2p24_pool24_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0269 : BasePool := (.node gPool2p24_pool24_part_0261
    gPool2p24_pool24_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0270 : BasePool := (.leaf ⟨((-4131, -3570, 2142),
    (-3570, 1485, -4410), (2142, -4410, -3219)), 0, 2, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0271 : BasePool := (.leaf ⟨((1629, -3990, 3978),
    (-5610, -765, 1530), (-522, -4230, -4029)), 0, 3, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0272 : BasePool := (.node gPool2p24_pool24_part_0270
    gPool2p24_pool24_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0273 : BasePool := (.leaf ⟨((723, -5814, 270),
    (-5670, -765, -1290), (1314, -102, -5715)), 0, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0274 : BasePool := (.leaf ⟨((-675, -1734, -5562),
    (4650, 3213, -1566), (3510, -4590, 1005)), 0, 5, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0275 : BasePool := (.node gPool2p24_pool24_part_0273
    gPool2p24_pool24_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0276 : BasePool := (.node gPool2p24_pool24_part_0272
    gPool2p24_pool24_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0277 : BasePool := (.leaf ⟨((-765,
    -2646, -5178), (-1530, -4947, 2754), (-5610, 1710, -45)), 0, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0278 : BasePool := (.leaf ⟨((-5015,
    -2720, -1360), (-1888, 4841, -2720), (2384, -1888, -5015)), 2, 1, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0279 : BasePool := (.node gPool2p24_pool24_part_0277
    gPool2p24_pool24_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0280 : BasePool := (.leaf ⟨((-2839, -2560, -4448), (4352,
    -3895, -536), (-2720, -3560, 3785)), 2, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0281 : BasePool := (.leaf ⟨((439, 5848, 80), (5800, -425,
    -760), (-752, 136, -5815)), 2, 4, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0282 : BasePool := (.node gPool2p24_pool24_part_0280
    gPool2p24_pool24_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0283 : BasePool := (.node gPool2p24_pool24_part_0279
    gPool2p24_pool24_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0284 : BasePool := (.node gPool2p24_pool24_part_0276
    gPool2p24_pool24_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0285 : BasePool := (.node gPool2p24_pool24_part_0269
    gPool2p24_pool24_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0286 : BasePool := (.leaf ⟨((1705, -3992, 3944), (2840,
    4169, 2992), (-4840, 1040, 3145)), 2, 5, 4,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0287 : BasePool := (.leaf ⟨((935, -1516, -5588), (340,
    5665,
    -1480), (5780, -88, 991)), 2, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0288 : BasePool := (.node gPool2p24_pool24_part_0286
    gPool2p24_pool24_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0289 : BasePool := (.leaf ⟨((2975, -4216, 2788), (1240,
    3745, 4340), (-4900, -1612, 2791)), 2, 6, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0290 : BasePool := (.leaf ⟨((935, 1516, 5588), (-340,
    5665,
    -1480), (-5780, -88, 991)), 3, 5, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0291 : BasePool := (.node gPool2p24_pool24_part_0289
    gPool2p24_pool24_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0292 : BasePool := (.node gPool2p24_pool24_part_0288
    gPool2p24_pool24_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0293 : BasePool := (.leaf ⟨((-2665, -2432, -4624), (5120,
    -2249, -1768), (-1040, -4840, 3145)), 3, 6, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0294 : BasePool := (.leaf ⟨((-5695, -1292, -544), (-940,
    1831, 5492), (-1040, 5420, -1985)), 3, 6, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0295 : BasePool := (.node gPool2p24_pool24_part_0293
    gPool2p24_pool24_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0296 : BasePool := (.leaf ⟨((-765, 3570, -4590), (5610,
    -765, -1530), (-1530, -4590, -3315)), 0, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0297 : BasePool := (.leaf ⟨((-1955, 5198, -1886), (-3910,
    115, 4370), (3910, 2714, 3427)), 3, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0298 : BasePool := (.node gPool2p24_pool24_part_0296
    gPool2p24_pool24_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0299 : BasePool := (.node gPool2p24_pool24_part_0295
    gPool2p24_pool24_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0300 : BasePool := (.node gPool2p24_pool24_part_0292
    gPool2p24_pool24_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0301 : BasePool := (.leaf ⟨((-115, 1150, 5750), (-3910,
    -4301, 782), (4370, -3818, 851)), 3,
    5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0302 : BasePool := (.leaf ⟨((-851, -782, 5750), (-3818,
    -4301, -1150), (4370, -3910, 115)), 2, 4, 2,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0303 : BasePool := (.node gPool2p24_pool24_part_0301
    gPool2p24_pool24_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0304 : BasePool := (.leaf ⟨((-3415, -4760, -280), (-3080,
    2465, -4340), (3640, -2380, -3935)), 3, 0,
    2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0305 : BasePool := (.leaf ⟨((-665, -4060, 4180), (-5620,
    -665, -1540), (1540, -4180, -3815)), 3, 0, 15,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0306 : BasePool := (.node gPool2p24_pool24_part_0304
    gPool2p24_pool24_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0307 : BasePool := (.node gPool2p24_pool24_part_0303
    gPool2p24_pool24_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0308 : BasePool := (.leaf ⟨((-665, 4060, -4180), (5620,
    -665, -1540), (-1540, -4180,
    -3815)), 2, 0, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0309 : BasePool := (.leaf ⟨((-765, 3990, -4230), (-5610,
    -1629, -522), (-1530, 3978,
    4029)), 0, 5, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0310 : BasePool := (.node gPool2p24_pool24_part_0308
    gPool2p24_pool24_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0311 : BasePool := (.leaf ⟨((-2215, 340, 5420), (-5380,
    -935, -2140), (740, -5780,
    665)), 3, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0312 : BasePool := (.leaf ⟨((765, -5406, 2142), (2370,
    -1683, -5094), (5310, 1530, 1965)),
    0, 5, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0313 : BasePool := (.node gPool2p24_pool24_part_0311
    gPool2p24_pool24_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0314 : BasePool := (.node gPool2p24_pool24_part_0310
    gPool2p24_pool24_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0315 : BasePool := (.node gPool2p24_pool24_part_0307
    gPool2p24_pool24_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0316 : BasePool := (.node gPool2p24_pool24_part_0300
    gPool2p24_pool24_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0317 : BasePool := (.node gPool2p24_pool24_part_0285
    gPool2p24_pool24_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0318 : BasePool := (.leaf ⟨((-3645, 4302, -1614), (-4590,
    -3315, 1530), (210, 2214, 5427)), 0, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0319 : BasePool := (.leaf ⟨((2355, 3762, -3834), (-4590,
    -765,
    -3570), (-2790, 4434, 2637)), 0, 5, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0320 : BasePool := (.node gPool2p24_pool24_part_0318
    gPool2p24_pool24_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0321 : BasePool := (.leaf ⟨((-4865, 3268, 224), (2980,
    4249,
    2732), (1360, 2380, -5185)), 2, 5, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0322 : BasePool := (.leaf ⟨((3007, -340, -5024), (-4940,
    935, -3020),
    (976, 5780, 193)), 3, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0323 : BasePool := (.node gPool2p24_pool24_part_0321
    gPool2p24_pool24_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0324 : BasePool := (.node gPool2p24_pool24_part_0320
    gPool2p24_pool24_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0325 : BasePool := (.leaf ⟨((4415, 2380, -3040), (-532,
    -4199,
    -4060), (-3824, 3332, -2945)), 3, 4, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0326 : BasePool := (.leaf ⟨((-5593, -476, 1700), (-1724,
    257,
    -5600), (380, -5840, -385)), 3, 4, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0327 : BasePool := (.node gPool2p24_pool24_part_0325
    gPool2p24_pool24_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0328 : BasePool := (.leaf ⟨((2839, 4352, -2720), (-4352,
    3689, 1360), (2720, 1360, 5015)), 3, 1, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0329 : BasePool := (.leaf ⟨((-5215, 2420, -1160), (2060,
    1985,
    -5120), (-1720, -4960, -2615)), 2, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0330 : BasePool := (.node gPool2p24_pool24_part_0328
    gPool2p24_pool24_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0331 : BasePool := (.node gPool2p24_pool24_part_0327
    gPool2p24_pool24_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0332 : BasePool := (.node gPool2p24_pool24_part_0324
    gPool2p24_pool24_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0333 : BasePool := (.leaf ⟨((-935, 3740,
    -4420), (-2420, 3815, 3740), (5260, 2420, 935)), 4, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0334 : BasePool := (.leaf ⟨((535, -2320, 5360),
    (-1360, 5185, 2380), (-5680, -1460, -65)), 4, 0, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0335 : BasePool := (.node gPool2p24_pool24_part_0333
    gPool2p24_pool24_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0336 : BasePool := (.leaf ⟨((-45, -5610,
    -1710), (1194, -1683, 5490), (-5742, -306, 1155)), 0, 1, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0337 : BasePool := (.leaf ⟨((-1225, -1240,
    -5600), (-4760, -2975, 1700), (-3200, 4900, -385)), 2, 0, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0338 : BasePool := (.node gPool2p24_pool24_part_0336
    gPool2p24_pool24_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0339 : BasePool := (.node gPool2p24_pool24_part_0335
    gPool2p24_pool24_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0340 : BasePool := (.leaf ⟨((1255, 1460, 5540), (3740,
    -4505, 340), (4340, 3460, -1895)), 4, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0341 : BasePool := (.leaf ⟨((2905,
    2060, -4660), (3740, -4505, 340), (-3460, -3140, -3545)), 4, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0342 : BasePool := (.node gPool2p24_pool24_part_0340
    gPool2p24_pool24_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0343 : BasePool := (.leaf ⟨((1395, 5610, -990), (3894,
    -1683, -4050), (-4158, 306, -4125)), 0, 1, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0344 : BasePool := (.leaf ⟨((-1341, -4638, 3330), (-3138,
    -2259, -4410), (4770, -2790, -1965)), 0, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0345 : BasePool := (.node gPool2p24_pool24_part_0343
    gPool2p24_pool24_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0346 : BasePool := (.node gPool2p24_pool24_part_0342
    gPool2p24_pool24_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0347 : BasePool := (.node gPool2p24_pool24_part_0339
    gPool2p24_pool24_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0348 : BasePool := (.node gPool2p24_pool24_part_0332
    gPool2p24_pool24_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0349 : BasePool := (.leaf ⟨((-2403, 2646, -4650), (-2250,
    4125, 3510), (4854, 3222,
    -675)), 0, 1, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0350 : BasePool := (.leaf ⟨((1683, 1194, -5490), (-5610,
    45,
    -1710), (-306, 5742, 1155)),
    0, 1, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0351 : BasePool := (.node gPool2p24_pool24_part_0349
    gPool2p24_pool24_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0352 : BasePool := (.leaf ⟨((4029, 522, -4230), (-3978,
    -1629, -3990), (-1530, 5610,
    -765)), 0, 1, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0353 : BasePool := (.leaf ⟨((-1005, 3510, -4590), (5562,
    -675, -1734), (-1566, -4650,
    -3213)), 0, 2, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0354 : BasePool := (.node gPool2p24_pool24_part_0352
    gPool2p24_pool24_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0355 : BasePool := (.node gPool2p24_pool24_part_0351
    gPool2p24_pool24_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0356 : BasePool := (.leaf ⟨((-573, 5670, 1386), (-1386,
    -1485, 5502),
    (5670, 210, 1485)), 0, 2, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0357 : BasePool := (.leaf ⟨((-3213, -3570, 3366), (4866,
    -2835, 1638), (630,
    3690, 4515)), 0, 2, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0358 : BasePool := (.node gPool2p24_pool24_part_0356
    gPool2p24_pool24_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0359 : BasePool := (.leaf ⟨((627, 450, 5814), (4014,
    -4275,
    -102), (4230,
    3990, -765)), 0, 3, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0360 : BasePool := (.leaf ⟨((1395, -5610, 990), (-3894,
    -1683, -4050), (4158, 306,
    -4125)), 0, 4, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0361 : BasePool := (.node gPool2p24_pool24_part_0359
    gPool2p24_pool24_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0362 : BasePool := (.node gPool2p24_pool24_part_0358
    gPool2p24_pool24_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0363 : BasePool := (.node gPool2p24_pool24_part_0355
    gPool2p24_pool24_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0364 : BasePool := (.leaf ⟨((4275, -1950, 3510), (-3666,
    -3987,
    2250), (1638, -3834, -4125)), 0, 4, 15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0365 : BasePool := (.leaf ⟨((-2585, -4340, -2980),
    (-5236,
    2465,
    952), (548, 3080, -4961)), 2, 2, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0366 : BasePool := (.node gPool2p24_pool24_part_0364
    gPool2p24_pool24_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0367 : BasePool := (.leaf ⟨((-4511, 40, -3748), (248,
    5855,
    -236), (3740, -340, -4505)), 2, 2, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0368 : BasePool := (.leaf ⟨((2111, 2720, -4748), (-752,
    5185, 2636),
    (5420, -340, 2215)), 2, 3, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0369 : BasePool := (.node gPool2p24_pool24_part_0367
    gPool2p24_pool24_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0370 : BasePool := (.node gPool2p24_pool24_part_0366
    gPool2p24_pool24_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0371 : BasePool := (.leaf ⟨((511, 2560, 5252), (-5552,
    1855,
    -364), (-1820, -4940, 2585)), 2, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0372 : BasePool := (.leaf ⟨((3097, 1900, 4604), (-3820,
    4385, 760),
    (-3196, -3400, 3553)), 2, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0373 : BasePool := (.node gPool2p24_pool24_part_0371
    gPool2p24_pool24_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0374 : BasePool := (.leaf ⟨((-4385, -3860, -520), (1684,
    -2585,
    4988), (-3512, 3580, 3041)), 2, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0375 : BasePool := (.leaf ⟨((4895, -3140, -760), (1348,
    3239, -4700),
    (2936, 3748, 3425)), 3, 1, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0376 : BasePool := (.node gPool2p24_pool24_part_0374
    gPool2p24_pool24_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0377 : BasePool := (.node gPool2p24_pool24_part_0373
    gPool2p24_pool24_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0378 : BasePool := (.node gPool2p24_pool24_part_0370
    gPool2p24_pool24_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0379 : BasePool := (.node gPool2p24_pool24_part_0363
    gPool2p24_pool24_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0380 : BasePool := (.node gPool2p24_pool24_part_0348
    gPool2p24_pool24_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0381 : BasePool := (.node gPool2p24_pool24_part_0317
    gPool2p24_pool24_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0382 : BasePool := (.leaf ⟨((2431, -5092, 1600), (4420,
    935,
    -3740), (2992, 2756, 4225)), 3, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0383 : BasePool := (.leaf ⟨((-193,
    4720, 3476), (4960, 1985, -2420), (-3124, 2860, -4057)), 3, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0384 : BasePool := (.node gPool2p24_pool24_part_0382
    gPool2p24_pool24_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0385 : BasePool := (.leaf ⟨((-2239, -4340, 3248), (-3052,
    -1895, -4636), (4480, -3460, -1535)), 3, 2, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0386 : BasePool := (.leaf ⟨((3545, 340, -4660), (-884,
    -5695, -1088), (-4588, 1360, -3391)), 3, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0387 : BasePool := (.node gPool2p24_pool24_part_0385
    gPool2p24_pool24_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0388 : BasePool := (.node gPool2p24_pool24_part_0384
    gPool2p24_pool24_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0389 : BasePool := (.leaf ⟨((1895, 340, 5540), (1396,
    -5695,
    -128), (5372, 1360, -1921)), 3, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0390 : BasePool := (.leaf ⟨((3391, -4660, -1088), (4588,
    3545, -884), (1360, -340, 5695)), 3, 3, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0391 : BasePool := (.node gPool2p24_pool24_part_0389
    gPool2p24_pool24_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0392 : BasePool := (.leaf ⟨((-1535, 80, -5660), (-4672,
    -3329, 1220), (-3196, 4828, 935)), 3, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0393 : BasePool := (.leaf ⟨((-3785, 2720, -3560), (1760,
    -3383, -4456), (-4120, -3944, 1367)), 3, 6, 2, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0394 : BasePool := (.node gPool2p24_pool24_part_0392
    gPool2p24_pool24_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0395 : BasePool := (.node gPool2p24_pool24_part_0391
    gPool2p24_pool24_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0396 : BasePool := (.node gPool2p24_pool24_part_0388
    gPool2p24_pool24_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0397 : BasePool := (.leaf ⟨((257, -1724, -5600), (-476,
    -5593, 1700), (-5840, 380, -385)), 4, 1, 8,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0398 : BasePool := (.leaf ⟨((-2945, -1060, -4960), (4868,
    -2201, -2420), (-1424, -5332, 1985)), 4, 1, 10,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0399 : BasePool := (.node gPool2p24_pool24_part_0397
    gPool2p24_pool24_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0400 : BasePool := (.leaf ⟨((95, 3160, -4940), (-1592,
    4769,
    3020), (5644, 1292, 935)), 4, 1, 10,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0401 : BasePool := (.leaf ⟨((-2719, -3740, -3608), (1892,
    -4505, 3244), (-4840, 340, 3295)), 4, 3, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0402 : BasePool := (.node gPool2p24_pool24_part_0400
    gPool2p24_pool24_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0403 : BasePool := (.node gPool2p24_pool24_part_0399
    gPool2p24_pool24_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0404 : BasePool := (.leaf ⟨((4327, 3164, -2380), (-3836,
    4223, -1360), (980, 2560, 5185)), 4, 4, 4,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0405 : BasePool := (.leaf ⟨((-1921, -5372, 1360), (-5540,
    1895, -340), (-128, -1396, -5695)), 4, 4, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0406 : BasePool := (.node gPool2p24_pool24_part_0404
    gPool2p24_pool24_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0407 : BasePool := (.leaf ⟨((-385, -1700, -5600), (380,
    5593, -1724), (5840, -476, -257)), 4, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0408 : BasePool := (.leaf ⟨((-5015, -2992, -544), (1360,
    -3145, 4760), (-2720, 3944, 3383)), 4, 6, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0409 : BasePool := (.node gPool2p24_pool24_part_0407
    gPool2p24_pool24_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0410 : BasePool := (.node gPool2p24_pool24_part_0406
    gPool2p24_pool24_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0411 : BasePool := (.node gPool2p24_pool24_part_0403
    gPool2p24_pool24_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0412 : BasePool := (.node gPool2p24_pool24_part_0396
    gPool2p24_pool24_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0413 : BasePool := (.leaf ⟨((1255, 3740, -4340), (-1460,
    4505, 3460), (5540, 340,
    1895)), 3, 0, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0414 : BasePool := (.leaf ⟨((-1869, -2142, -5130),
    (-4158,
    4131, -210), (3690, 3570,
    -2835)), 0, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0415 : BasePool := (.node gPool2p24_pool24_part_0413
    gPool2p24_pool24_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0416 : BasePool := (.leaf ⟨((3651, -1782, -4230), (-4518,
    -2349, -2910), (-810,
    5070, -2835)), 0, 1, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0417 : BasePool := (.leaf ⟨((5185, 2380, -1360), (-2516,
    5287, -340), (1088, 884,
    5695)), 2, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0418 : BasePool := (.node gPool2p24_pool24_part_0416
    gPool2p24_pool24_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0419 : BasePool := (.node gPool2p24_pool24_part_0415
    gPool2p24_pool24_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0420 : BasePool := (.leaf ⟨((-2585, 4420, -2860), (4940,
    935, -3020),
    (-1820, -3740, -4135)), 2, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0421 : BasePool := (.leaf ⟨((535, 3440, -4720), (80,
    4735,
    3460), (5840,
    -380, 385)), 4, 0, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0422 : BasePool := (.node gPool2p24_pool24_part_0420
    gPool2p24_pool24_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0423 : BasePool := (.leaf ⟨((-1341, 4638, -3330), (3138,
    -2259, -4410),
    (-4770, -2790, -1965)), 0, 4, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0424 : BasePool := (.leaf ⟨((-1313, 1816, 5420), (4216,
    4063, -340),
    (-3860, 3820, -2215)), 2, 1, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0425 : BasePool := (.node gPool2p24_pool24_part_0423
    gPool2p24_pool24_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0426 : BasePool := (.node gPool2p24_pool24_part_0422
    gPool2p24_pool24_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0427 : BasePool := (.node gPool2p24_pool24_part_0419
    gPool2p24_pool24_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0428 : BasePool := (.leaf ⟨((-4865, -1220, -3040),
    (2212, 2791, -4660), (2416, -5012, -1855)), 2, 1, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0429 : BasePool := (.leaf ⟨((-425, -3400, -4760),
    (-2632, -4151, 3200), (-5224, 2368, -1225)), 3, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0430 : BasePool := (.node gPool2p24_pool24_part_0428
    gPool2p24_pool24_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0431 : BasePool := (.leaf ⟨((-4735, 2720,
    2140), (3440, 4097, 2404), (-380, 3196, -4903)), 2, 6, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0432 : BasePool := (.leaf ⟨((-4865, 1220, 3040),
    (-2212, 2791, -4660), (-2416, -5012, -1855)), 3, 4, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0433 : BasePool := (.node gPool2p24_pool24_part_0431
    gPool2p24_pool24_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0434 : BasePool := (.node gPool2p24_pool24_part_0430
    gPool2p24_pool24_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0435 : BasePool := (.leaf ⟨((-4131,
    210, 4158), (3570, -2835, 3690), (2142, 5130, 1869)), 0, 3, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0436 : BasePool := (.leaf ⟨((4995, 2790,
    -1290), (954, -3747, -4410), (-2922, 3546, -3645)), 0, 4, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0437 : BasePool := (.node gPool2p24_pool24_part_0435
    gPool2p24_pool24_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0438 : BasePool := (.leaf ⟨((-1005,
    1566, 5562), (-4590, 3213, -1734), (-3510, -4650, 675)), 0, 6, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0439 : BasePool := (.leaf ⟨((1055, -3260,
    4760), (-5572, 679, 1700), (-1496, -4828, -2975)), 3, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0440 : BasePool := (.node gPool2p24_pool24_part_0438
    gPool2p24_pool24_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0441 : BasePool := (.node gPool2p24_pool24_part_0437
    gPool2p24_pool24_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0442 : BasePool := (.node gPool2p24_pool24_part_0434
    gPool2p24_pool24_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0443 : BasePool := (.node gPool2p24_pool24_part_0427
    gPool2p24_pool24_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0444 : BasePool := (.node gPool2p24_pool24_part_0412
    gPool2p24_pool24_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0445 : BasePool := (.leaf ⟨((-385, -5840, 380), (-64,
    385,
    5852), (-5852, 380, -89)), 3, 3, 15,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0446 : BasePool := (.leaf ⟨((5815, 560, -520), (-656,
    5705,
    -1192), (392, 1240, 5719)), 4, 3, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0447 : BasePool := (.node gPool2p24_pool24_part_0445
    gPool2p24_pool24_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0448 : BasePool := (.leaf ⟨((1955, 1610, 5290), (-3910,
    -3565, 2530), (3910, -4370, -115)), 2, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0449 : BasePool := (.leaf ⟨((-765, -1530, 5610), (5730,
    765,
    990), (-990, 5610, 1395)), 0, 0, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0450 : BasePool := (.node gPool2p24_pool24_part_0448
    gPool2p24_pool24_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0451 : BasePool := (.node gPool2p24_pool24_part_0447
    gPool2p24_pool24_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0452 : BasePool := (.leaf ⟨((-115, -4370, 3910), (2714,
    3427, 3910), (-5198, 1886, 1955)), 4, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0453 : BasePool := (.leaf ⟨((45, -1710, 5610), (2490,
    5085,
    1530), (-5310, 2370, 765)), 0, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0454 : BasePool := (.node gPool2p24_pool24_part_0452
    gPool2p24_pool24_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0455 : BasePool := (.leaf ⟨((-985, -5780, 140), (5660,
    -935,
    1220), (-1180, 340, 5735)), 3, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0456 : BasePool := (.leaf ⟨((-765, -1530, -5610), (-4230,
    4029, -522), (3990, 3978, -1629)), 0, 6, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0457 : BasePool := (.node gPool2p24_pool24_part_0455
    gPool2p24_pool24_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0458 : BasePool := (.node gPool2p24_pool24_part_0454
    gPool2p24_pool24_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0459 : BasePool := (.node gPool2p24_pool24_part_0451
    gPool2p24_pool24_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0460 : BasePool := (.leaf ⟨((3391, 4660, 1088), (-4588,
    3545, -884), (-1360, -340, 5695)), 2, 2, 1,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0461 : BasePool := (.leaf ⟨((1367, 4456, -3560), (-3944,
    3383, 2720), (4120, 1760, 3785)), 4, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0462 : BasePool := (.node gPool2p24_pool24_part_0460
    gPool2p24_pool24_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0463 : BasePool := (.leaf ⟨((115, -5750, -1150), (-5750,
    115, -1150), (1150, 1150, -5635)), 2, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0464 : BasePool := (.leaf ⟨((-4131, 2142, 3570), (-3570,
    765, -4590), (-2142, -5406, 765)), 0, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0465 : BasePool := (.node gPool2p24_pool24_part_0463
    gPool2p24_pool24_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0466 : BasePool := (.node gPool2p24_pool24_part_0462
    gPool2p24_pool24_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0467 : BasePool := (.leaf ⟨((3315, -3978, 2754), (1530,
    4029, 3978), (-4590, -1530, 3315)), 0, 6, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0468 : BasePool := (.leaf ⟨((-851, 5750, -782), (4370,
    115,
    -3910), (-3818, -1150, -4301)), 3, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0469 : BasePool := (.node gPool2p24_pool24_part_0467
    gPool2p24_pool24_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0470 : BasePool := (.leaf ⟨((-5635, 1426, 782), (-230,
    2093,
    -5474), (-1610, -5290, -1955)), 3, 6, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0471 : BasePool := (.leaf ⟨((-2023, 4964, -2380), (1700,
    2975, 4760), (5236, 952, -2465)), 1, 4, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0472 : BasePool := (.node gPool2p24_pool24_part_0470
    gPool2p24_pool24_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0473 : BasePool := (.node gPool2p24_pool24_part_0469
    gPool2p24_pool24_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0474 : BasePool := (.node gPool2p24_pool24_part_0466
    gPool2p24_pool24_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0475 : BasePool := (.node gPool2p24_pool24_part_0459
    gPool2p24_pool24_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0476 : BasePool := (.leaf ⟨((2329, -2380, -4828), (340,
    -5185, 2720), (-5372, -1360,
    -1921)), 4, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0477 : BasePool := (.leaf ⟨((-5185, 340, 2720), (1972,
    4505,
    3196), (-1904, 3740, -4097)),
    3, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0478 : BasePool := (.node gPool2p24_pool24_part_0476
    gPool2p24_pool24_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0479 : BasePool := (.leaf ⟨((765, 4590, 3570), (-3990,
    -2205, 3690), (4230, -2910, 2835)),
    0, 0, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0480 : BasePool := (.leaf ⟨((-5015, 1360, 2720), (-1360,
    3689, -4352), (-2720, -4352, -2839)), 2,
    6, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0481 : BasePool := (.node gPool2p24_pool24_part_0479
    gPool2p24_pool24_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0482 : BasePool := (.node gPool2p24_pool24_part_0478
    gPool2p24_pool24_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0483 : BasePool := (.leaf ⟨((4865, -700, -3200), (700,
    -5375, 2240), (-3200, -2240,
    -4375)), 2, 0, 13, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0484 : BasePool := (.leaf ⟨((-2975, -4900, 1240), (-1700,
    -385, -5600), (4760, -3200,
    -1225)), 3, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0485 : BasePool := (.node gPool2p24_pool24_part_0483
    gPool2p24_pool24_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0486 : BasePool := (.leaf ⟨((415, 5660, -1480), (1820,
    -1535, -5360), (-5560, -80,
    -1865)), 4, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0487 : BasePool := (.leaf ⟨((-1375, -5000, 2740), (-2200,
    -2135, -5000), (5260, -2200,
    -1375)), 4, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0488 : BasePool := (.node gPool2p24_pool24_part_0486
    gPool2p24_pool24_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0489 : BasePool := (.node gPool2p24_pool24_part_0485
    gPool2p24_pool24_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0490 : BasePool := (.node gPool2p24_pool24_part_0482
    gPool2p24_pool24_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0491 : BasePool := (.leaf ⟨((4505, -1460, -3460), (3740,
    1255,
    4340), (-340, -5540, 1895)), 3, 0, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0492 : BasePool := (.leaf ⟨((-3295, 340, 4840), (940,
    -5695,
    1040),
    (4760, 1360, 3145)), 4, 0, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0493 : BasePool := (.node gPool2p24_pool24_part_0491
    gPool2p24_pool24_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0494 : BasePool := (.leaf ⟨((-1865, -5560, 80), (-1480,
    415,
    -5660),
    (5360, -1820, -1535)), 4, 0, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0495 : BasePool := (.leaf ⟨((415, -5660, 1480), (-1820,
    -1535, -5360),
    (5560, -80, -1865)), 1, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0496 : BasePool := (.node gPool2p24_pool24_part_0494
    gPool2p24_pool24_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0497 : BasePool := (.node gPool2p24_pool24_part_0493
    gPool2p24_pool24_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0498 : BasePool := (.leaf ⟨((-1375, 5000, -2740), (2200,
    -2135, -5000), (-5260, -2200, -1375)), 1, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0499 : BasePool := (.leaf ⟨((-1225, 4760, -3200), (1240,
    -2975, -4900), (-5600, -1700, -385)), 2, 0, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0500 : BasePool := (.node gPool2p24_pool24_part_0498
    gPool2p24_pool24_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0501 : BasePool := (.leaf ⟨((3545, -3460, -3140),
    (4660, 2905, 2060), (340, -3740, 4505)), 2, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0502 : BasePool := (.leaf ⟨((1985, 4960, 2420), (-5120,
    2615, -1160), (-2060, -1720, 5215)), 3, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0503 : BasePool := (.node gPool2p24_pool24_part_0501
    gPool2p24_pool24_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0504 : BasePool := (.node gPool2p24_pool24_part_0500
    gPool2p24_pool24_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0505 : BasePool := (.node gPool2p24_pool24_part_0497
    gPool2p24_pool24_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0506 : BasePool := (.node gPool2p24_pool24_part_0490
    gPool2p24_pool24_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0507 : BasePool := (.node gPool2p24_pool24_part_0475
    gPool2p24_pool24_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0508 : BasePool := (.node gPool2p24_pool24_part_0444
    gPool2p24_pool24_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0509 : BasePool := (.node gPool2p24_pool24_part_0381
    gPool2p24_pool24_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p24_pool24_part_0510 : BasePool := (.node gPool2p24_pool24_part_0254
    gPool2p24_pool24_part_0509)

/-- Generated certificate root. -/
noncomputable def pool24 : BasePool := gPool2p24_pool24_part_0510

theorem pool24_ok : poolValid 17 23 dirs17 dirs23 pool24 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
