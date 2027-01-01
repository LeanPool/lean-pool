/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p31 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool31` for the quad geo pool2p31 case. -/
noncomputable abbrev gPool2p31_pool31Part0000 : BasePool := (.leaf ⟨((2355, 4986, -1998), (-810,
    -1827, -5514), (-5310, 2490, -45)), 0, 6, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0001 : BasePool := (.leaf ⟨((765, 4590, -3570), (990,
    -3651,
    -4482), (-5730, -18, -1251)), 0, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0002 : BasePool := (.node gPool2p31_pool31Part0000
    gPool2p31_pool31Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0003 : BasePool := (.leaf ⟨((-4735, -2140, 2720), (380,
    -4903, -3196), (3440, -2404, 4097)), 1, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0004 : BasePool := (.leaf ⟨((3815, 2420, 3740), (-4180,
    3647,
    1904), (-1540, -3904, 4097)), 1, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0005 : BasePool := (.node gPool2p31_pool31Part0003
    gPool2p31_pool31Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0006 : BasePool := (.node gPool2p31_pool31Part0002
    gPool2p31_pool31Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0007 : BasePool := (.leaf ⟨((1895, -5548, 164),
    (-340, -289, -5848), (5540, 1880, -415)), 1, 6, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0008 : BasePool := (.leaf ⟨((-1895, 4636, 3052), (3460,
    -1535, 4480), (4340, 3248, -2239)), 1, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0009 : BasePool := (.node gPool2p31_pool31Part0007
    gPool2p31_pool31Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0010 : BasePool := (.leaf ⟨((-5015, 2720, 1360),
    (-3040, -4553, -2104), (80, -2504, 5303)), 3, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0011 : BasePool := (.leaf ⟨((-5705, 1328, 296), (-560,
    -1129, -5728), (-1240, -5600, 1225)), 4, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0012 : BasePool := (.node gPool2p31_pool31Part0010
    gPool2p31_pool31Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0013 : BasePool := (.node gPool2p31_pool31Part0009
    gPool2p31_pool31Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0014 : BasePool := (.node gPool2p31_pool31Part0006
    gPool2p31_pool31Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0015 : BasePool := (.leaf ⟨((2975,
    3400, 3740), (4760, -425, -3400), (-1700, 4760, -2975)), 3, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0016 : BasePool := (.leaf ⟨((3145, -4760,
    -1360), (-4760, -2465, -2380), (1360, 2380, -5185)), 2, 0, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0017 : BasePool := (.node gPool2p31_pool31Part0015
    gPool2p31_pool31Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0018 : BasePool := (.leaf ⟨((-1965,
    -2790, -4770), (4410, 2259, -3138), (3330, -4638, 1341)), 0, 5, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0019 : BasePool := (.leaf ⟨((3315, 4770,
    810), (-1530, 1965, -5310), (-4590, 2790, 2355)), 0, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0020 : BasePool := (.node gPool2p31_pool31Part0018
    gPool2p31_pool31Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0021 : BasePool := (.node gPool2p31_pool31Part0017
    gPool2p31_pool31Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0022 : BasePool := (.leaf ⟨((3315, 1530, 4590), (810,
    -5661,
    1302), (4770, -102, -3411)), 0, 5, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0023 : BasePool := (.leaf ⟨((765,
    5406, 2142), (5730, -333, -1206), (-990, 2250, -5325)), 0, 6, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0024 : BasePool := (.node gPool2p31_pool31Part0022
    gPool2p31_pool31Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0025 : BasePool := (.leaf ⟨((2335,
    4280, -3260), (5240, -2615, 320), (-1220, -3040, -4865)), 3, 0, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0026 : BasePool := (.leaf ⟨((95, -2056,
    5492), (-3560, -4385, -1580), (4660, -3308, -1319)), 1, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0027 : BasePool := (.node gPool2p31_pool31Part0025
    gPool2p31_pool31Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0028 : BasePool := (.node gPool2p31_pool31Part0024
    gPool2p31_pool31Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0029 : BasePool := (.node gPool2p31_pool31Part0021
    gPool2p31_pool31Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0030 : BasePool := (.node gPool2p31_pool31Part0014
    gPool2p31_pool31Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0031 : BasePool := (.leaf ⟨((-1895, 3052, 4636), (4340,
    -2239, 3248), (3460, 4480, -1535)), 1, 5, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0032 : BasePool := (.leaf ⟨((-2335, -40, 5380), (5240,
    1313,
    2284), (-1220, 5716, -487)), 2, 5, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0033 : BasePool := (.node gPool2p31_pool31Part0031
    gPool2p31_pool31Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0034 : BasePool := (.leaf ⟨((5015, -80, -3040), (-1360,
    -5303, -2104), (-2720, 2504, -4553)), 3, 5, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0035 : BasePool := (.leaf ⟨((385, 3200, -4900), (2000,
    4543,
    3124), (5500, -1876, -793)), 4, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0036 : BasePool := (.node gPool2p31_pool31Part0034
    gPool2p31_pool31Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0037 : BasePool := (.node gPool2p31_pool31Part0033
    gPool2p31_pool31Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0038 : BasePool := (.leaf ⟨((5735, 1060, -620), (-1180,
    3937, -4184), (-340, 4216, 4063)), 4, 5, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0039 : BasePool := (.leaf ⟨((-1895, -3052, -4636),
    (-4340,
    -2239, 3248), (-3460, 4480, -1535)), 4, 5, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0040 : BasePool := (.node gPool2p31_pool31Part0038
    gPool2p31_pool31Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0041 : BasePool := (.leaf ⟨((765, 2142, 5406), (-3570,
    -4131, 2142), (4590, -3570, 765)), 0, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0042 : BasePool := (.leaf ⟨((-1955, -3910, -3910),
    (-5198,
    -115, 2714), (-1886, 4370, -3427)), 4, 3, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0043 : BasePool := (.node gPool2p31_pool31Part0041
    gPool2p31_pool31Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0044 : BasePool := (.node gPool2p31_pool31Part0040
    gPool2p31_pool31Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0045 : BasePool := (.node gPool2p31_pool31Part0037
    gPool2p31_pool31Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0046 : BasePool := (.leaf ⟨((-115, -3910, -4370), (-5290,
    1955, -1610), (2530, 3910,
    -3565)), 2, 0, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0047 : BasePool := (.leaf ⟨((4301, 2530, 3082), (3910,
    -3565, -2530), (782, 3910, -4301)),
    4, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0048 : BasePool := (.node gPool2p31_pool31Part0046
    gPool2p31_pool31Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0049 : BasePool := (.leaf ⟨((-1955, 1886, 5198), (-3910,
    3427, -2714), (-3910, -4370,
    115)), 4, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0050 : BasePool := (.leaf ⟨((765, -2142, -5406), (3570,
    -4131, 2142), (-4590, -3570, 765)),
    0, 5, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0051 : BasePool := (.node gPool2p31_pool31Part0049
    gPool2p31_pool31Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0052 : BasePool := (.node gPool2p31_pool31Part0048
    gPool2p31_pool31Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0053 : BasePool := (.leaf ⟨((-1955, -1886, 5198), (3910,
    3427, 2714), (-3910, 4370,
    115)), 2, 6, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0054 : BasePool := (.leaf ⟨((-2431, -2992, 4420), (-3808,
    -2431, -3740), (3740, -4420,
    -935)), 2, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0055 : BasePool := (.node gPool2p31_pool31Part0053
    gPool2p31_pool31Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0056 : BasePool := (.leaf ⟨((3315, 2754, 3978), (-3330,
    4797, -546), (-3510, -1950,
    4275)), 0, 6, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0057 : BasePool := (.leaf ⟨((4865, -1700, 2800), (1700,
    -2975, -4760), (2800, 4760,
    -1975)), 4, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0058 : BasePool := (.node gPool2p31_pool31Part0056
    gPool2p31_pool31Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0059 : BasePool := (.node gPool2p31_pool31Part0055
    gPool2p31_pool31Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0060 : BasePool := (.node gPool2p31_pool31Part0052
    gPool2p31_pool31Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0061 : BasePool := (.node gPool2p31_pool31Part0045
    gPool2p31_pool31Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0062 : BasePool := (.node gPool2p31_pool31Part0030
    gPool2p31_pool31Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0063 : BasePool := (.leaf ⟨((-1053, 4770, -3246),
    (2754, 3315, 3978), (5070, -810, -2835)), 0, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0064 : BasePool := (.leaf ⟨((765, 1530, 5610), (-5670,
    -1059, 1062), (1290, -5562, 1341)), 0, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0065 : BasePool := (.node gPool2p31_pool31Part0063
    gPool2p31_pool31Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0066 : BasePool := (.leaf ⟨((-1225, 3200, -4760),
    (5600, -385, -1700), (-1240, -4900, -2975)), 2, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0067 : BasePool := (.leaf ⟨((4865, -2140, -2480),
    (-2980, -4735, -1760), (-1360, 2720, -5015)), 2, 0, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0068 : BasePool := (.node gPool2p31_pool31Part0066
    gPool2p31_pool31Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0069 : BasePool := (.node gPool2p31_pool31Part0065
    gPool2p31_pool31Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0070 : BasePool := (.leaf ⟨((2335,
    -4280, 3260), (-5240, -2615, 320), (1220, -3040, -4865)), 2, 0, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0071 : BasePool := (.leaf ⟨((1865, 3400,
    -4400), (3400, 2975, 3740), (4400, -3740, -1025)), 4, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0072 : BasePool := (.node gPool2p31_pool31Part0070
    gPool2p31_pool31Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0073 : BasePool := (.leaf ⟨((65, 2860,
    -5120), (-5420, 1985, 1040), (2240, 4720, 2665)), 4, 0, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0074 : BasePool := (.leaf ⟨((425, -4760, 3400),
    (-5240, -1825, -1900), (2600, -2900, -4385)), 4, 0, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0075 : BasePool := (.node gPool2p31_pool31Part0073
    gPool2p31_pool31Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0076 : BasePool := (.node gPool2p31_pool31Part0072
    gPool2p31_pool31Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0077 : BasePool := (.node gPool2p31_pool31Part0069
    gPool2p31_pool31Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0078 : BasePool := (.leaf ⟨((4707, 2370, 2574), (-1074,
    5085, -2718), (-3330, 1710, 4515)), 0, 3, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0079 : BasePool := (.leaf ⟨((1155, 4410, -3690), (4662,
    1485, 3234), (3366, -3570, -3213)), 0, 3, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0080 : BasePool := (.node gPool2p31_pool31Part0078
    gPool2p31_pool31Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0081 : BasePool := (.leaf ⟨((3747, 2790, -3546), (954,
    -4995, -2922), (-4410, 1290, -3645)), 0, 3, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0082 : BasePool := (.leaf ⟨((4707, 3330, 1074), (-2574,
    4515, -2718), (-2370, 1710, 5085)), 0, 3, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0083 : BasePool := (.node gPool2p31_pool31Part0081
    gPool2p31_pool31Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0084 : BasePool := (.node gPool2p31_pool31Part0080
    gPool2p31_pool31Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0085 : BasePool := (.leaf ⟨((765, 4230, 3990), (5814,
    -627,
    -450), (102, 4014, -4275)), 0, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0086 : BasePool := (.leaf ⟨((3315, 2754, -3978), (4770,
    -1053, 3246), (810, -5070, -2835)), 0, 5, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0087 : BasePool := (.node gPool2p31_pool31Part0085
    gPool2p31_pool31Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0088 : BasePool := (.leaf ⟨((-45, -4734, -3462), (-5310,
    -1437, 2034), (-2490, 3150, -4275)), 0, 5, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0089 : BasePool := (.leaf ⟨((-415, 1880, 5540), (3640,
    -4265, 1720), (4580, 3560, -865)), 1, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0090 : BasePool := (.node gPool2p31_pool31Part0088
    gPool2p31_pool31Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0091 : BasePool := (.node gPool2p31_pool31Part0087
    gPool2p31_pool31Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0092 : BasePool := (.node gPool2p31_pool31Part0084
    gPool2p31_pool31Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0093 : BasePool := (.node gPool2p31_pool31Part0077
    gPool2p31_pool31Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0094 : BasePool := (.leaf ⟨((65, 2240, 5420), (5120,
    -2665,
    1040), (2860, 4720,
    -1985)), 1, 0, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0095 : BasePool := (.leaf ⟨((425, 4760, -3400), (5240,
    -1825, -1900), (-2600, -2900,
    -4385)), 1, 0, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0096 : BasePool := (.node gPool2p31_pool31Part0094
    gPool2p31_pool31Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0097 : BasePool := (.leaf ⟨((-4135, -3700, -1900),
    (-4100,
    3175, 2740), (-700,
    3260, -4825)), 1, 0, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0098 : BasePool := (.leaf ⟨((-4385, -2600, 2900), (-3400,
    425, -4760), (1900,
    -5240, -1825)), 2, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0099 : BasePool := (.node gPool2p31_pool31Part0097
    gPool2p31_pool31Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0100 : BasePool := (.node gPool2p31_pool31Part0096
    gPool2p31_pool31Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0101 : BasePool := (.leaf ⟨((2335, 4120, -3460), (-40,
    3785,
    4480), (5380, -1760, 1535)), 2, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0102 : BasePool := (.leaf ⟨((65, -5120, -2860), (2240,
    2665,
    -4720),
    (5420, -1040, 1985)), 3, 0, 12, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0103 : BasePool := (.node gPool2p31_pool31Part0101
    gPool2p31_pool31Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0104 : BasePool := (.leaf ⟨((5785, -940, 220), (220,
    2585,
    5260),
    (-940, -5180, 2585)), 3, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0105 : BasePool := (.leaf ⟨((3267, 2910, -3906), (2706,
    -4995, -1458),
    (-4050, -990, -4125)), 0, 3, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0106 : BasePool := (.node gPool2p31_pool31Part0104
    gPool2p31_pool31Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0107 : BasePool := (.node gPool2p31_pool31Part0103
    gPool2p31_pool31Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0108 : BasePool := (.node gPool2p31_pool31Part0100
    gPool2p31_pool31Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0109 : BasePool := (.leaf ⟨((819, 870, -5742),
    (-870, -5715, -990), (-5742, 990, -669)), 0, 3, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0110 : BasePool := (.leaf ⟨((-2637, -3834, 3570),
    (-2790, -2355, -4590), (4434, -3762, -765)), 0, 4, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0111 : BasePool := (.node gPool2p31_pool31Part0109
    gPool2p31_pool31Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0112 : BasePool := (.leaf ⟨((1251, 4482, 3570),
    (-18, -3651, 4590), (5730, -990, -765)), 0, 4, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0113 : BasePool := (.leaf ⟨((-765, 1290, 5670), (5610,
    -1341, 1062), (1530, 5562, -1059)), 0, 5, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0114 : BasePool := (.node gPool2p31_pool31Part0112
    gPool2p31_pool31Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0115 : BasePool := (.node gPool2p31_pool31Part0111
    gPool2p31_pool31Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0116 : BasePool := (.leaf ⟨((-1965, -1530,
    -5310), (630, -5661, 1398), (-5490, -102, 2061)), 0, 6, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0117 : BasePool := (.leaf ⟨((2205, 558, 5406),
    (-4590, 3315, 1530), (-2910, -4806, 1683)), 0, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0118 : BasePool := (.node gPool2p31_pool31Part0116
    gPool2p31_pool31Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0119 : BasePool := (.leaf ⟨((1395, 4158, -3894),
    (990, -4125, -4050), (-5610, 306, -1683)), 0, 6, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0120 : BasePool := (.leaf ⟨((1395, -4158, 3894), (-990,
    -4125, -4050), (5610, 306, -1683)), 0, 6, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0121 : BasePool := (.node gPool2p31_pool31Part0119
    gPool2p31_pool31Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0122 : BasePool := (.node gPool2p31_pool31Part0118
    gPool2p31_pool31Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0123 : BasePool := (.node gPool2p31_pool31Part0115
    gPool2p31_pool31Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0124 : BasePool := (.node gPool2p31_pool31Part0108
    gPool2p31_pool31Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0125 : BasePool := (.node gPool2p31_pool31Part0093
    gPool2p31_pool31Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0126 : BasePool := (.node gPool2p31_pool31Part0062
    gPool2p31_pool31Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0127 : BasePool := (.leaf ⟨((1055, 3260, 4760), (124,
    4825,
    -3332), (-5768, 700, 799)), 1, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0128 : BasePool := (.leaf ⟨((-425, -4760, 3400), (5096,
    -1975, -2128), (2872, 2800, 4279)), 1, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0129 : BasePool := (.node gPool2p31_pool31Part0127
    gPool2p31_pool31Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0130 : BasePool := (.leaf ⟨((4007, -2980, -3076), (-3460,
    -4735, 80), (-2524, 1760, -4993)), 1, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0131 : BasePool := (.leaf ⟨((-425, 3400, -4760), (2872,
    4279, 2800), (5096, -2128, -1975)), 1, 4, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0132 : BasePool := (.node gPool2p31_pool31Part0130
    gPool2p31_pool31Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0133 : BasePool := (.node gPool2p31_pool31Part0129
    gPool2p31_pool31Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0134 : BasePool := (.leaf ⟨((-1753, -1396, 5420), (-5204,
    2497, -1040), (-2060, -5120, -1985)), 1, 4, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0135 : BasePool := (.leaf ⟨((-865, 4700, -3400), (4700,
    -1447, -3196), (-3400, -3196, -3553)), 1, 5, 4,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0136 : BasePool := (.node gPool2p31_pool31Part0134
    gPool2p31_pool31Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0137 : BasePool := (.leaf ⟨((-665, 3052, -4964), (5780,
    -289, -952), (-740, -5000, -2975)), 1, 5, 4,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0138 : BasePool := (.leaf ⟨((2215, 2980, 4540), (-740,
    5023,
    -2936), (-5380, 536, 2273)), 1, 5, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0139 : BasePool := (.node gPool2p31_pool31Part0137
    gPool2p31_pool31Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0140 : BasePool := (.node gPool2p31_pool31Part0136
    gPool2p31_pool31Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0141 : BasePool := (.node gPool2p31_pool31Part0133
    gPool2p31_pool31Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0142 : BasePool := (.leaf ⟨((-5215, -436, 2648), (-140,
    -5735, -1220), (2680, -1148, 5089)),
    1, 6, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0143 : BasePool := (.leaf ⟨((-1705, -760, 5560), (-2168,
    5449, 80), (-5176, -2032, -1865)), 2, 4,
    13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0144 : BasePool := (.node gPool2p31_pool31Part0142
    gPool2p31_pool31Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0145 : BasePool := (.leaf ⟨((-5065, -352, -2936), (-2720,
    2839, 4352), (1160, 5120, -2615)), 2,
    5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0146 : BasePool := (.leaf ⟨((-4415, -1004, 3728), (-2740,
    -3175, -4100), (2720, -4828, 1921)), 2, 5,
    9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0147 : BasePool := (.node gPool2p31_pool31Part0145
    gPool2p31_pool31Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0148 : BasePool := (.node gPool2p31_pool31Part0144
    gPool2p31_pool31Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0149 : BasePool := (.leaf ⟨((-3545, -884, -4588), (340,
    5695, -1360), (4660, -1088,
    -3391)), 2, 6, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0150 : BasePool := (.leaf ⟨((385, 4720, -3460), (-3200,
    3073, 3836), (4900, 1636, 2777)),
    2, 6, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0151 : BasePool := (.node gPool2p31_pool31Part0149
    gPool2p31_pool31Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0152 : BasePool := (.leaf ⟨((5815, -560, -520), (560,
    407,
    5824), (-520, -5824, 457)), 2,
    6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0153 : BasePool := (.leaf ⟨((4505, -1972, 3196), (2060,
    5471, 472), (-3140, 760, 4895)), 2, 6, 13,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0154 : BasePool := (.node gPool2p31_pool31Part0152
    gPool2p31_pool31Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0155 : BasePool := (.node gPool2p31_pool31Part0151
    gPool2p31_pool31Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0156 : BasePool := (.node gPool2p31_pool31Part0148
    gPool2p31_pool31Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0157 : BasePool := (.node gPool2p31_pool31Part0141
    gPool2p31_pool31Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0158 : BasePool := (.leaf ⟨((-1895, 4228, 3596), (3460,
    3871, -2728),
    (-4340, 1240, -3745)), 2, 6, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0159 : BasePool := (.leaf ⟨((-1985, 4720, -2860), (-4960,
    -193, 3124),
    (2420, 3476, 4057)), 2, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0160 : BasePool := (.node gPool2p31_pool31Part0158
    gPool2p31_pool31Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0161 : BasePool := (.leaf ⟨((-1855, -4940, -2560), (-364,
    -2585,
    5252), (-5552, 1820, 511)), 3, 3, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0162 : BasePool := (.leaf ⟨((-5633, -1456, -740), (-544,
    -833, 5780),
    (-1540, 5620, 665)), 3, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0163 : BasePool := (.node gPool2p31_pool31Part0161
    gPool2p31_pool31Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0164 : BasePool := (.node gPool2p31_pool31Part0160
    gPool2p31_pool31Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0165 : BasePool := (.leaf ⟨((2999, 3568, 3560), (4720,
    -535,
    -3440), (-1768, 4624, -3145)), 3, 4, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0166 : BasePool := (.leaf ⟨((1943, -3824, -4000), (4624,
    -1207,
    3400), (-3040, -4280, 2615)), 3, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0167 : BasePool := (.node gPool2p31_pool31Part0165
    gPool2p31_pool31Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0168 : BasePool := (.leaf ⟨((985, 4340, 3820), (-5780,
    833,
    544), (-140, -3856, 4417)), 3, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0169 : BasePool := (.leaf ⟨((985, 3356, 4708), (-5660,
    -415,
    1480),
    (1180, -4792, 3169)), 3, 5, 9, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0170 : BasePool := (.node gPool2p31_pool31Part0168
    gPool2p31_pool31Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0171 : BasePool := (.node gPool2p31_pool31Part0167
    gPool2p31_pool31Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0172 : BasePool := (.node gPool2p31_pool31Part0164
    gPool2p31_pool31Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0173 : BasePool := (.leaf ⟨((2665, 2240, 4720),
    (2240, 4297, -3304), (-4720, 3304, 1097)), 3, 5, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0174 : BasePool := (.leaf ⟨((385, 1700, -5600), (5500,
    -2023, -236), (-2000, -5236, -1727)), 3, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0175 : BasePool := (.node gPool2p31_pool31Part0173
    gPool2p31_pool31Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0176 : BasePool := (.leaf ⟨((-5185, 1972, 1904),
    (1580, 5479, -1372), (-2240, -700, -5375)), 3, 6, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0177 : BasePool := (.leaf ⟨((-1895, -4228, -3596),
    (-3460, 3871, -2728), (4340, 1240, -3745)), 3, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0178 : BasePool := (.node gPool2p31_pool31Part0176
    gPool2p31_pool31Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0179 : BasePool := (.node gPool2p31_pool31Part0175
    gPool2p31_pool31Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0180 : BasePool := (.leaf ⟨((4505,
    1972, -3196), (-2060, 5471, 472), (3140, 760, 4895)), 3, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0181 : BasePool := (.leaf ⟨((3895, -1312,
    -4184), (-3040, -4841, -1312), (-3160, 3040, -3895)), 3, 6, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0182 : BasePool := (.node gPool2p31_pool31Part0180
    gPool2p31_pool31Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0183 : BasePool := (.leaf ⟨((4199,
    2380, -3332), (-3668, 65, -4576), (-1820, 5360, 1535)), 4, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0184 : BasePool := (.leaf ⟨((3041, -4100,
    -2888), (-388, 3175, -4916), (5000, 2740, 1375)), 4, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0185 : BasePool := (.node gPool2p31_pool31Part0183
    gPool2p31_pool31Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0186 : BasePool := (.node gPool2p31_pool31Part0182
    gPool2p31_pool31Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0187 : BasePool := (.node gPool2p31_pool31Part0179
    gPool2p31_pool31Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0188 : BasePool := (.node gPool2p31_pool31Part0172
    gPool2p31_pool31Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0189 : BasePool := (.node gPool2p31_pool31Part0157
    gPool2p31_pool31Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0190 : BasePool := (.leaf ⟨((-2975, 3740, -3400), (-476,
    -4135, -4132), (-5032, -1820, 2401)), 4,
    3, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0191 : BasePool := (.leaf ⟨((-865, -4700, 3400), (-4700,
    -1447, -3196), (3400, -3196, -3553)), 4, 5,
    1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0192 : BasePool := (.node gPool2p31_pool31Part0190
    gPool2p31_pool31Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0193 : BasePool := (.leaf ⟨((-5185, 1360, 2380), (2240,
    -833, 5356), (1580, 5644, 217)), 4, 5, 3,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0194 : BasePool := (.leaf ⟨((-665, -1540, -5620), (740,
    -5633, 1456), (-5780, -544, 833)), 4, 5, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0195 : BasePool := (.node gPool2p31_pool31Part0193
    gPool2p31_pool31Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0196 : BasePool := (.node gPool2p31_pool31Part0192
    gPool2p31_pool31Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0197 : BasePool := (.leaf ⟨((-1255, -2156, 5308), (-4340,
    3905, 560), (-3740, -3808, -2431)), 4, 6,
    12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0198 : BasePool := (.leaf ⟨((935, -3740, 4420), (-4420,
    2431, 2992), (-3740, -3808, -2431)), 4, 6, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0199 : BasePool := (.node gPool2p31_pool31Part0197
    gPool2p31_pool31Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0200 : BasePool := (.leaf ⟨((935, 3740, -4420), (4420,
    2431,
    2992), (3740, -3808, -2431)), 1, 6, 0,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0201 : BasePool := (.leaf ⟨((5715, 990, -870), (-1290,
    4995,
    -2790), (270, 2910, 5085)), 0, 0, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0202 : BasePool := (.node gPool2p31_pool31Part0200
    gPool2p31_pool31Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0203 : BasePool := (.node gPool2p31_pool31Part0199
    gPool2p31_pool31Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0204 : BasePool := (.node gPool2p31_pool31Part0196
    gPool2p31_pool31Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0205 : BasePool := (.leaf ⟨((4515, 630, -3690), (630,
    5571,
    1722), (3690, -1722, 4221)), 0,
    6, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0206 : BasePool := (.leaf ⟨((4415, 2252, -3136), (3820,
    -3239, 3052), (-560, -4340, -3905)), 1, 6, 6,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0207 : BasePool := (.node gPool2p31_pool31Part0205
    gPool2p31_pool31Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0208 : BasePool := (.leaf ⟨((5015, 80, -3040), (1360,
    -5303,
    2104), (-2720, -2504, -4553)), 1, 6, 17,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0209 : BasePool := (.leaf ⟨((5215, -524, -2632), (-2060,
    2905, -4660), (1720, 5068, 2399)), 2, 5, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0210 : BasePool := (.node gPool2p31_pool31Part0208
    gPool2p31_pool31Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0211 : BasePool := (.node gPool2p31_pool31Part0207
    gPool2p31_pool31Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0212 : BasePool := (.leaf ⟨((-5065, 352, 2936), (2720,
    2839,
    4352), (-1160, 5120, -2615)), 3, 5, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0213 : BasePool := (.leaf ⟨((415, -3304, -4828), (3640,
    3935, -2380), (4580, -2828, 2329)), 4, 6, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0214 : BasePool := (.node gPool2p31_pool31Part0212
    gPool2p31_pool31Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0215 : BasePool := (.leaf ⟨((-115, -3910, 4370), (5198,
    1955, 1886), (-2714, 3910, 3427)), 1, 3, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0216 : BasePool := (.leaf ⟨((-2975, 476, -5032), (-1700,
    -5593, 476), (-4760, 1700, 2975)), 4, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0217 : BasePool := (.node gPool2p31_pool31Part0215
    gPool2p31_pool31Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0218 : BasePool := (.node gPool2p31_pool31Part0214
    gPool2p31_pool31Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0219 : BasePool := (.node gPool2p31_pool31Part0211
    gPool2p31_pool31Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0220 : BasePool := (.node gPool2p31_pool31Part0204
    gPool2p31_pool31Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0221 : BasePool := (.leaf ⟨((-3145, 2992, -3944), (-1360,
    -5015, -2720), (-4760,
    -544, 3383)), 4, 5, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0222 : BasePool := (.leaf ⟨((-3145, -2992, 3944), (1360,
    -5015, -2720), (4760, -544,
    3383)), 1, 5, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0223 : BasePool := (.node gPool2p31_pool31Part0221
    gPool2p31_pool31Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0224 : BasePool := (.leaf ⟨((5283, -2250, -1194), (-2394,
    -5325, -558), (-870, 990,
    -5715)), 0, 3, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0225 : BasePool := (.leaf ⟨((-5085, 2166, 1962), (-870,
    2637, -5166), (-2790, -4770,
    -1965)), 0, 6, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0226 : BasePool := (.node gPool2p31_pool31Part0224
    gPool2p31_pool31Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0227 : BasePool := (.node gPool2p31_pool31Part0223
    gPool2p31_pool31Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0228 : BasePool := (.leaf ⟨((-865, 4580, -3560), (5540,
    -415, -1880),
    (-1720, -3640, -4265)), 2, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0229 : BasePool := (.leaf ⟨((-1965, 2790, 4770), (-4410,
    2259, -3138),
    (-3330, -4638, 1341)), 0, 5, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0230 : BasePool := (.node gPool2p31_pool31Part0228
    gPool2p31_pool31Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0231 : BasePool := (.leaf ⟨((-1965, -4770, 2790), (-3330,
    -1341,
    -4638), (4410, -3138, -2259)), 0, 5, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0232 : BasePool := (.leaf ⟨((-765, -1290, -5670), (-5610,
    -1341,
    1062), (-1530, 5562, -1059)), 0, 5, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0233 : BasePool := (.node gPool2p31_pool31Part0231
    gPool2p31_pool31Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0234 : BasePool := (.node gPool2p31_pool31Part0230
    gPool2p31_pool31Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0235 : BasePool := (.node gPool2p31_pool31Part0227
    gPool2p31_pool31Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0236 : BasePool := (.leaf ⟨((4385, 3560,
    -1580), (-3880, 3785, -2240), (-340, 2720, 5185)), 2, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0237 : BasePool := (.leaf ⟨((1255, 1460, -5540),
    (3740, -4505, -340), (-4340, -3460, -1895)), 3, 0, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0238 : BasePool := (.node gPool2p31_pool31Part0236
    gPool2p31_pool31Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0239 : BasePool := (.leaf ⟨((65, -2240, -5420),
    (-5120, -2665, 1040), (-2860, 4720, -1985)), 4, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0240 : BasePool := (.leaf ⟨((4735, 80, -3460), (3440,
    535, 4720), (380, -5840, 385)), 4, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0241 : BasePool := (.node gPool2p31_pool31Part0239
    gPool2p31_pool31Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0242 : BasePool := (.node gPool2p31_pool31Part0238
    gPool2p31_pool31Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0243 : BasePool := (.leaf ⟨((5715, -990, -870),
    (-558, -5325, 2394), (-1194, -2250, -5283)), 0, 3, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0244 : BasePool := (.leaf ⟨((1251, 4482, -3570),
    (-18, -3651, -4590), (-5730, 990, -765)), 0, 4, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0245 : BasePool := (.node gPool2p31_pool31Part0243
    gPool2p31_pool31Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0246 : BasePool := (.leaf ⟨((3315, -1530, -4590),
    (-810, -5661, 1302), (-4770, -102, -3411)), 0, 5, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0247 : BasePool := (.leaf ⟨((2023, 5236, -1700), (-236,
    -1727, -5600), (-5500, 2000, -385)), 1, 4, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0248 : BasePool := (.node gPool2p31_pool31Part0246
    gPool2p31_pool31Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0249 : BasePool := (.node gPool2p31_pool31Part0245
    gPool2p31_pool31Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0250 : BasePool := (.node gPool2p31_pool31Part0242
    gPool2p31_pool31Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0251 : BasePool := (.node gPool2p31_pool31Part0235
    gPool2p31_pool31Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0252 : BasePool := (.node gPool2p31_pool31Part0220
    gPool2p31_pool31Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0253 : BasePool := (.node gPool2p31_pool31Part0189
    gPool2p31_pool31Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0254 : BasePool := (.node gPool2p31_pool31Part0126
    gPool2p31_pool31Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0255 : BasePool := (.leaf ⟨((-535, -1360, -5680), (-5680,
    -1207, 824), (-1360, 5576, -1207)), 1, 5,
    2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0256 : BasePool := (.leaf ⟨((2215, -740, 5380), (2980,
    5023,
    -536), (-4540, 2936, 2273)), 1, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0257 : BasePool := (.node gPool2p31_pool31Part0255
    gPool2p31_pool31Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0258 : BasePool := (.leaf ⟨((665, 5420, -2140), (-4180,
    -1057, -3976), (-4060, 1976, 3743)), 1, 5, 15,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0259 : BasePool := (.leaf ⟨((-3521, -3572, -3040),
    (-4180,
    665, 4060), (-2128, 4604, -2945)), 2, 4, 12,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0260 : BasePool := (.node gPool2p31_pool31Part0258
    gPool2p31_pool31Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0261 : BasePool := (.node gPool2p31_pool31Part0257
    gPool2p31_pool31Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0262 : BasePool := (.leaf ⟨((-2585, -4076, 3332), (-940,
    -3295, -4760), (5180, -2632, 799)),
    2, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0263 : BasePool := (.leaf ⟨((935, 1292, 5644), (-2420,
    5281,
    -808), (-5260, -2200, 1375)), 2, 6,
    11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0264 : BasePool := (.node gPool2p31_pool31Part0262
    gPool2p31_pool31Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0265 : BasePool := (.leaf ⟨((3967, 740, -4256), (1220,
    -5735, 140), (-4144, -980, -4033)), 3, 3,
    10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0266 : BasePool := (.leaf ⟨((2839, 2720, -4352), (352,
    -5065, -2936), (-5120, 1160, -2615)), 3, 3, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0267 : BasePool := (.node gPool2p31_pool31Part0265
    gPool2p31_pool31Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0268 : BasePool := (.node gPool2p31_pool31Part0264
    gPool2p31_pool31Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0269 : BasePool := (.node gPool2p31_pool31Part0261
    gPool2p31_pool31Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0270 : BasePool := (.leaf ⟨((-2335, 5380, -40), (-1220,
    -487, 5716), (5240, 2284,
    1313)), 3, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0271 : BasePool := (.leaf ⟨((-1985, -4720, 2860), (4960,
    -193, 3124), (-2420, 3476, 4057)),
    3, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0272 : BasePool := (.node gPool2p31_pool31Part0270
    gPool2p31_pool31Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0273 : BasePool := (.leaf ⟨((-535, -80, 5840), (-5840,
    -73,
    -536), (80, -5864, -73)), 3, 6,
    9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0274 : BasePool := (.leaf ⟨((-425, -760, -5800), (-136,
    5815, -752), (5848, 80, -439)), 4, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0275 : BasePool := (.node gPool2p31_pool31Part0273
    gPool2p31_pool31Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0276 : BasePool := (.node gPool2p31_pool31Part0272
    gPool2p31_pool31Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0277 : BasePool := (.leaf ⟨((2215, 740, -5380), (-2980,
    5023, -536), (4540, 2936, 2273)), 4, 5, 5,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0278 : BasePool := (.leaf ⟨((665, -5420, 2140), (4180,
    -1057, -3976), (4060, 1976, 3743)), 4, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0279 : BasePool := (.node gPool2p31_pool31Part0277
    gPool2p31_pool31Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0280 : BasePool := (.leaf ⟨((-1485, 5670, 210), (-3570,
    -765, -4590), (-4410, -1290, 3645)), 0, 0, 16,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0281 : BasePool := (.leaf ⟨((989, -2530, -5198), (5750,
    -115, 1150), (-598, -5290, 2461)), 2, 2, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0282 : BasePool := (.node gPool2p31_pool31Part0280
    gPool2p31_pool31Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0283 : BasePool := (.node gPool2p31_pool31Part0279
    gPool2p31_pool31Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0284 : BasePool := (.node gPool2p31_pool31Part0276
    gPool2p31_pool31Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0285 : BasePool := (.node gPool2p31_pool31Part0269
    gPool2p31_pool31Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0286 : BasePool := (.leaf ⟨((2461, 598, -5290), (5198,
    989,
    2530), (1150, -5750,
    -115)), 2, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0287 : BasePool := (.leaf ⟨((-1955, 5474, 782), (5290,
    2093,
    -1426), (-1610, 230, -5635)),
    4, 5, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0288 : BasePool := (.node gPool2p31_pool31Part0286
    gPool2p31_pool31Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0289 : BasePool := (.leaf ⟨((45, -2490, -5310), (-1710,
    -5085, 2370), (-5610, 1530, -765)),
    0, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0290 : BasePool := (.leaf ⟨((765, -3570, 4590), (-4230,
    2835, 2910), (-3990, -3690, -2205)), 0, 0,
    9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0291 : BasePool := (.node gPool2p31_pool31Part0289
    gPool2p31_pool31Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0292 : BasePool := (.node gPool2p31_pool31Part0288
    gPool2p31_pool31Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0293 : BasePool := (.leaf ⟨((3427, 2714, 3910), (-4370,
    -115, 3910), (1886, -5198, 1955)),
    3, 4, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0294 : BasePool := (.leaf ⟨((1965, 2790, -4770), (5310,
    -2355, 810), (-1530, -4590, -3315)), 0, 0,
    16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0295 : BasePool := (.node gPool2p31_pool31Part0293
    gPool2p31_pool31Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0296 : BasePool := (.leaf ⟨((2975, 1700, -4760), (4964,
    -2023, 2380), (-952, -5236, -2465)), 2,
    1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0297 : BasePool := (.leaf ⟨((2023, -1700, -5236), (4964,
    2975, 952), (2380, -4760, 2465)), 2, 2, 0,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0298 : BasePool := (.node gPool2p31_pool31Part0296
    gPool2p31_pool31Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0299 : BasePool := (.node gPool2p31_pool31Part0295
    gPool2p31_pool31Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0300 : BasePool := (.node gPool2p31_pool31Part0292
    gPool2p31_pool31Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0301 : BasePool := (.leaf ⟨((425, 3400, -4760), (-5576,
    -1207, -1360), (-1768, 4624,
    3145)), 4, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0302 : BasePool := (.leaf ⟨((-935, -340, -5780), (-1220,
    5735, -140), (5660, 1180, -985)),
    3, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0303 : BasePool := (.node gPool2p31_pool31Part0301
    gPool2p31_pool31Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0304 : BasePool := (.leaf ⟨((4385, -3560, 1580), (3880,
    3785, -2240), (340, 2720, 5185)),
    3, 0, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0305 : BasePool := (.leaf ⟨((-3175, -4100, 2740), (-3700,
    4135, 1900), (-3260, -700, -4825)), 4, 0,
    6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0306 : BasePool := (.node gPool2p31_pool31Part0304
    gPool2p31_pool31Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0307 : BasePool := (.node gPool2p31_pool31Part0303
    gPool2p31_pool31Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0308 : BasePool := (.leaf ⟨((-865, -3560, -4580), (-1720,
    -4265, 3640), (-5540, 1880,
    -415)), 4, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0309 : BasePool := (.leaf ⟨((-2465, -4760, 2380), (-5320,
    2135, -1240), (140, -2680,
    -5215)), 1, 0, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0310 : BasePool := (.node gPool2p31_pool31Part0308
    gPool2p31_pool31Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0311 : BasePool := (.leaf ⟨((-4825, 3260, -700), (-2740,
    -3175, 4100), (1900, 3700,
    4135)), 1, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0312 : BasePool := (.leaf ⟨((-3295, 940, 4760), (-340,
    5695,
    -1360), (-4840, -1040,
    -3145)), 3, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0313 : BasePool := (.node gPool2p31_pool31Part0311
    gPool2p31_pool31Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0314 : BasePool := (.node gPool2p31_pool31Part0310
    gPool2p31_pool31Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0315 : BasePool := (.node gPool2p31_pool31Part0307
    gPool2p31_pool31Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0316 : BasePool := (.node gPool2p31_pool31Part0300
    gPool2p31_pool31Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0317 : BasePool := (.node gPool2p31_pool31Part0285
    gPool2p31_pool31Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0318 : BasePool := (.leaf ⟨((-2465, 4760, -2380),
    (5320, 2135, -1240), (-140, -2680, -5215)), 4, 0, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0319 : BasePool := (.leaf ⟨((1865, -3400, 4400),
    (-3400, 2975, 3740), (-4400, -3740, -1025)), 1, 0, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0320 : BasePool := (.node gPool2p31_pool31Part0318
    gPool2p31_pool31Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0321 : BasePool := (.leaf ⟨((535, -3440,
    -4720), (-80, 4735, -3460), (5840, 380, 385)), 2, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0322 : BasePool := (.leaf ⟨((-665, -4180, 4060),
    (-1540, -3815, -4180), (5620, -1540, -665)), 3, 0, 13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0323 : BasePool := (.node gPool2p31_pool31Part0321
    gPool2p31_pool31Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0324 : BasePool := (.node gPool2p31_pool31Part0320
    gPool2p31_pool31Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0325 : BasePool := (.leaf ⟨((-2945,
    -3040, -4060), (-4960, 745, 3040), (-1060, 4960, -2945)), 4, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0326 : BasePool := (.leaf ⟨((-1965, 1530,
    5310), (-5094, 1683, -2370), (-2142, -5406, 765)), 0, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0327 : BasePool := (.node gPool2p31_pool31Part0325
    gPool2p31_pool31Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0328 : BasePool := (.leaf ⟨((-2061, 102,
    -5490), (-1398, 5661, 630), (5310, 1530, -1965)), 0, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0329 : BasePool := (.leaf ⟨((4461, -270, 3798),
    (1710, -5085, -2370), (3402, 2910, -3789)), 0, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0330 : BasePool := (.node gPool2p31_pool31Part0328
    gPool2p31_pool31Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0331 : BasePool := (.node gPool2p31_pool31Part0327
    gPool2p31_pool31Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0332 : BasePool := (.node gPool2p31_pool31Part0324
    gPool2p31_pool31Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0333 : BasePool := (.leaf ⟨((2733, 990, 5094), (3006,
    -4995,
    -642), (4230, 2910, -2835)), 0, 2, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0334 : BasePool := (.leaf ⟨((-2205,
    3990, -3690), (5082, 2925, 126), (1926, -3150, -4557)), 0, 2, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0335 : BasePool := (.node gPool2p31_pool31Part0333
    gPool2p31_pool31Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0336 : BasePool := (.leaf ⟨((-3645, -1290, 4410), (2586,
    4077, 3330), (-3798, 4014, -1965)), 0, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0337 : BasePool := (.leaf ⟨((-5325, 1206, -2142), (-2250,
    -333, 5406), (990, 5730, 765)), 0, 5, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0338 : BasePool := (.node gPool2p31_pool31Part0336
    gPool2p31_pool31Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0339 : BasePool := (.node gPool2p31_pool31Part0335
    gPool2p31_pool31Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0340 : BasePool := (.leaf ⟨((2355, 3834, 3762), (-2790,
    -2637, 4434), (4590, -3570, 765)), 0, 5, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0341 : BasePool := (.leaf ⟨((-3645, -2754, -3678),
    (-4590,
    2397, 2754), (210, 4590, -3645)), 0, 6, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0342 : BasePool := (.node gPool2p31_pool31Part0340
    gPool2p31_pool31Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0343 : BasePool := (.leaf ⟨((4515, -630, 3690), (-630,
    5571,
    1722), (-3690, -1722, 4221)), 0, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0344 : BasePool := (.leaf ⟨((5085, -2790, 870), (1530,
    4029,
    3978), (-2490, -3222, 4221)), 0, 6, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0345 : BasePool := (.node gPool2p31_pool31Part0343
    gPool2p31_pool31Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0346 : BasePool := (.node gPool2p31_pool31Part0342
    gPool2p31_pool31Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0347 : BasePool := (.node gPool2p31_pool31Part0339
    gPool2p31_pool31Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0348 : BasePool := (.node gPool2p31_pool31Part0332
    gPool2p31_pool31Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0349 : BasePool := (.leaf ⟨((-765, 4230, -3990), (1530,
    4029, 3978), (5610, -522, -1629)),
    0, 6, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0350 : BasePool := (.leaf ⟨((-865, 3560, 4580), (1720,
    -4265, 3640), (5540, 1880, -415)), 1, 0, 5,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0351 : BasePool := (.node gPool2p31_pool31Part0349
    gPool2p31_pool31Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0352 : BasePool := (.leaf ⟨((1055, 4760, -3260), (3560,
    -3145, -3440), (-4540, -1360, -3455)), 2, 0,
    3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0353 : BasePool := (.leaf ⟨((-2215, 740, 5380), (5420,
    665,
    2140), (-340, 5780, -935)), 2, 0, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0354 : BasePool := (.node gPool2p31_pool31Part0352
    gPool2p31_pool31Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0355 : BasePool := (.node gPool2p31_pool31Part0351
    gPool2p31_pool31Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0356 : BasePool := (.leaf ⟨((-2215, -2980, 4540), (-3860,
    -2585, -3580), (3820, -4340, -985)), 2,
    0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0357 : BasePool := (.leaf ⟨((385, 4720, -3460), (5840,
    -535,
    -80), (-380, -3440, -4735)), 2, 0, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0358 : BasePool := (.node gPool2p31_pool31Part0356
    gPool2p31_pool31Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0359 : BasePool := (.leaf ⟨((5065, -1480, 2560), (-1160,
    -5665, -980), (2720, 340, -5185)), 3, 0,
    12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0360 : BasePool := (.leaf ⟨((1251, -4482, 3570), (18,
    -3651,
    -4590), (5730, 990, -765)), 0, 1, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0361 : BasePool := (.node gPool2p31_pool31Part0359
    gPool2p31_pool31Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0362 : BasePool := (.node gPool2p31_pool31Part0358
    gPool2p31_pool31Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0363 : BasePool := (.node gPool2p31_pool31Part0355
    gPool2p31_pool31Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0364 : BasePool := (.leaf ⟨((-4077, -2586, -3330), (1290,
    3645, -4410), (4014, -3798,
    -1965)), 0, 1, 7, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0365 : BasePool := (.leaf ⟨((-1341, 5562, -1290), (-1062,
    1059, 5670), (5610, 1530, 765)),
    0, 1, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0366 : BasePool := (.node gPool2p31_pool31Part0364
    gPool2p31_pool31Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0367 : BasePool := (.leaf ⟨((-2061, -1398, 5310), (102,
    5661, 1530), (-5490, 630, -1965)),
    0, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0368 : BasePool := (.leaf ⟨((2403, 654, 5310), (-210,
    -5805,
    810), (5346, -522, -2355)), 0, 1, 15,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0369 : BasePool := (.node gPool2p31_pool31Part0367
    gPool2p31_pool31Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0370 : BasePool := (.node gPool2p31_pool31Part0366
    gPool2p31_pool31Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0371 : BasePool := (.leaf ⟨((4515, -3330, 1710), (-2574,
    -4707, -2370), (2718, 1074, -5085)),
    0, 1, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0372 : BasePool := (.leaf ⟨((-4995, 990, -2910), (3006,
    2733, -4230), (642, -5094, -2835)), 0, 1,
    16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0373 : BasePool := (.node gPool2p31_pool31Part0371
    gPool2p31_pool31Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0374 : BasePool := (.leaf ⟨((2259, -2790, -4638), (-4410,
    1965, -3330), (3138, 4770, -1341)), 0,
    2, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0375 : BasePool := (.leaf ⟨((2403, -210, -5346), (-654,
    5805, -522), (5310, 810, 2355)), 0, 2, 13,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0376 : BasePool := (.node gPool2p31_pool31Part0374
    gPool2p31_pool31Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0377 : BasePool := (.node gPool2p31_pool31Part0373
    gPool2p31_pool31Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0378 : BasePool := (.node gPool2p31_pool31Part0370
    gPool2p31_pool31Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0379 : BasePool := (.node gPool2p31_pool31Part0363
    gPool2p31_pool31Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0380 : BasePool := (.node gPool2p31_pool31Part0348
    gPool2p31_pool31Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0381 : BasePool := (.node gPool2p31_pool31Part0317
    gPool2p31_pool31Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0382 : BasePool := (.leaf ⟨((2259, 2790, 4638), (4410,
    1965,
    -3330), (-3138, 4770, -1341)), 0, 3, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0383 : BasePool := (.leaf ⟨((-1629, 522, 5610), (-3978,
    4029,
    -1530), (-3990, -4230, -765)), 0, 4, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0384 : BasePool := (.node gPool2p31_pool31Part0382
    gPool2p31_pool31Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0385 : BasePool := (.leaf ⟨((-1683, 5094, -2370), (-1530,
    1965, 5310), (5406, 2142, 765)), 0, 4, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0386 : BasePool := (.leaf ⟨((1155, 1314, -5598), (-1710,
    -5373,
    -1614), (-5490, 1950, -675)), 0, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0387 : BasePool := (.node gPool2p31_pool31Part0385
    gPool2p31_pool31Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0388 : BasePool := (.node gPool2p31_pool31Part0384
    gPool2p31_pool31Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0389 : BasePool := (.leaf ⟨((-4995, 2922, -954),
    (1290, 3645, 4410), (2790, 3546, -3747)), 0, 5, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0390 : BasePool := (.leaf ⟨((2205, -5346, 978), (-4590,
    -2397, -2754), (2910, 270, -5085)), 0, 6, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0391 : BasePool := (.node gPool2p31_pool31Part0389
    gPool2p31_pool31Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0392 : BasePool := (.leaf ⟨((-1965, -1962, 5166),
    (-2790, 5085, 870), (-4770, -2166, -2637)), 0, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0393 : BasePool := (.leaf ⟨((1055, -5560, 1540),
    (4840, 1705, 2840), (-3140, 760, 4895)), 2, 0, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0394 : BasePool := (.node gPool2p31_pool31Part0392
    gPool2p31_pool31Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0395 : BasePool := (.node gPool2p31_pool31Part0391
    gPool2p31_pool31Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0396 : BasePool := (.node gPool2p31_pool31Part0388
    gPool2p31_pool31Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0397 : BasePool := (.leaf ⟨((4707, -2574, 2370), (-3330,
    -4515, 1710), (1074, -2718, -5085)), 0, 1, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0398 : BasePool := (.leaf ⟨((-3315, 810, 4770), (-3978,
    2835, -3246), (-2754, -5070, -1053)), 0, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0399 : BasePool := (.node gPool2p31_pool31Part0397
    gPool2p31_pool31Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0400 : BasePool := (.leaf ⟨((-1683, -2910, -4806),
    (-5406,
    2205, 558), (1530, 4590, -3315)), 0, 3, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0401 : BasePool := (.leaf ⟨((-1965, -3330, 4410), (-4014,
    4077, 1290), (-3798, -2586, -3645)), 0, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0402 : BasePool := (.node gPool2p31_pool31Part0400
    gPool2p31_pool31Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0403 : BasePool := (.node gPool2p31_pool31Part0399
    gPool2p31_pool31Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0404 : BasePool := (.leaf ⟨((-3315, 3510, -3330), (1530,
    -3069, -4758), (-4590, -3558, 819)), 0, 6,
    17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0405 : BasePool := (.leaf ⟨((-5665, 1160, -980), (1480,
    5065, -2560), (340, -2720, -5185)), 2, 0, 14,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0406 : BasePool := (.node gPool2p31_pool31Part0404
    gPool2p31_pool31Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0407 : BasePool := (.leaf ⟨((819, -870, 5742), (870,
    -5715,
    -990), (5742, 990, -669)), 0, 2, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0408 : BasePool := (.leaf ⟨((2403, 210, 5346), (654,
    5805,
    -522), (-5310, 810, 2355)), 0, 3, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0409 : BasePool := (.node gPool2p31_pool31Part0407
    gPool2p31_pool31Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0410 : BasePool := (.node gPool2p31_pool31Part0406
    gPool2p31_pool31Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0411 : BasePool := (.node gPool2p31_pool31Part0403
    gPool2p31_pool31Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0412 : BasePool := (.node gPool2p31_pool31Part0396
    gPool2p31_pool31Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0413 : BasePool := (.leaf ⟨((-1341, 3330, 4638), (4770,
    -1965, 2790), (3138, 4410, -2259)),
    0, 3, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0414 : BasePool := (.leaf ⟨((765, 1290, -5670), (-102,
    -5715, -1314), (-5814, 270, -723)), 0, 3,
    17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0415 : BasePool := (.node gPool2p31_pool31Part0413
    gPool2p31_pool31Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0416 : BasePool := (.leaf ⟨((3127, 136, 4960), (-2936,
    4777,
    1720), (-4000, -3400, 2615)), 1, 1,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0417 : BasePool := (.leaf ⟨((-4553, -2504, -2720),
    (-2104,
    5303, -1360), (3040, -80, -5015)), 1, 1, 4,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0418 : BasePool := (.node gPool2p31_pool31Part0416
    gPool2p31_pool31Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0419 : BasePool := (.node gPool2p31_pool31Part0415
    gPool2p31_pool31Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0420 : BasePool := (.leaf ⟨((-73, 536, 5840), (-5864, 73,
    -80), (-80, -5840, 535)), 1, 1, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0421 : BasePool := (.leaf ⟨((-193, 3476, -4720), (-3124,
    -4057, -2860), (-4960, 2420, 1985)), 1, 1, 10,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0422 : BasePool := (.node gPool2p31_pool31Part0420
    gPool2p31_pool31Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0423 : BasePool := (.leaf ⟨((511, -5252, 2560), (-1820,
    -2585, -4940), (5552, -364, -1855)), 1, 1,
    11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0424 : BasePool := (.leaf ⟨((4903, 2404, 2140), (3196,
    -4097, -2720), (380, 3440, -4735)), 1, 1, 12,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0425 : BasePool := (.node gPool2p31_pool31Part0423
    gPool2p31_pool31Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0426 : BasePool := (.node gPool2p31_pool31Part0422
    gPool2p31_pool31Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0427 : BasePool := (.node gPool2p31_pool31Part0419
    gPool2p31_pool31Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0428 : BasePool := (.leaf ⟨((5023, -536, 2980), (-2936,
    -2273, 4540), (740, -5380,
    -2215)), 1, 1, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0429 : BasePool := (.leaf ⟨((2975, -3400, 3740), (2408,
    4769, 2420), (-4444, 308, 3815)),
    1, 1, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0430 : BasePool := (.node gPool2p31_pool31Part0428
    gPool2p31_pool31Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0431 : BasePool := (.leaf ⟨((833, -1456, -5620), (544,
    -5633, 1540), (-5780, -740, -665)),
    1, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0432 : BasePool := (.leaf ⟨((2839, 352, -5120), (2720,
    -5065, 1160), (-4352, -2936, -2615)), 1, 1,
    18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0433 : BasePool := (.node gPool2p31_pool31Part0431
    gPool2p31_pool31Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0434 : BasePool := (.node gPool2p31_pool31Part0430
    gPool2p31_pool31Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0435 : BasePool := (.leaf ⟨((-1025, -3740, -4400), (5764,
    -935, -548), (-352, -4420,
    3839)), 1, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0436 : BasePool := (.leaf ⟨((-5159, -980, -2612), (-1388,
    5665, 616), (2420, 1160, -5215)),
    1, 2, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0437 : BasePool := (.node gPool2p31_pool31Part0435
    gPool2p31_pool31Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0438 : BasePool := (.leaf ⟨((-4993, 1760, -2524), (-80,
    4735, 3460), (3076, 2980, -4007)),
    1, 2, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0439 : BasePool := (.leaf ⟨((1631, 4340, -3592), (-4492,
    -1255, -3556), (-3400, 3740, 2975)), 1, 2,
    6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0440 : BasePool := (.node gPool2p31_pool31Part0438
    gPool2p31_pool31Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0441 : BasePool := (.node gPool2p31_pool31Part0437
    gPool2p31_pool31Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0442 : BasePool := (.node gPool2p31_pool31Part0434
    gPool2p31_pool31Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0443 : BasePool := (.node gPool2p31_pool31Part0427
    gPool2p31_pool31Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0444 : BasePool := (.node gPool2p31_pool31Part0412
    gPool2p31_pool31Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0445 : BasePool := (.leaf ⟨((665, -4060, -4180), (4604,
    2945,
    -2128), (3572, -3040, 3521)), 1, 2, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0446 : BasePool := (.leaf ⟨((-4033, 980, -4144), (-140,
    -5735, -1220),
    (-4256, -740, 3967)), 1, 2, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0447 : BasePool := (.node gPool2p31_pool31Part0445
    gPool2p31_pool31Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0448 : BasePool := (.leaf ⟨((-2975, -3740, 3400), (476,
    -4135,
    -4132), (5032, -1820, 2401)), 1, 2, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0449 : BasePool := (.leaf ⟨((2137, 2380, -4916), (4340,
    2465, 3080),
    (3316, -4760, -863)), 1, 3, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0450 : BasePool := (.node gPool2p31_pool31Part0448
    gPool2p31_pool31Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0451 : BasePool := (.node gPool2p31_pool31Part0447
    gPool2p31_pool31Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0452 : BasePool := (.leaf ⟨((-3647, 4180, -1904), (-2420,
    -3815, -3740), (-3904, -1540, 4097)), 1, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0453 : BasePool := (.leaf ⟨((-3937, 2600, -3484), (520,
    -4385, -3860), (-4316, -2900, 2713)), 1, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0454 : BasePool := (.node gPool2p31_pool31Part0452
    gPool2p31_pool31Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0455 : BasePool := (.leaf ⟨((4951, 1720, 2632), (632,
    4265, -3976), (-3080, 3640, 3415)), 1, 3, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0456 : BasePool := (.leaf ⟨((-3895, -2560, 3560), (-704,
    5065,
    2872), (-4328, 1480, -3671)), 1, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0457 : BasePool := (.node gPool2p31_pool31Part0455
    gPool2p31_pool31Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0458 : BasePool := (.node gPool2p31_pool31Part0454
    gPool2p31_pool31Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0459 : BasePool := (.node gPool2p31_pool31Part0451
    gPool2p31_pool31Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0460 : BasePool := (.leaf ⟨((919, -80, -5792),
    (-2992, 5015, -544), (4960, 3040, 745)), 1, 3, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0461 : BasePool := (.leaf ⟨((-311, -2600, 5248), (-5848,
    425, -136), (-320, -5240, -2615)), 1, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0462 : BasePool := (.node gPool2p31_pool31Part0460
    gPool2p31_pool31Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0463 : BasePool := (.leaf ⟨((-4183, 3560, -2056),
    (-1880, -4265, -3560), (-3656, -1880, 4183)), 1, 3, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0464 : BasePool := (.leaf ⟨((-4511, 40, 3748), (248,
    5855, 236), (-3740, 340, -4505)), 1, 3, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0465 : BasePool := (.node gPool2p31_pool31Part0463
    gPool2p31_pool31Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0466 : BasePool := (.node gPool2p31_pool31Part0462
    gPool2p31_pool31Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0467 : BasePool := (.leaf ⟨((-3127, -1480, 4736),
    (1480, 5065, 2560), (-4736, 2560, -2327)), 1, 3, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0468 : BasePool := (.leaf ⟨((-1753, 2060, 5204),
    (-5420, -1985, -1040), (1396, -5120, 2497)), 1, 3, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0469 : BasePool := (.node gPool2p31_pool31Part0467
    gPool2p31_pool31Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0470 : BasePool := (.leaf ⟨((2905, 3460,
    -3740), (-1148, 4639, 3400), (4964, -952, 2975)), 1, 4, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0471 : BasePool := (.leaf ⟨((-4001, 268, -4280),
    (3700, 3175, -3260), (2168, -4924, -2335)), 1, 4, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0472 : BasePool := (.node gPool2p31_pool31Part0470
    gPool2p31_pool31Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0473 : BasePool := (.node gPool2p31_pool31Part0469
    gPool2p31_pool31Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0474 : BasePool := (.node gPool2p31_pool31Part0466
    gPool2p31_pool31Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0475 : BasePool := (.node gPool2p31_pool31Part0459
    gPool2p31_pool31Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0476 : BasePool := (.leaf ⟨((-487, -2284, -5380), (5716,
    -1313, 40), (-1220, -5240, 2335)), 1, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0477 : BasePool := (.leaf ⟨((-5567, 556, -1760), (-1844,
    -1433, 5380), (80, 5660, 1535)), 1, 4, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0478 : BasePool := (.node gPool2p31_pool31Part0476
    gPool2p31_pool31Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0479 : BasePool := (.leaf ⟨((-5185, 980, -2560), (-1972,
    2471, 4940), (1904, 5228, -1855)), 1, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0480 : BasePool := (.leaf ⟨((1375, 808, 5644), (-2200,
    -5281, 1292), (5260, -2420, -935)), 1, 5, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0481 : BasePool := (.node gPool2p31_pool31Part0479
    gPool2p31_pool31Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0482 : BasePool := (.node gPool2p31_pool31Part0478
    gPool2p31_pool31Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0483 : BasePool := (.leaf ⟨((-2585, 5044, -1508), (-2860,
    65, 5120), (4420, 2992, 2431)), 1, 5, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0484 : BasePool := (.leaf ⟨((535, -5360, 2320), (-2320,
    1943, 5024), (-5360, -1376, -1943)), 1, 5, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0485 : BasePool := (.node gPool2p31_pool31Part0483
    gPool2p31_pool31Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0486 : BasePool := (.leaf ⟨((-3145, -1768, -4624), (4840,
    -2249, -2432), (-1040, -5120, 2665)), 1, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0487 : BasePool := (.leaf ⟨((-4415, 532, -3824), (2380,
    -4199, -3332), (-3040, -4060, 2945)), 1, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0488 : BasePool := (.node gPool2p31_pool31Part0486
    gPool2p31_pool31Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0489 : BasePool := (.node gPool2p31_pool31Part0485
    gPool2p31_pool31Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0490 : BasePool := (.node gPool2p31_pool31Part0482
    gPool2p31_pool31Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0491 : BasePool := (.leaf ⟨((5665, 340, 1480), (-340,
    -5287,
    2516), (1480, -2516, -5087)),
    1, 6, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0492 : BasePool := (.leaf ⟨((1985, -544, 5492), (-1040,
    5695, 940), (-5420, -1292, 1831)), 1, 6, 3,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0493 : BasePool := (.node gPool2p31_pool31Part0491
    gPool2p31_pool31Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0494 : BasePool := (.leaf ⟨((-65, 2992, 5044), (-5120,
    2431,
    -1508), (-2860, -4420, 2585)), 1, 6, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0495 : BasePool := (.leaf ⟨((985, -140, -5780), (3820,
    4417,
    544), (4340, -3856, 833)), 1, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0496 : BasePool := (.node gPool2p31_pool31Part0494
    gPool2p31_pool31Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0497 : BasePool := (.node gPool2p31_pool31Part0493
    gPool2p31_pool31Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0498 : BasePool := (.leaf ⟨((-65, -5360, 2380), (2240,
    2177,
    4964), (-5420, 964, 2023)), 1, 6, 4,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0499 : BasePool := (.leaf ⟨((-3785, 2656, -3608), (-1760,
    -5225, -2000), (-4120, -208, 4169)), 1, 6, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0500 : BasePool := (.node gPool2p31_pool31Part0498
    gPool2p31_pool31Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0501 : BasePool := (.leaf ⟨((-5185, 1904, -1972), (-2240,
    -5375, 700), (-1580, 1372, 5479)), 1, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0502 : BasePool := (.leaf ⟨((3295, 2632, -4076), (4760,
    -799, 3332), (940, -5180, -2585)), 1, 6, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0503 : BasePool := (.node gPool2p31_pool31Part0501
    gPool2p31_pool31Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0504 : BasePool := (.node gPool2p31_pool31Part0500
    gPool2p31_pool31Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0505 : BasePool := (.node gPool2p31_pool31Part0497
    gPool2p31_pool31Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0506 : BasePool := (.node gPool2p31_pool31Part0490
    gPool2p31_pool31Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0507 : BasePool := (.node gPool2p31_pool31Part0475
    gPool2p31_pool31Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0508 : BasePool := (.node gPool2p31_pool31Part0444
    gPool2p31_pool31Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0509 : BasePool := (.node gPool2p31_pool31Part0381
    gPool2p31_pool31Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p31_pool31Part0510 : BasePool := (.node gPool2p31_pool31Part0254
    gPool2p31_pool31Part0509)

/-- Generated certificate root. -/
noncomputable def pool31 : BasePool := gPool2p31_pool31Part0510

theorem pool31_ok : poolValid 17 23 dirs17 dirs23 pool31 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
