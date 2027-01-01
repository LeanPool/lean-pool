/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p22 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool22` for the quad geo pool2p22 case. -/
noncomputable abbrev gPool2p22_pool22_part_0000 : BasePool := (.leaf ⟨((-4131, -2142, 3570), (-2142,
    -3219, -4410), (3570, -4410, 1485)), 0, 4, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0001 : BasePool := (.leaf ⟨((-4995, 2706, 1458), (2910,
    3267,
    3906), (990, 4050, -4125)), 0, 5, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0002 : BasePool := (.node gPool2p22_pool22_part_0000
    gPool2p22_pool22_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0003 : BasePool := (.leaf ⟨((2205, 5082, 1926), (3990,
    -2925,
    3150), (3690, 126, -4557)), 0, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0004 : BasePool := (.leaf ⟨((765, 5406, 2142), (-2370,
    -1683, 5094),
    (5310, -1530, 1965)), 0, 6, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0005 : BasePool := (.node gPool2p22_pool22_part_0003
    gPool2p22_pool22_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0006 : BasePool := (.node gPool2p22_pool22_part_0002
    gPool2p22_pool22_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0007 : BasePool := (.leaf ⟨((3671, -2872, 3560), (1480,
    5065,
    2560), (-4328, -704, 3895)), 1, 1, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0008 : BasePool := (.leaf ⟨((-1313, 5716, 40), (-2284,
    -487,
    -5380),
    (-5240, -1220, 2335)), 1, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0009 : BasePool := (.node gPool2p22_pool22_part_0007
    gPool2p22_pool22_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0010 : BasePool := (.leaf ⟨((1055, -1540, -5560), (5756,
    665, 908),
    (392, -5620, 1631)), 1, 2, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0011 : BasePool := (.leaf ⟨((-1753, 5420, -1396), (-2060,
    -1985, -5120),
    (-5204, -1040, 2497)), 1, 3, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0012 : BasePool := (.node gPool2p22_pool22_part_0010
    gPool2p22_pool22_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0013 : BasePool := (.node gPool2p22_pool22_part_0009
    gPool2p22_pool22_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0014 : BasePool := (.node gPool2p22_pool22_part_0006
    gPool2p22_pool22_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0015 : BasePool := (.leaf ⟨((-3689, -3200, -3248),
    (4352, -1225, -3736), (1360, -4760, 3145)), 1, 3, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0016 : BasePool := (.leaf ⟨((1921, -4100, -3728),
    (-4828, -3175, 1004), (-2720, 2740, -4415)), 1, 3, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0017 : BasePool := (.node gPool2p22_pool22_part_0015
    gPool2p22_pool22_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0018 : BasePool := (.leaf ⟨((-4249, 2732,
    -2980), (2380, 5185, 1360), (3268, -224, -4865)), 1, 4, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0019 : BasePool := (.leaf ⟨((-1207, -4624,
    -3400), (3824, 1943, -4000), (4280, -3040, 2615)), 1, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0020 : BasePool := (.node gPool2p22_pool22_part_0018
    gPool2p22_pool22_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0021 : BasePool := (.node gPool2p22_pool22_part_0017
    gPool2p22_pool22_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0022 : BasePool := (.leaf ⟨((-4249, 3932, -940), (1700,
    2975, 4760), (3668, 3176, -3295)), 1, 4, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0023 : BasePool := (.leaf ⟨((5471,
    -1528, 1460), (1720, 865, -5540), (1228, 5596, 1255)), 1, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0024 : BasePool := (.node gPool2p22_pool22_part_0022
    gPool2p22_pool22_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0025 : BasePool := (.leaf ⟨((799,
    -3332, -4760), (-5180, -2585, 940), (-2632, 4076, -3295)), 1, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0026 : BasePool := (.leaf ⟨((479, -4372,
    -3880), (5780, 935, -340), (872, -3796, 4385)), 1, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0027 : BasePool := (.node gPool2p22_pool22_part_0025
    gPool2p22_pool22_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0028 : BasePool := (.node gPool2p22_pool22_part_0024
    gPool2p22_pool22_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0029 : BasePool := (.node gPool2p22_pool22_part_0021
    gPool2p22_pool22_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0030 : BasePool := (.node gPool2p22_pool22_part_0014
    gPool2p22_pool22_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0031 : BasePool := (.leaf ⟨((-3367, -1444, 4580), (-4444,
    -1183, -3640), (1820, -5560, -415)), 1, 4, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0032 : BasePool := (.leaf ⟨((289, 5548, -1880), (340,
    -1895,
    -5540), (-5848, 164, -415)), 1, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0033 : BasePool := (.node gPool2p22_pool22_part_0031
    gPool2p22_pool22_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0034 : BasePool := (.leaf ⟨((3425, -3304, 3428), (4760,
    2465, -2380), (-100, 4172, 4121)), 1, 5, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0035 : BasePool := (.leaf ⟨((2135, -5320, -1240), (-5000,
    -1367, -2744), (2200, 2056, -5033)), 1, 6, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0036 : BasePool := (.node gPool2p22_pool22_part_0034
    gPool2p22_pool22_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0037 : BasePool := (.node gPool2p22_pool22_part_0033
    gPool2p22_pool22_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0038 : BasePool := (.leaf ⟨((415, -5540, -1880), (-5660,
    -857, 1276), (-1480, 1724, -5407)), 1, 6, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0039 : BasePool := (.leaf ⟨((4265, -1720, -3640), (3640,
    3913, 2416), (1720, -4016, 3913)), 1, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0040 : BasePool := (.node gPool2p22_pool22_part_0038
    gPool2p22_pool22_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0041 : BasePool := (.leaf ⟨((-4505, 1276, 3532), (3740,
    1025, 4400), (340, 5632, -1601)), 1, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0042 : BasePool := (.leaf ⟨((-2465, -4340, -3080),
    (-2380,
    -2137, 4916), (-4760, 3316, -863)), 1, 6, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0043 : BasePool := (.node gPool2p22_pool22_part_0041
    gPool2p22_pool22_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0044 : BasePool := (.node gPool2p22_pool22_part_0040
    gPool2p22_pool22_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0045 : BasePool := (.node gPool2p22_pool22_part_0037
    gPool2p22_pool22_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0046 : BasePool := (.leaf ⟨((-2849, 5000, -1132), (-5032,
    -2975, -476), (-980, 740, 5735)), 4, 2,
    9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0047 : BasePool := (.leaf ⟨((193, 3020, 5024), (-5780,
    935,
    -340), (-976, -4940, 3007)), 4, 2, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0048 : BasePool := (.node gPool2p22_pool22_part_0046
    gPool2p22_pool22_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0049 : BasePool := (.leaf ⟨((2849, 4180, 2968), (-4268,
    3815, -1276), (-2840, -1540, 4895)), 4, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0050 : BasePool := (.leaf ⟨((799, 5180, -2632), (3332,
    -2585, -4076), (-4760, -940, -3295)), 4, 3, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0051 : BasePool := (.node gPool2p22_pool22_part_0049
    gPool2p22_pool22_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0052 : BasePool := (.node gPool2p22_pool22_part_0048
    gPool2p22_pool22_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0053 : BasePool := (.leaf ⟨((-4865, 1220, -3040), (-2212,
    2791, 4660), (2416, 5012, -1855)), 4, 4,
    16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0054 : BasePool := (.leaf ⟨((1985, 4084, 3712), (2860,
    -4135, 3020), (4720, 788, -3391)), 4, 5, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0055 : BasePool := (.node gPool2p22_pool22_part_0053
    gPool2p22_pool22_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0056 : BasePool := (.leaf ⟨((415, 1820, -5560), (4580,
    3367,
    1444), (3640, -4444, -1183)), 4, 6, 7,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0057 : BasePool := (.leaf ⟨((2585, -5180, 940), (-2980,
    -2303, -4496), (4340, 1504, -3647)), 4, 6, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0058 : BasePool := (.node gPool2p22_pool22_part_0056
    gPool2p22_pool22_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0059 : BasePool := (.node gPool2p22_pool22_part_0055
    gPool2p22_pool22_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0060 : BasePool := (.node gPool2p22_pool22_part_0052
    gPool2p22_pool22_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0061 : BasePool := (.node gPool2p22_pool22_part_0045
    gPool2p22_pool22_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0062 : BasePool := (.node gPool2p22_pool22_part_0030
    gPool2p22_pool22_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0063 : BasePool := (.leaf ⟨((1055, 5416, -1988), (5560,
    -415, 1820),
    (1540, -2212, -5209)), 4, 6, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0064 : BasePool := (.leaf ⟨((-2975, 4964, -952), (-3740,
    -2905, -3460),
    (-3400, -1148, 4639)), 4, 6, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0065 : BasePool := (.node gPool2p22_pool22_part_0063
    gPool2p22_pool22_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0066 : BasePool := (.leaf ⟨((3145, 4496, 2072), (1360,
    -3145,
    4760), (4760, -2072, -2729)), 4, 6, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0067 : BasePool := (.leaf ⟨((4301, 782, -3910), (-3082,
    4301,
    -2530), (2530, 3910, 3565)), 1, 4, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0068 : BasePool := (.node gPool2p22_pool22_part_0066
    gPool2p22_pool22_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0069 : BasePool := (.node gPool2p22_pool22_part_0065
    gPool2p22_pool22_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0070 : BasePool := (.leaf ⟨((-5185, 1904, -1972),
    (-2720, -4097, 3196), (-340, 3740, 4505)), 1, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0071 : BasePool := (.leaf ⟨((-4275, 450, -3990), (-2490,
    4275, 3150), (3150, 3990, -2925)), 0, 0, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0072 : BasePool := (.node gPool2p22_pool22_part_0070
    gPool2p22_pool22_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0073 : BasePool := (.leaf ⟨((-935, -4420, 3740),
    (-3196, 3553, 3400), (-4828, -1496, -2975)), 4, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0074 : BasePool := (.leaf ⟨((-765, -5310, -2370),
    (4590, -2019, 3042), (-3570, -1458, 4419)), 0, 6, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0075 : BasePool := (.node gPool2p22_pool22_part_0073
    gPool2p22_pool22_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0076 : BasePool := (.node gPool2p22_pool22_part_0072
    gPool2p22_pool22_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0077 : BasePool := (.node gPool2p22_pool22_part_0069
    gPool2p22_pool22_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0078 : BasePool := (.leaf ⟨((2835, -5070, 810), (3246,
    1053,
    -4770), (3978, 2754, 3315)), 0, 1, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0079 : BasePool := (.leaf ⟨((-5715,
    270, -1290), (-270, 5379, 2322), (1290, 2322, -5229)), 0, 5, 6, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0080 : BasePool := (.node gPool2p22_pool22_part_0078
    gPool2p22_pool22_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0081 : BasePool := (.leaf ⟨((765,
    -2142, -5406), (-990, 5325, -2250), (5730, 1206, 333)), 0, 5, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0082 : BasePool := (.leaf ⟨((-4183, -2056,
    3560), (-3656, 4183, -1880), (-1880, -3560, -4265)), 1, 4, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0083 : BasePool := (.node gPool2p22_pool22_part_0081
    gPool2p22_pool22_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0084 : BasePool := (.node gPool2p22_pool22_part_0080
    gPool2p22_pool22_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0085 : BasePool := (.leaf ⟨((-2335, 2168, -4924), (-4280,
    -4001, 268), (-3260, 3700, 3175)), 1, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0086 : BasePool := (.leaf ⟨((-5225, -208, -2656), (2000,
    -4169, -3608), (-1760, -4120, 3785)), 4, 6, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0087 : BasePool := (.node gPool2p22_pool22_part_0085
    gPool2p22_pool22_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0088 : BasePool := (.leaf ⟨((-385, 5500, -2000), (1700,
    2023, 5236), (5600, -236, -1727)), 4, 6, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0089 : BasePool := (.leaf ⟨((3427, 3910, -2714), (-1886,
    -1955, -5198), (-4370, 3910, 115)), 1, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0090 : BasePool := (.node gPool2p22_pool22_part_0088
    gPool2p22_pool22_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0091 : BasePool := (.node gPool2p22_pool22_part_0087
    gPool2p22_pool22_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0092 : BasePool := (.node gPool2p22_pool22_part_0084
    gPool2p22_pool22_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0093 : BasePool := (.node gPool2p22_pool22_part_0077
    gPool2p22_pool22_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0094 : BasePool := (.leaf ⟨((1357, -5474, -1610), (1610,
    1955, -5290), (5474, 782, 1955)),
    1, 1, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0095 : BasePool := (.leaf ⟨((-1955, 5290, -1610), (782,
    1955, 5474), (5474, 1610, -1357)), 1, 3, 17,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0096 : BasePool := (.node gPool2p22_pool22_part_0094
    gPool2p22_pool22_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0097 : BasePool := (.leaf ⟨((-1825, -1900, 5240), (-2900,
    -4385, -2600), (4760, -3400, 425)), 1, 0,
    8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0098 : BasePool := (.leaf ⟨((-1059, -1062, 5670), (5562,
    1341, 1290), (-1530, 5610, 765)), 0, 1, 8,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0099 : BasePool := (.node gPool2p22_pool22_part_0097
    gPool2p22_pool22_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0100 : BasePool := (.node gPool2p22_pool22_part_0096
    gPool2p22_pool22_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0101 : BasePool := (.leaf ⟨((-675, 3510, -4650), (5562,
    -1005, -1566), (-1734, -4590,
    -3213)), 0, 3, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0102 : BasePool := (.leaf ⟨((-4515, 3690, -630), (-1638,
    -2835, -4866), (-3366, -3570,
    3213)), 0, 3, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0103 : BasePool := (.node gPool2p22_pool22_part_0101
    gPool2p22_pool22_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0104 : BasePool := (.leaf ⟨((3699, -1710, 4218), (-1710,
    4515, 3330), (-4218,
    -3330, 2349)), 0, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0105 : BasePool := (.leaf ⟨((-4557, 126, -3690), (-3150,
    2925, 3990), (1926, 5082,
    -2205)), 0, 4, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0106 : BasePool := (.node gPool2p22_pool22_part_0104
    gPool2p22_pool22_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0107 : BasePool := (.node gPool2p22_pool22_part_0103
    gPool2p22_pool22_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0108 : BasePool := (.node gPool2p22_pool22_part_0100
    gPool2p22_pool22_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0109 : BasePool := (.leaf ⟨((-2835, 5130, 210), (2394,
    1533,
    -5130), (-4542, -2394, -2835)), 0, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0110 : BasePool := (.leaf ⟨((4515, -1710, 3330), (-1710,
    3699,
    4218), (-3330, -4218, 2349)), 0, 6, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0111 : BasePool := (.node gPool2p22_pool22_part_0109
    gPool2p22_pool22_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0112 : BasePool := (.leaf ⟨((-1537, -16, 5660), (-4384,
    3713, -1180), (-3580, -4540, -985)), 1, 1, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0113 : BasePool := (.leaf ⟨((2879, -1228, -4960), (-620,
    -5735, 1060), (-5072, 4, -2945)), 1, 1, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0114 : BasePool := (.node gPool2p22_pool22_part_0112
    gPool2p22_pool22_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0115 : BasePool := (.node gPool2p22_pool22_part_0111
    gPool2p22_pool22_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0116 : BasePool := (.leaf ⟨((-3145, 4760, -1360),
    (616, 1975, 5488), (4912, 2800, -1559)), 1, 2, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0117 : BasePool := (.leaf ⟨((2791, 2212, 4660), (-1220,
    -4865, 3040), (5012, -2416, -1855)), 1, 4, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0118 : BasePool := (.node gPool2p22_pool22_part_0116
    gPool2p22_pool22_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0119 : BasePool := (.leaf ⟨((-1025, 5500, -1760),
    (4708, 1831, 2980), (3344, -892, -4735)), 1, 4, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0120 : BasePool := (.leaf ⟨((-3329, 4672, -1220), (-80,
    -1535, -5660), (-4828, -3196, 935)), 1, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0121 : BasePool := (.node gPool2p22_pool22_part_0119
    gPool2p22_pool22_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0122 : BasePool := (.node gPool2p22_pool22_part_0118
    gPool2p22_pool22_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0123 : BasePool := (.node gPool2p22_pool22_part_0115
    gPool2p22_pool22_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0124 : BasePool := (.node gPool2p22_pool22_part_0108
    gPool2p22_pool22_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0125 : BasePool := (.node gPool2p22_pool22_part_0093
    gPool2p22_pool22_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0126 : BasePool := (.node gPool2p22_pool22_part_0062
    gPool2p22_pool22_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0127 : BasePool := (.leaf ⟨((-2975, 3400, -3740), (-3592,
    1631, 4340), (3556, 4492, 1255)), 1, 4, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0128 : BasePool := (.leaf ⟨((935, -4420, 3740), (5380,
    -737,
    -2216), (2140, 3784, 3937)), 1, 5, 5, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0129 : BasePool := (.node gPool2p22_pool22_part_0127
    gPool2p22_pool22_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0130 : BasePool := (.leaf ⟨((1985, 2060, 5120), (-5420,
    1753, 1396), (-1040, -5204, 2497)), 1, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0131 : BasePool := (.leaf ⟨((-865, 5540, -1720), (100,
    1753,
    5596), (5800, 796, -353)), 1, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0132 : BasePool := (.node gPool2p22_pool22_part_0130
    gPool2p22_pool22_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0133 : BasePool := (.node gPool2p22_pool22_part_0129
    gPool2p22_pool22_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0134 : BasePool := (.leaf ⟨((1255, 1460, 5540), (5716,
    65,
    -1312), (-388, 5680, -1409)), 4, 2, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0135 : BasePool := (.leaf ⟨((1055, 4540, -3560), (5764,
    -985, 452), (-248, -3580, -4639)), 4, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0136 : BasePool := (.node gPool2p22_pool22_part_0134
    gPool2p22_pool22_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0137 : BasePool := (.leaf ⟨((425, 3400, -4760), (-4088,
    -3241, -2680), (-4184, 3512, 2135)), 4, 4, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0138 : BasePool := (.leaf ⟨((-4441, -3812, -380), (3260,
    -3455, -3440), (2012, -2816, 4735)), 4, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0139 : BasePool := (.node gPool2p22_pool22_part_0137
    gPool2p22_pool22_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0140 : BasePool := (.node gPool2p22_pool22_part_0136
    gPool2p22_pool22_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0141 : BasePool := (.node gPool2p22_pool22_part_0133
    gPool2p22_pool22_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0142 : BasePool := (.leaf ⟨((-833, -5356, 2240), (5644,
    -217, 1580), (-1360, 2380, 5185)), 4, 4,
    18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0143 : BasePool := (.leaf ⟨((-2975, -3400, 3740), (5032,
    -2401, 1820), (476, 4132, 4135)), 4, 4, 18,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0144 : BasePool := (.node gPool2p22_pool22_part_0142
    gPool2p22_pool22_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0145 : BasePool := (.leaf ⟨((935, -5588, 1516), (5780,
    991,
    88), (-340, 1480, 5665)), 4, 5, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0146 : BasePool := (.leaf ⟨((-3315, 4302, -2214), (-4590,
    -3645, -210), (-1530, 1614, 5427)), 0, 5, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0147 : BasePool := (.node gPool2p22_pool22_part_0145
    gPool2p22_pool22_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0148 : BasePool := (.node gPool2p22_pool22_part_0144
    gPool2p22_pool22_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0149 : BasePool := (.leaf ⟨((-2975, 476, -5032), (-3740,
    -4135, 1820), (-3400, 4132, 2401)), 4, 5,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0150 : BasePool := (.leaf ⟨((-1985, 1040, 5420), (-4720,
    2665, -2240), (-2860, -5120, -65)), 4, 0, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0151 : BasePool := (.node gPool2p22_pool22_part_0149
    gPool2p22_pool22_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0152 : BasePool := (.leaf ⟨((-765, 4434, -3762), (3570,
    -2637, -3834), (-4590, -2790, -2355)), 0, 6,
    17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0153 : BasePool := (.leaf ⟨((-793, -3124, -4900), (-1876,
    -4543, 3200), (-5500, 2000, -385)), 1, 1, 6,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0154 : BasePool := (.node gPool2p22_pool22_part_0152
    gPool2p22_pool22_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0155 : BasePool := (.node gPool2p22_pool22_part_0151
    gPool2p22_pool22_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0156 : BasePool := (.node gPool2p22_pool22_part_0148
    gPool2p22_pool22_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0157 : BasePool := (.node gPool2p22_pool22_part_0141
    gPool2p22_pool22_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0158 : BasePool := (.leaf ⟨((-2975, 3400, -3740), (-952,
    -4639, -3460),
    (-4964, -1148, 2905)), 1, 4, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0159 : BasePool := (.leaf ⟨((2465, -4760, 2380), (-952,
    -2975, -4964),
    (5236, 1700, -2023)), 4, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0160 : BasePool := (.node gPool2p22_pool22_part_0158
    gPool2p22_pool22_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0161 : BasePool := (.leaf ⟨((1535, -5380, 1760), (3460,
    2335, 4120),
    (-4480, -40, 3785)), 1, 0, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0162 : BasePool := (.leaf ⟨((5735, -620, 1060), (-740,
    -5785, 620), (980,
    -740, -5735)), 4, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0163 : BasePool := (.node gPool2p22_pool22_part_0161
    gPool2p22_pool22_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0164 : BasePool := (.node gPool2p22_pool22_part_0160
    gPool2p22_pool22_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0165 : BasePool := (.leaf ⟨((-1155, -1710, 5490), (1314,
    5373, 1950),
    (-5598, 1614, -675)), 0, 4, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0166 : BasePool := (.leaf ⟨((1055, -5768, 124), (4760,
    799,
    -3332), (3260,
    700, 4825)), 4, 6, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0167 : BasePool := (.node gPool2p22_pool22_part_0165
    gPool2p22_pool22_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0168 : BasePool := (.leaf ⟨((1955, -1610, 5290), (3910,
    -3565, -2530), (3910,
    4370, -115)), 4, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0169 : BasePool := (.leaf ⟨((1449, 4968, -2760), (-2760,
    3105, 4140), (4968, 276,
    3105)), 0, 4, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0170 : BasePool := (.node gPool2p22_pool22_part_0168
    gPool2p22_pool22_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0171 : BasePool := (.node gPool2p22_pool22_part_0167
    gPool2p22_pool22_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0172 : BasePool := (.node gPool2p22_pool22_part_0164
    gPool2p22_pool22_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0173 : BasePool := (.leaf ⟨((-3427, 1886, -4370), (3910,
    -1955,
    -3910), (-2714, -5198, -115)), 2, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0174 : BasePool := (.leaf ⟨((4301, -3910, -782), (1150,
    115,
    5750),
    (-3818, -4370, 851)), 2, 2, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0175 : BasePool := (.node gPool2p22_pool22_part_0173
    gPool2p22_pool22_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0176 : BasePool := (.leaf ⟨((3565, -1610, 4370), (-4370,
    -3059, 2438),
    (1610, -4738, -3059)), 2, 5, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0177 : BasePool := (.leaf ⟨((-2461, -5198, 1150), (598,
    989,
    5750), (-5290,
    2530, 115)), 4, 1, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0178 : BasePool := (.node gPool2p22_pool22_part_0176
    gPool2p22_pool22_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0179 : BasePool := (.node gPool2p22_pool22_part_0175
    gPool2p22_pool22_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0180 : BasePool := (.leaf ⟨((-115, 2530, -5290), (-5750,
    989, 598),
    (1150, 5198, 2461)), 3, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0181 : BasePool := (.leaf ⟨((115, -5842, 506), (-5290,
    115,
    2530), (-2530,
    -506, -5267)), 4, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0182 : BasePool := (.node gPool2p22_pool22_part_0180
    gPool2p22_pool22_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0183 : BasePool := (.leaf ⟨((425, 4760, 3400), (-1768,
    -3145, 4624), (5576,
    -1360, 1207)), 2, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0184 : BasePool := (.leaf ⟨((-765, 4590, -3570), (1290,
    3645, 4410), (5670, -210,
    -1485)), 0, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0185 : BasePool := (.node gPool2p22_pool22_part_0183
    gPool2p22_pool22_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0186 : BasePool := (.node gPool2p22_pool22_part_0182
    gPool2p22_pool22_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0187 : BasePool := (.node gPool2p22_pool22_part_0179
    gPool2p22_pool22_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0188 : BasePool := (.node gPool2p22_pool22_part_0172
    gPool2p22_pool22_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0189 : BasePool := (.node gPool2p22_pool22_part_0157
    gPool2p22_pool22_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0190 : BasePool := (.leaf ⟨((4275, -2490, -3150),
    (450, -4275, 3990), (-3990, -3150, -2925)), 0, 0, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0191 : BasePool := (.leaf ⟨((3315, -3510, 3330),
    (4590, 1005, -3510), (1530, 4590, 3315)), 0, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0192 : BasePool := (.node gPool2p22_pool22_part_0190
    gPool2p22_pool22_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0193 : BasePool := (.leaf ⟨((3315, 3510, -3330),
    (-4590, 1005, -3510), (-1530, 4590, 3315)), 0, 0, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0194 : BasePool := (.leaf ⟨((3315, -810, 4770), (-4590,
    -2355, 2790), (1530, -5310, -1965)), 0, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0195 : BasePool := (.node gPool2p22_pool22_part_0193
    gPool2p22_pool22_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0196 : BasePool := (.node gPool2p22_pool22_part_0192
    gPool2p22_pool22_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0197 : BasePool := (.leaf ⟨((-1155, -5490,
    -1710), (-4410, 1965, -3330), (3690, 630, -4515)), 0, 0, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0198 : BasePool := (.leaf ⟨((4505, 3740, 340),
    (-3196, 4097, -2720), (-1972, 1904, 5185)), 2, 1, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0199 : BasePool := (.node gPool2p22_pool22_part_0197
    gPool2p22_pool22_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0200 : BasePool := (.leaf ⟨((425, -4760,
    -3400), (1768, -3145, 4624), (-5576, -1360, 1207)), 3, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0201 : BasePool := (.leaf ⟨((-2023, -4964,
    2380), (-1700, 2975, 4760), (-5236, 952, -2465)), 4, 1, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0202 : BasePool := (.node gPool2p22_pool22_part_0200
    gPool2p22_pool22_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0203 : BasePool := (.node gPool2p22_pool22_part_0199
    gPool2p22_pool22_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0204 : BasePool := (.node gPool2p22_pool22_part_0196
    gPool2p22_pool22_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0205 : BasePool := (.leaf ⟨((-2975, -3400, 3740), (1496,
    3553, 4420), (-4828, 3196, -935)), 4, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0206 : BasePool := (.leaf ⟨((765,
    -4590, -3570), (3990, -2205, 3690), (-4230, -2910, 2835)), 0, 0, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0207 : BasePool := (.node gPool2p22_pool22_part_0205
    gPool2p22_pool22_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0208 : BasePool := (.leaf ⟨((289, 5848, -340), (-952,
    -289,
    -5780), (-5780, 340, 935)), 2, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0209 : BasePool := (.leaf ⟨((-2205,
    -3990, 3690), (4590, 765, 3570), (-2910, 4230, 2835)), 0, 0, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0210 : BasePool := (.node gPool2p22_pool22_part_0208
    gPool2p22_pool22_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0211 : BasePool := (.node gPool2p22_pool22_part_0207
    gPool2p22_pool22_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0212 : BasePool := (.leaf ⟨((-1155, 5490, 1710), (4410,
    1965, -3330), (-3690, 630, -4515)), 0, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0213 : BasePool := (.leaf ⟨((-3315, 1530, -4590), (4770,
    1965, -2790), (810, -5310, -2355)), 0, 0, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0214 : BasePool := (.node gPool2p22_pool22_part_0212
    gPool2p22_pool22_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0215 : BasePool := (.leaf ⟨((-3295, -4840, 340), (-4760,
    3145, -1360), (940, -1040, -5695)), 2, 0, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0216 : BasePool := (.leaf ⟨((-1825, 2900, -4760), (1900,
    -4385, -3400), (-5240, -2600, 425)), 2, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0217 : BasePool := (.node gPool2p22_pool22_part_0215
    gPool2p22_pool22_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0218 : BasePool := (.node gPool2p22_pool22_part_0214
    gPool2p22_pool22_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0219 : BasePool := (.node gPool2p22_pool22_part_0211
    gPool2p22_pool22_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0220 : BasePool := (.node gPool2p22_pool22_part_0204
    gPool2p22_pool22_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0221 : BasePool := (.leaf ⟨((-415, 3640, 4580), (1880,
    -4265, 3560), (5540, 1720, -865)), 3,
    0, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0222 : BasePool := (.leaf ⟨((-1025, -4400, 3740), (4400,
    1865, 3400), (-3740, 3400, 2975)), 2, 0, 1,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0223 : BasePool := (.node gPool2p22_pool22_part_0221
    gPool2p22_pool22_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0224 : BasePool := (.leaf ⟨((-1975, 4760, 2800), (-4760,
    -2975, 1700), (2800, -1700, 4865)), 2, 0,
    2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0225 : BasePool := (.leaf ⟨((-385, 5600, -1700), (3200,
    -1225, -4760), (-4900, -1240, -2975)), 2, 0, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0226 : BasePool := (.node gPool2p22_pool22_part_0224
    gPool2p22_pool22_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0227 : BasePool := (.node gPool2p22_pool22_part_0223
    gPool2p22_pool22_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0228 : BasePool := (.leaf ⟨((385, 4900, 3200), (1700,
    2975,
    -4760), (-5600, 1240, -1225)),
    2, 0, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0229 : BasePool := (.leaf ⟨((-2465, -4760, -2380),
    (-5320,
    2135, 1240), (-140, 2680, -5215)), 2, 0,
    10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0230 : BasePool := (.node gPool2p22_pool22_part_0228
    gPool2p22_pool22_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0231 : BasePool := (.leaf ⟨((-3175, 3260, 3700), (2740,
    4825, -1900), (-4100, 700, -4135)), 2,
    0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0232 : BasePool := (.leaf ⟨((65, 2240, -5420), (5120,
    -2665,
    -1040), (-2860, -4720, -1985)), 2, 0,
    16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0233 : BasePool := (.node gPool2p22_pool22_part_0231
    gPool2p22_pool22_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0234 : BasePool := (.node gPool2p22_pool22_part_0230
    gPool2p22_pool22_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0235 : BasePool := (.node gPool2p22_pool22_part_0227
    gPool2p22_pool22_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0236 : BasePool := (.leaf ⟨((-5185, 2240, -1580), (-2720,
    -3785, 3560), (340,
    3880, 4385)), 2, 0, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0237 : BasePool := (.leaf ⟨((2975, 5000, -740), (-3400,
    2615, 4000), (3740, -1600,
    4225)), 2, 0, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0238 : BasePool := (.node gPool2p22_pool22_part_0236
    gPool2p22_pool22_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0239 : BasePool := (.leaf ⟨((1255, 4340, -3740), (-5540,
    1895, 340), (1460, 3460,
    4505)), 3, 0, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0240 : BasePool := (.leaf ⟨((385, -4900, -3200), (-1700,
    2975, -4760), (5600, 1240, -1225)),
    3, 0, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0241 : BasePool := (.node gPool2p22_pool22_part_0239
    gPool2p22_pool22_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0242 : BasePool := (.node gPool2p22_pool22_part_0238
    gPool2p22_pool22_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0243 : BasePool := (.leaf ⟨((3545, -3140, -3460), (340,
    4505, -3740), (4660, 2060,
    2905)), 3, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0244 : BasePool := (.leaf ⟨((2905, -4660, -2060), (3460,
    3545, -3140), (3740, 340, 4505)),
    3, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0245 : BasePool := (.node gPool2p22_pool22_part_0243
    gPool2p22_pool22_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0246 : BasePool := (.leaf ⟨((3145, -4760, -1360), (3560,
    1055, 4540), (-3440, -3260,
    3455)), 2, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0247 : BasePool := (.leaf ⟨((-5735, 1220, -140), (340,
    935,
    -5780), (-1180, -5660, -985)),
    3, 0, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0248 : BasePool := (.node gPool2p22_pool22_part_0246
    gPool2p22_pool22_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0249 : BasePool := (.node gPool2p22_pool22_part_0245
    gPool2p22_pool22_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0250 : BasePool := (.node gPool2p22_pool22_part_0242
    gPool2p22_pool22_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0251 : BasePool := (.node gPool2p22_pool22_part_0235
    gPool2p22_pool22_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0252 : BasePool := (.node gPool2p22_pool22_part_0220
    gPool2p22_pool22_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0253 : BasePool := (.node gPool2p22_pool22_part_0189
    gPool2p22_pool22_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0254 : BasePool := (.node gPool2p22_pool22_part_0126
    gPool2p22_pool22_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0255 : BasePool := (.leaf ⟨((-4505, 3740,
    340), (2060, 2905, -4660), (-3140, -3460, -3545)), 3, 0, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0256 : BasePool := (.leaf ⟨((3905, -4340, 560),
    (-4340, -3745, 1240), (-560, -1240, -5705)), 3, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0257 : BasePool := (.node gPool2p22_pool22_part_0255
    gPool2p22_pool22_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0258 : BasePool := (.leaf ⟨((2975, -5000,
    740), (3400, 2615, 4000), (-3740, -1600, 4225)), 3, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0259 : BasePool := (.leaf ⟨((-5695, 1360, 340),
    (-1360, -5705, 40), (340, -40, 5855)), 4, 0, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0260 : BasePool := (.node gPool2p22_pool22_part_0258
    gPool2p22_pool22_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0261 : BasePool := (.node gPool2p22_pool22_part_0257
    gPool2p22_pool22_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0262 : BasePool := (.leaf ⟨((1985, -4960,
    -2420), (5120, 2615, -1160), (2060, -1720, 5215)), 2, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0263 : BasePool := (.leaf ⟨((4225, -1600, 3740),
    (4000, 2615, -3400), (-740, 5000, 2975)), 4, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0264 : BasePool := (.node gPool2p22_pool22_part_0262
    gPool2p22_pool22_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0265 : BasePool := (.leaf ⟨((-985, 3820, -4340),
    (4540, -2215, -2980), (-3580, -3860, -2585)), 4, 0, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0266 : BasePool := (.leaf ⟨((1855, -2560, 4940),
    (-3040, 3895, 3160), (-4660, -3560, -95)), 4, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0267 : BasePool := (.node gPool2p22_pool22_part_0265
    gPool2p22_pool22_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0268 : BasePool := (.node gPool2p22_pool22_part_0264
    gPool2p22_pool22_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0269 : BasePool := (.node gPool2p22_pool22_part_0261
    gPool2p22_pool22_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0270 : BasePool := (.leaf ⟨((65,
    -5120, 2860), (2240, 2665, 4720), (-5420, 1040, 1985)), 4, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0271 : BasePool := (.leaf ⟨((-535, -5840,
    -80), (-4720, 385, 3460), (-3440, 380, -4735)), 4, 0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0272 : BasePool := (.node gPool2p22_pool22_part_0270
    gPool2p22_pool22_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0273 : BasePool := (.leaf ⟨((5785, -940,
    -220), (220, 2585, -5260), (940, 5180, 2585)), 4, 0, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0274 : BasePool := (.leaf ⟨((4135, -2860, 3020),
    (-1820, 2585, 4940), (-3740, -4420, 935)), 4, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0275 : BasePool := (.node gPool2p22_pool22_part_0273
    gPool2p22_pool22_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0276 : BasePool := (.node gPool2p22_pool22_part_0272
    gPool2p22_pool22_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0277 : BasePool := (.leaf ⟨((2975,
    -5000, -740), (3400, 2615, -4000), (3740, 1600, 4225)), 4, 0, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0278 : BasePool := (.leaf ⟨((1629, -3978,
    3990), (522, -4029, -4230), (5610, 1530, -765)), 0, 1, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0279 : BasePool := (.node gPool2p22_pool22_part_0277
    gPool2p22_pool22_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0280 : BasePool := (.leaf ⟨((-1965, 1530,
    -5310), (-5094, 1683, 2370), (2142, 5406, 765)), 0, 1, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0281 : BasePool := (.leaf ⟨((-3651, -4590, 18),
    (990, -765, 5730), (-4482, 3570, 1251)), 0, 3, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0282 : BasePool := (.node gPool2p22_pool22_part_0280
    gPool2p22_pool22_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0283 : BasePool := (.node gPool2p22_pool22_part_0279
    gPool2p22_pool22_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0284 : BasePool := (.node gPool2p22_pool22_part_0276
    gPool2p22_pool22_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0285 : BasePool := (.node gPool2p22_pool22_part_0269
    gPool2p22_pool22_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0286 : BasePool := (.leaf ⟨((-1485, -4410, -3570), (4662,
    1155, -3366), (3234, -3690, 3213)), 0, 3, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0287 : BasePool := (.leaf ⟨((765, -5610, 1530), (5178,
    -45,
    -2754), (2646, 1710, 4947)), 0, 3, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0288 : BasePool := (.node gPool2p22_pool22_part_0286
    gPool2p22_pool22_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0289 : BasePool := (.leaf ⟨((-2349, 3330, -4218), (3330,
    4515, 1710), (4218, -1710, -3699)), 0, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0290 : BasePool := (.leaf ⟨((765,
    -5610, 1530), (-5082, -1395, -2574), (2826, -990, -5043)), 0, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0291 : BasePool := (.node gPool2p22_pool22_part_0289
    gPool2p22_pool22_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0292 : BasePool := (.node gPool2p22_pool22_part_0288
    gPool2p22_pool22_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0293 : BasePool := (.leaf ⟨((-4131, 3570, -2142), (3570,
    1485, -4410), (-2142, -4410, -3219)), 0, 3, 17, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0294 : BasePool := (.leaf ⟨((-1965, 5490, 630), (-5310,
    -2061, 1398), (1530, -102, 5661)), 0, 6, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0295 : BasePool := (.node gPool2p22_pool22_part_0293
    gPool2p22_pool22_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0296 : BasePool := (.leaf ⟨((2355, -4734, -2538), (-4590,
    -3213, 1734), (-2790, 1290, -4995)), 0, 6, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0297 : BasePool := (.leaf ⟨((5085, -54, 2922), (1530,
    -4947,
    -2754), (2490, 3150, -4275)), 0, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0298 : BasePool := (.node gPool2p22_pool22_part_0296
    gPool2p22_pool22_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0299 : BasePool := (.node gPool2p22_pool22_part_0295
    gPool2p22_pool22_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0300 : BasePool := (.node gPool2p22_pool22_part_0292
    gPool2p22_pool22_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0301 : BasePool := (.leaf ⟨((-765, 2646, -5178), (1530,
    -4947, -2754), (-5610, -1710, -45)),
    0, 6, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0302 : BasePool := (.leaf ⟨((2335, -4120, -3460), (40,
    3785,
    -4480), (5380, 1760, 1535)), 4, 0,
    14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0303 : BasePool := (.node gPool2p22_pool22_part_0301
    gPool2p22_pool22_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0304 : BasePool := (.leaf ⟨((627, -5814, 450), (-4230,
    -765,
    -3990), (4014, 102, -4275)), 0, 1,
    2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0305 : BasePool := (.leaf ⟨((-333, 1206, -5730), (2250,
    5325, 990), (5406, -2142, -765)), 0, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0306 : BasePool := (.node gPool2p22_pool22_part_0304
    gPool2p22_pool22_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0307 : BasePool := (.node gPool2p22_pool22_part_0303
    gPool2p22_pool22_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0308 : BasePool := (.leaf ⟨((3651, -4482, 990), (18,
    -1251,
    -5730), (4590, 3570, -765)), 0, 1, 16,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0309 : BasePool := (.leaf ⟨((765, 5670, -1290), (5814,
    -723,
    270), (102, -1314, -5715)), 0, 1, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0310 : BasePool := (.node gPool2p22_pool22_part_0308
    gPool2p22_pool22_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0311 : BasePool := (.leaf ⟨((-3315, 3330, -3510), (-2754,
    -4797, -1950), (-3978, 546, 4275)), 0, 1, 18,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0312 : BasePool := (.leaf ⟨((3843, 3990, -1926), (426,
    2205,
    5418), (4410, -3690, 1155)), 0, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0313 : BasePool := (.node gPool2p22_pool22_part_0311
    gPool2p22_pool22_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0314 : BasePool := (.node gPool2p22_pool22_part_0310
    gPool2p22_pool22_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0315 : BasePool := (.node gPool2p22_pool22_part_0307
    gPool2p22_pool22_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0316 : BasePool := (.node gPool2p22_pool22_part_0300
    gPool2p22_pool22_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0317 : BasePool := (.node gPool2p22_pool22_part_0285
    gPool2p22_pool22_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0318 : BasePool := (.leaf ⟨((-2925, 3990, -3150), (-1302,
    2925, 4914), (4914,
    3150, -573)), 0, 2, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0319 : BasePool := (.leaf ⟨((-45, 5310, 2490), (-1998,
    -2355, 4986), (5514, -810,
    1827)), 0, 2, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0320 : BasePool := (.node gPool2p22_pool22_part_0318
    gPool2p22_pool22_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0321 : BasePool := (.leaf ⟨((-1683, -5610, 306), (3894,
    -1395, -4158), (4050,
    -990, 4125)), 0, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0322 : BasePool := (.leaf ⟨((2349, 5070, 1782), (-2910,
    2835, -4230), (-4518, 810,
    3651)), 0, 2, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0323 : BasePool := (.node gPool2p22_pool22_part_0321
    gPool2p22_pool22_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0324 : BasePool := (.node gPool2p22_pool22_part_0320
    gPool2p22_pool22_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0325 : BasePool := (.leaf ⟨((-1683, 5610, 306), (-1194,
    -45,
    -5742),
    (-5490, -1710, 1155)), 0, 2, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0326 : BasePool := (.leaf ⟨((-1683, 2370, -5094), (-5406,
    765, 2142),
    (1530, 5310, 1965)), 0, 2, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0327 : BasePool := (.node gPool2p22_pool22_part_0325
    gPool2p22_pool22_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0328 : BasePool := (.leaf ⟨((1683, -1530, 5406), (-4806,
    -3315, 558),
    (2910, -4590, -2205)), 0, 3, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0329 : BasePool := (.leaf ⟨((2637, -4770, -2166), (-5166,
    -1965, -1962),
    (870, 2790, -5085)), 0, 3, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0330 : BasePool := (.node gPool2p22_pool22_part_0328
    gPool2p22_pool22_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0331 : BasePool := (.node gPool2p22_pool22_part_0327
    gPool2p22_pool22_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0332 : BasePool := (.node gPool2p22_pool22_part_0324
    gPool2p22_pool22_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0333 : BasePool := (.leaf ⟨((-2205, -3690, 3990),
    (-5418, 1155, -1926), (426, -4410, -3843)), 0, 3, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0334 : BasePool := (.leaf ⟨((1485, 210, 5670), (-5502,
    1485, 1386), (-1386, -5670, 573)), 0, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0335 : BasePool := (.node gPool2p22_pool22_part_0333
    gPool2p22_pool22_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0336 : BasePool := (.leaf ⟨((-3213, 3570, -3366),
    (-4866, -2835, 1638), (-630, 3690, 4515)), 0, 3, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0337 : BasePool := (.leaf ⟨((4275, -3510, -1950),
    (-1638, -4125, 3834), (-3666, -2250, -3987)), 0, 3, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0338 : BasePool := (.node gPool2p22_pool22_part_0336
    gPool2p22_pool22_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0339 : BasePool := (.node gPool2p22_pool22_part_0335
    gPool2p22_pool22_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0340 : BasePool := (.leaf ⟨((1395,
    -5610, -990), (-3894, -1683, 4050), (-4158, -306, -4125)), 0, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0341 : BasePool := (.leaf ⟨((4221, -3978,
    -870), (-3222, -4029, 2790), (-2490, -1530, -5085)), 0, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0342 : BasePool := (.node gPool2p22_pool22_part_0340
    gPool2p22_pool22_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0343 : BasePool := (.leaf ⟨((2835,
    3570, -3690), (-4866, 3213, -630), (1638, 3366, 4515)), 0, 4, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0344 : BasePool := (.leaf ⟨((-45, 5610,
    1710), (-1194, -1683, 5490), (5742, -306, 1155)), 0, 4, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0345 : BasePool := (.node gPool2p22_pool22_part_0343
    gPool2p22_pool22_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0346 : BasePool := (.node gPool2p22_pool22_part_0342
    gPool2p22_pool22_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0347 : BasePool := (.node gPool2p22_pool22_part_0339
    gPool2p22_pool22_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0348 : BasePool := (.node gPool2p22_pool22_part_0332
    gPool2p22_pool22_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0349 : BasePool := (.leaf ⟨((-4275, 450, -3990), (1026,
    5757, -450), (3882, -1026, -4275)), 0, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0350 : BasePool := (.leaf ⟨((4029, -3222, 2790), (-3978,
    -4221, 870), (1530, -2490, -5085)), 0, 4, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0351 : BasePool := (.node gPool2p22_pool22_part_0349
    gPool2p22_pool22_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0352 : BasePool := (.leaf ⟨((1683, -1194, 5490), (5610,
    45,
    -1710), (306, 5742, 1155)), 0, 4, 17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0353 : BasePool := (.leaf ⟨((4029, -522, 4230), (3978,
    -1629, -3990), (1530, 5610, -765)), 0, 4, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0354 : BasePool := (.node gPool2p22_pool22_part_0352
    gPool2p22_pool22_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0355 : BasePool := (.node gPool2p22_pool22_part_0351
    gPool2p22_pool22_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0356 : BasePool := (.leaf ⟨((-3645, -4302, 1614), (4590,
    -3315, 1530), (-210, 2214, 5427)), 0, 5,
    8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0357 : BasePool := (.leaf ⟨((-1485, 1386, -5502), (-5670,
    -573, 1386), (-210, 5670, 1485)), 0, 5, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0358 : BasePool := (.node gPool2p22_pool22_part_0356
    gPool2p22_pool22_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0359 : BasePool := (.leaf ⟨((-765, -5730, -990), (-3570,
    1251, -4482), (4590, 18, -3651)), 0, 5, 18,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0360 : BasePool := (.leaf ⟨((-1965, -4770, -2790),
    (-3330,
    -1341, 4638), (-4410, 3138, -2259)), 0, 6, 12,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0361 : BasePool := (.node gPool2p22_pool22_part_0359
    gPool2p22_pool22_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0362 : BasePool := (.node gPool2p22_pool22_part_0358
    gPool2p22_pool22_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0363 : BasePool := (.node gPool2p22_pool22_part_0355
    gPool2p22_pool22_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0364 : BasePool := (.leaf ⟨((2355, 3834, -3762), (-2790,
    -2637, -4434), (-4590, 3570,
    765)), 0, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0365 : BasePool := (.leaf ⟨((-1965, 4770, 2790), (3330,
    -1341, 4638), (4410, 3138, -2259)),
    0, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0366 : BasePool := (.node gPool2p22_pool22_part_0364
    gPool2p22_pool22_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0367 : BasePool := (.leaf ⟨((2355, 4734, 2538), (4590,
    -3213, 1734), (2790, 1290, -4995)),
    0, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0368 : BasePool := (.leaf ⟨((-1965, -3798, 4014), (4410,
    -3645, -1290), (3330, 2586, 4077)), 0, 6,
    13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0369 : BasePool := (.node gPool2p22_pool22_part_0367
    gPool2p22_pool22_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0370 : BasePool := (.node gPool2p22_pool22_part_0366
    gPool2p22_pool22_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0371 : BasePool := (.leaf ⟨((-765, -2646, 5178), (-1530,
    -4947, -2754), (5610, -1710,
    -45)), 0, 6, 17, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0372 : BasePool := (.leaf ⟨((-765, 5778, -654), (4590,
    1005,
    3510), (3570, -54, -4653)), 0,
    6, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0373 : BasePool := (.node gPool2p22_pool22_part_0371
    gPool2p22_pool22_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0374 : BasePool := (.leaf ⟨((-675, 4650, -3510), (-1734,
    3213, 4590), (5562, 1566, 1005)), 0,
    1, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0375 : BasePool := (.leaf ⟨((4995, -2790, 1290), (-954,
    -3747, -4410), (2922, 3546, -3645)), 0, 1, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0376 : BasePool := (.node gPool2p22_pool22_part_0374
    gPool2p22_pool22_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0377 : BasePool := (.node gPool2p22_pool22_part_0373
    gPool2p22_pool22_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0378 : BasePool := (.node gPool2p22_pool22_part_0370
    gPool2p22_pool22_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0379 : BasePool := (.node gPool2p22_pool22_part_0363
    gPool2p22_pool22_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0380 : BasePool := (.node gPool2p22_pool22_part_0348
    gPool2p22_pool22_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0381 : BasePool := (.node gPool2p22_pool22_part_0317
    gPool2p22_pool22_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0382 : BasePool := (.leaf ⟨((-765, -2370, 5310), (-5406,
    -1683, -1530), (2142, -5094, -1965)), 0, 1, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0383 : BasePool := (.leaf ⟨((1965, 5490, -630), (18,
    -675,
    -5826), (-5526, 1950, -243)), 0, 2, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0384 : BasePool := (.node gPool2p22_pool22_part_0382
    gPool2p22_pool22_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0385 : BasePool := (.leaf ⟨((-1827, 2490, -4986), (5514,
    45,
    -1998), (-810, -5310, -2355)), 0, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0386 : BasePool := (.leaf ⟨((-4131, -210, -4158), (-3570,
    -2835,
    3690), (-2142, 5130, 1869)), 0, 2, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0387 : BasePool := (.node gPool2p22_pool22_part_0385
    gPool2p22_pool22_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0388 : BasePool := (.node gPool2p22_pool22_part_0384
    gPool2p22_pool22_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0389 : BasePool := (.leaf ⟨((-333, 2250, -5406),
    (-1206, -5325, -2142), (-5730, 990, 765)), 0, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0390 : BasePool := (.leaf ⟨((1053, 5070, -2754), (-3246,
    2835, 3978), (4770, 810, 3315)), 0, 3, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0391 : BasePool := (.node gPool2p22_pool22_part_0389
    gPool2p22_pool22_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0392 : BasePool := (.leaf ⟨((-765, 990, -5730), (2142,
    -5325, -1206), (-5406, -2250, 333)), 0, 3, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0393 : BasePool := (.leaf ⟨((819, -5742, 870), (-5742,
    -669,
    990), (-870, -990, -5715)), 0, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0394 : BasePool := (.node gPool2p22_pool22_part_0392
    gPool2p22_pool22_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0395 : BasePool := (.node gPool2p22_pool22_part_0391
    gPool2p22_pool22_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0396 : BasePool := (.node gPool2p22_pool22_part_0388
    gPool2p22_pool22_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0397 : BasePool := (.leaf ⟨((-3213, -3366,
    3570), (-630, 4515, 3690), (-4866, 1638, -2835)), 0, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0398 : BasePool := (.leaf ⟨((-1965, 2142,
    -5094), (5310, -765, -2370), (-1530, -5406, -1683)), 0, 5, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0399 : BasePool := (.node gPool2p22_pool22_part_0397
    gPool2p22_pool22_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0400 : BasePool := (.leaf ⟨((2835,
    4230, -2910), (810, -3651, -4518), (-5070, 1782, -2349)), 0, 5, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0401 : BasePool := (.leaf ⟨((-1485, 5502,
    1386), (-210, -1485, 5670), (5670, 1386, 573)), 0, 5, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0402 : BasePool := (.node gPool2p22_pool22_part_0400
    gPool2p22_pool22_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0403 : BasePool := (.node gPool2p22_pool22_part_0399
    gPool2p22_pool22_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0404 : BasePool := (.leaf ⟨((-1005, -5778, -54), (-4590,
    765, 3570), (-3510, 654, -4653)), 0, 5, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0405 : BasePool := (.leaf ⟨((2205, -5418, 426), (-3690,
    -1155, 4410), (-3990, -1926, -3843)), 0, 5, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0406 : BasePool := (.node gPool2p22_pool22_part_0404
    gPool2p22_pool22_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0407 : BasePool := (.leaf ⟨((-1485, -5502, -1386), (210,
    -1485, 5670), (-5670, 1386, 573)), 0, 5, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0408 : BasePool := (.leaf ⟨((4275, -546, 3978), (-1950,
    4797, 2754), (-3510, -3330, 3315)), 0, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0409 : BasePool := (.node gPool2p22_pool22_part_0407
    gPool2p22_pool22_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0410 : BasePool := (.node gPool2p22_pool22_part_0406
    gPool2p22_pool22_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0411 : BasePool := (.node gPool2p22_pool22_part_0403
    gPool2p22_pool22_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0412 : BasePool := (.node gPool2p22_pool22_part_0396
    gPool2p22_pool22_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0413 : BasePool := (.leaf ⟨((2925, 4914, -1302), (-3150,
    573, -4914), (-3990, 3150, 2925)),
    0, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0414 : BasePool := (.leaf ⟨((-3315, 4806, -558), (1530,
    1683, 5406), (4590, 2910, -2205)), 0, 6,
    17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0415 : BasePool := (.node gPool2p22_pool22_part_0413
    gPool2p22_pool22_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0416 : BasePool := (.leaf ⟨((-3455, 1360, -4540), (4672,
    1921, -2980), (796, -5372, -2215)), 2,
    1, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0417 : BasePool := (.leaf ⟨((-4841, 1312, -3040), (3040,
    3895, -3160), (1312, -4184, -3895)), 2, 1, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0418 : BasePool := (.node gPool2p22_pool22_part_0416
    gPool2p22_pool22_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0419 : BasePool := (.node gPool2p22_pool22_part_0415
    gPool2p22_pool22_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0420 : BasePool := (.leaf ⟨((-641, 4912, 3140), (-5120,
    -1985, 2060), (2788, -2516, 4505)),
    2, 1, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0421 : BasePool := (.leaf ⟨((-5593, 476, -1700), (1724,
    257,
    -5600), (-380, -5840, -385)), 2, 1,
    10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0422 : BasePool := (.node gPool2p22_pool22_part_0420
    gPool2p22_pool22_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0423 : BasePool := (.leaf ⟨((-1847, 3304, -4480), (5096,
    2903, 40), (2240, -3880, -3785)), 2, 1,
    12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0424 : BasePool := (.leaf ⟨((-3967, 3644, 2320), (-3356,
    -4583, 1460), (2720, -340, 5185)), 2, 1, 13,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0425 : BasePool := (.node gPool2p22_pool22_part_0423
    gPool2p22_pool22_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0426 : BasePool := (.node gPool2p22_pool22_part_0422
    gPool2p22_pool22_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0427 : BasePool := (.node gPool2p22_pool22_part_0419
    gPool2p22_pool22_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0428 : BasePool := (.leaf ⟨((2905, -3740, -3460), (4964,
    2975, 952), (1148, -3400,
    4639)), 2, 2, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0429 : BasePool := (.leaf ⟨((-385, 5840, -380), (64, 385,
    5852), (5852, 380, -89)), 2, 2,
    10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0430 : BasePool := (.node gPool2p22_pool22_part_0428
    gPool2p22_pool22_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0431 : BasePool := (.leaf ⟨((-4903, 2900, 1396), (-1580,
    -4385, 3560), (2804, 2600, 4447)), 2,
    2, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0432 : BasePool := (.leaf ⟨((-5473, 1820, -1064), (-1820,
    -2585, 4940), (1064, 4940, 2977)), 2, 2, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0433 : BasePool := (.node gPool2p22_pool22_part_0431
    gPool2p22_pool22_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0434 : BasePool := (.node gPool2p22_pool22_part_0430
    gPool2p22_pool22_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0435 : BasePool := (.leaf ⟨((-4543, 3200, 1876), (2000,
    -385, 5500), (3124, 4900, -793)), 2,
    2, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0436 : BasePool := (.leaf ⟨((767, -5680, -1244), (5120,
    65,
    2860), (-2756, -1460, 4967)), 2, 2, 14,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0437 : BasePool := (.node gPool2p22_pool22_part_0435
    gPool2p22_pool22_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0438 : BasePool := (.leaf ⟨((1865, -5560, -80), (5176,
    1705,
    2168), (-2032, -760, 5449)), 2, 2, 16,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0439 : BasePool := (.leaf ⟨((-425, -4760, -3400), (-5224,
    -1225, 2368), (-2632, 3200, -4151)), 2, 2, 16,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0440 : BasePool := (.node gPool2p22_pool22_part_0438
    gPool2p22_pool22_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0441 : BasePool := (.node gPool2p22_pool22_part_0437
    gPool2p22_pool22_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0442 : BasePool := (.node gPool2p22_pool22_part_0434
    gPool2p22_pool22_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0443 : BasePool := (.node gPool2p22_pool22_part_0427
    gPool2p22_pool22_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0444 : BasePool := (.node gPool2p22_pool22_part_0412
    gPool2p22_pool22_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0445 : BasePool := (.leaf ⟨((-745, -4960, 3040), (2144,
    2615, 4792),
    (-5408, 1720, 1481)), 2, 2, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0446 : BasePool := (.leaf ⟨((2975, -1240, 4900), (-4216,
    -3745, 1612),
    (2788, -4340, -2791)), 2, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0447 : BasePool := (.node gPool2p22_pool22_part_0445
    gPool2p22_pool22_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0448 : BasePool := (.leaf ⟨((991, -5780, -88), (5588,
    935,
    1516),
    (-1480, -340, 5665)), 2, 3, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0449 : BasePool := (.leaf ⟨((3007, 340, 5024), (4940,
    935,
    -3020), (-976,
    5780, 193)), 2, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0450 : BasePool := (.node gPool2p22_pool22_part_0448
    gPool2p22_pool22_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0451 : BasePool := (.node gPool2p22_pool22_part_0447
    gPool2p22_pool22_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0452 : BasePool := (.leaf ⟨((-289, 5780, 952), (2452,
    985,
    -5236),
    (-5320, 140, -2465)), 2, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0453 : BasePool := (.leaf ⟨((4351, -80, 3932), (2368,
    4735,
    -2524), (-3140,
    3460, 3545)), 2, 3, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0454 : BasePool := (.node gPool2p22_pool22_part_0452
    gPool2p22_pool22_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0455 : BasePool := (.leaf ⟨((-793, -4900, 3124), (5500,
    385,
    2000), (-1876,
    3200, 4543)), 2, 3, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0456 : BasePool := (.leaf ⟨((511, -1820, 5552), (5252,
    2585,
    364), (-2560, 4940,
    1855)), 2, 3, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0457 : BasePool := (.node gPool2p22_pool22_part_0455
    gPool2p22_pool22_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0458 : BasePool := (.node gPool2p22_pool22_part_0454
    gPool2p22_pool22_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0459 : BasePool := (.node gPool2p22_pool22_part_0451
    gPool2p22_pool22_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0460 : BasePool := (.leaf ⟨((-2905, -4660, -2060), (-916,
    -1855,
    5488), (-5012, 3040, 191)), 2, 3, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0461 : BasePool := (.leaf ⟨((-2023, 5420, 964), (-2380,
    65,
    -5360),
    (-4964, -2240, 2177)), 2, 3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0462 : BasePool := (.node gPool2p22_pool22_part_0460
    gPool2p22_pool22_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0463 : BasePool := (.leaf ⟨((1055, 3260, -4760), (5572,
    679,
    1700),
    (1496, -4828, -2975)), 2, 4, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0464 : BasePool := (.leaf ⟨((-1207, 5576, 1360), (5176,
    457,
    2720), (2480,
    1760, -5015)), 2, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0465 : BasePool := (.node gPool2p22_pool22_part_0463
    gPool2p22_pool22_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0466 : BasePool := (.node gPool2p22_pool22_part_0462
    gPool2p22_pool22_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0467 : BasePool := (.leaf ⟨((4385, -3880, 340), (-872,
    -479,
    5780),
    (-3796, -4372, -935)), 2, 4, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0468 : BasePool := (.leaf ⟨((577, 5164, 2720), (5836,
    -473,
    -340), (-80,
    2740, -5185)), 2, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0469 : BasePool := (.node gPool2p22_pool22_part_0467
    gPool2p22_pool22_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0470 : BasePool := (.leaf ⟨((-1985, -5120, 2060), (4912,
    -641, 3140),
    (-2516, 2788, 4505)), 2, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0471 : BasePool := (.leaf ⟨((2791, 1612, -4900), (-4340,
    3745, -1240), (2788,
    4216, 2975)), 2, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0472 : BasePool := (.node gPool2p22_pool22_part_0470
    gPool2p22_pool22_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0473 : BasePool := (.node gPool2p22_pool22_part_0469
    gPool2p22_pool22_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0474 : BasePool := (.node gPool2p22_pool22_part_0466
    gPool2p22_pool22_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0475 : BasePool := (.node gPool2p22_pool22_part_0459
    gPool2p22_pool22_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0476 : BasePool := (.leaf ⟨((2273, -964, 5320),
    (-2564, -5273, 140), (4760, -2380, -2465)), 2, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0477 : BasePool := (.leaf ⟨((3073, 1636, -4720),
    (3836, 2777, 3460), (3200, -4900, 385)), 2, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0478 : BasePool := (.node gPool2p22_pool22_part_0476
    gPool2p22_pool22_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0479 : BasePool := (.leaf ⟨((5185, -1580, 2240),
    (-1972, -5479, 700), (1904, -1372, -5375)), 2, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0480 : BasePool := (.leaf ⟨((2465, 3080, -4340), (952,
    -4961, -2980), (-5236, 548, -2585)), 2, 4, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0481 : BasePool := (.node gPool2p22_pool22_part_0479
    gPool2p22_pool22_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0482 : BasePool := (.node gPool2p22_pool22_part_0478
    gPool2p22_pool22_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0483 : BasePool := (.leaf ⟨((-289, 4652,
    -3560), (340, -3545, -4660), (-5848, -436, -95)), 2, 4, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0484 : BasePool := (.leaf ⟨((-4415, 2740, 2720),
    (-3860, -3047, -3196), (-80, -4196, 4097)), 2, 5, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0485 : BasePool := (.node gPool2p22_pool22_part_0483
    gPool2p22_pool22_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0486 : BasePool := (.leaf ⟨((1055, -5572,
    -1496), (-3260, 679, -4828), (4760, 1700, -2975)), 2, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0487 : BasePool := (.leaf ⟨((985, -1484, 5588),
    (4340, 3935, 280), (-3820, 4088, 1759)), 2, 5, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0488 : BasePool := (.node gPool2p22_pool22_part_0486
    gPool2p22_pool22_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0489 : BasePool := (.node gPool2p22_pool22_part_0485
    gPool2p22_pool22_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0490 : BasePool := (.node gPool2p22_pool22_part_0482
    gPool2p22_pool22_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0491 : BasePool := (.leaf ⟨((-1535,
    -1508, 5456), (5380, 1369, 1892), (-1760, 5500, 1025)), 2, 5, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0492 : BasePool := (.leaf ⟨((-4505, 1276,
    -3532), (3740, 1025, -4400), (-340, -5632, -1601)), 2, 5, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0493 : BasePool := (.node gPool2p22_pool22_part_0491
    gPool2p22_pool22_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0494 : BasePool := (.leaf ⟨((-3785,
    -2720, 3560), (-1760, -3383, -4456), (4120, -3944, 1367)), 2, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0495 : BasePool := (.leaf ⟨((-5695,
    1088, -884), (-1040, -5759, -388), (-940, -220, 5785)), 2, 6, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0496 : BasePool := (.node gPool2p22_pool22_part_0494
    gPool2p22_pool22_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0497 : BasePool := (.node gPool2p22_pool22_part_0493
    gPool2p22_pool22_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0498 : BasePool := (.leaf ⟨((-2585, 220, -5260), (-3580,
    4223, 1936), (3860, 4064, -1727)), 2, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0499 : BasePool := (.leaf ⟨((3295, -3176, 3668), (4760,
    2975, -1700), (-940, 3932, 4249)), 2, 6, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0500 : BasePool := (.node gPool2p22_pool22_part_0498
    gPool2p22_pool22_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0501 : BasePool := (.leaf ⟨((-5695, 1292, 544), (940,
    1831,
    5492), (1040, 5420, -1985)), 2, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0502 : BasePool := (.leaf ⟨((665,
    4604, -3572), (-4060, 2945, 3040), (4180, 2128, 3521)), 2, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0503 : BasePool := (.node gPool2p22_pool22_part_0501
    gPool2p22_pool22_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0504 : BasePool := (.node gPool2p22_pool22_part_0500
    gPool2p22_pool22_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0505 : BasePool := (.node gPool2p22_pool22_part_0497
    gPool2p22_pool22_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0506 : BasePool := (.node gPool2p22_pool22_part_0490
    gPool2p22_pool22_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0507 : BasePool := (.node gPool2p22_pool22_part_0475
    gPool2p22_pool22_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0508 : BasePool := (.node gPool2p22_pool22_part_0444
    gPool2p22_pool22_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0509 : BasePool := (.node gPool2p22_pool22_part_0381
    gPool2p22_pool22_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p22_pool22_part_0510 : BasePool := (.node gPool2p22_pool22_part_0254
    gPool2p22_pool22_part_0509)

/-- Generated certificate root. -/
noncomputable def pool22 : BasePool := gPool2p22_pool22_part_0510

theorem pool22_ok : poolValid 17 23 dirs17 dirs23 pool22 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
