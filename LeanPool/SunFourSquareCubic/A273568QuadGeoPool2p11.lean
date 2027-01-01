/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p11 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool11` for the quad geo pool2p11 case. -/
noncomputable abbrev gPool2p11_pool11_part_0000 : BasePool := (.leaf ⟨((4275, -2490, 3150), (450,
    -4275, -3990), (3990, 3150, -2925)), 0, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0001 : BasePool := (.leaf ⟨((45, -1710, -5610), (2490,
    5085,
    -1530), (5310, -2370, 765)), 0, 0, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0002 : BasePool := (.node gPool2p11_pool11_part_0000
    gPool2p11_pool11_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0003 : BasePool := (.leaf ⟨((5085, 2910, -270), (-2790,
    4995,
    1290), (870, -990, 5715)), 0, 0, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0004 : BasePool := (.leaf ⟨((-2925, 3150, 3990), (-3990,
    -4275, 450),
    (3150, -2490, 4275)), 0, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0005 : BasePool := (.node gPool2p11_pool11_part_0003
    gPool2p11_pool11_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0006 : BasePool := (.node gPool2p11_pool11_part_0002
    gPool2p11_pool11_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0007 : BasePool := (.leaf ⟨((4275, -3150, -2490), (-3990,
    -2925, -3150), (450, 3990, -4275)), 0, 0, 10, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0008 : BasePool := (.leaf ⟨((-4515, -1710, 3330), (3690,
    -1155,
    4410), (-630, 5490, 1965)), 0, 0, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0009 : BasePool := (.node gPool2p11_pool11_part_0007
    gPool2p11_pool11_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0010 : BasePool := (.leaf ⟨((-3315, 1530, 4590), (4770,
    1965,
    2790), (-810, 5310, -2355)), 0, 0, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0011 : BasePool := (.leaf ⟨((4125, -3510, 2250), (4050,
    4125, -990),
    (-990, 2250, 5325)), 0, 0, 16, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0012 : BasePool := (.node gPool2p11_pool11_part_0010
    gPool2p11_pool11_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0013 : BasePool := (.node gPool2p11_pool11_part_0009
    gPool2p11_pool11_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0014 : BasePool := (.node gPool2p11_pool11_part_0006
    gPool2p11_pool11_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0015 : BasePool := (.leaf ⟨((765, -3570, -4590),
    (-4230, 2835, -2910), (3990, 3690, -2205)), 0, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0016 : BasePool := (.leaf ⟨((-4275, -450, -3990),
    (2490, 4275, -3150), (3150, -3990, -2925)), 0, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0017 : BasePool := (.node gPool2p11_pool11_part_0015
    gPool2p11_pool11_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0018 : BasePool := (.leaf ⟨((4995, -2910,
    990), (2790, 5085, 870), (-1290, -270, 5715)), 0, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0019 : BasePool := (.leaf ⟨((5325, 990, -2250),
    (-2250, 4125, -3510), (990, 4050, 4125)), 0, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0020 : BasePool := (.node gPool2p11_pool11_part_0018
    gPool2p11_pool11_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0021 : BasePool := (.node gPool2p11_pool11_part_0017
    gPool2p11_pool11_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0022 : BasePool := (.leaf ⟨((1965, -4410,
    -3330), (-5490, -1155, -1710), (630, 3690, -4515)), 0, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0023 : BasePool := (.leaf ⟨((765, -2370,
    -5310), (1530, -5085, 2490), (-5610, -1710, -45)), 0, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0024 : BasePool := (.node gPool2p11_pool11_part_0022
    gPool2p11_pool11_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0025 : BasePool := (.leaf ⟨((-4385,
    3400, -1900), (2600, 425, -5240), (-2900, -4760, -1825)), 2, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0026 : BasePool := (.leaf ⟨((3145, -4760,
    -1360), (-4840, -3295, 340), (-1040, 940, -5695)), 2, 0, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0027 : BasePool := (.node gPool2p11_pool11_part_0025
    gPool2p11_pool11_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0028 : BasePool := (.node gPool2p11_pool11_part_0024
    gPool2p11_pool11_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0029 : BasePool := (.node gPool2p11_pool11_part_0021
    gPool2p11_pool11_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0030 : BasePool := (.node gPool2p11_pool11_part_0014
    gPool2p11_pool11_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0031 : BasePool := (.leaf ⟨((5225, 1760, -2000), (1760,
    1025, 5500), (2000, -5500, 385)), 2, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0032 : BasePool := (.leaf ⟨((-4895, -2840, -1540), (-760,
    -1705, 5560), (-3140, 4840, 1055)), 2, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0033 : BasePool := (.node gPool2p11_pool11_part_0031
    gPool2p11_pool11_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0034 : BasePool := (.leaf ⟨((-2975, -1700, 4760), (-4900,
    -385, -3200), (1240, -5600, -1225)), 2, 0, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0035 : BasePool := (.leaf ⟨((1865, -1480, -5360), (5560,
    415, 1820), (-80, -5660, 1535)), 2, 0, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0036 : BasePool := (.node gPool2p11_pool11_part_0034
    gPool2p11_pool11_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0037 : BasePool := (.node gPool2p11_pool11_part_0033
    gPool2p11_pool11_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0038 : BasePool := (.leaf ⟨((3815, -3740, 2420), (-2420,
    935, 5260), (-3740, -4420, -935)), 3, 0,
    2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0039 : BasePool := (.leaf ⟨((5855, 340, -40), (340,
    -5695,
    1360), (40, -1360, -5705)), 3, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0040 : BasePool := (.node gPool2p11_pool11_part_0038
    gPool2p11_pool11_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0041 : BasePool := (.leaf ⟨((-4505, -340, -3740), (3140,
    -3545, -3460), (-2060, -4660, 2905)), 3, 0, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0042 : BasePool := (.leaf ⟨((-3745, 1240, 4340), (1240,
    5705, -560), (-4340, 560, -3905)), 3, 0, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0043 : BasePool := (.node gPool2p11_pool11_part_0041
    gPool2p11_pool11_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0044 : BasePool := (.node gPool2p11_pool11_part_0040
    gPool2p11_pool11_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0045 : BasePool := (.node gPool2p11_pool11_part_0037
    gPool2p11_pool11_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0046 : BasePool := (.leaf ⟨((-95, -4660, -3560), (4940,
    1855, -2560), (3160, -3040, 3895)),
    3, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0047 : BasePool := (.leaf ⟨((5065, 2720, 1160), (2560,
    -5185, 980), (1480, -340, -5665)), 4, 0, 2,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0048 : BasePool := (.node gPool2p11_pool11_part_0046
    gPool2p11_pool11_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0049 : BasePool := (.leaf ⟨((5735, 1180, 340), (-140,
    -985,
    5780), (1220, -5660, -935)), 4, 0, 4,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0050 : BasePool := (.leaf ⟨((-2215, 5380, -740), (-340,
    -935, -5780), (-5420, -2140, 665)), 4, 0, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0051 : BasePool := (.node gPool2p11_pool11_part_0049
    gPool2p11_pool11_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0052 : BasePool := (.node gPool2p11_pool11_part_0048
    gPool2p11_pool11_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0053 : BasePool := (.leaf ⟨((-3895, -3560, 2560), (-3160,
    -95, -4940), (3040, -4660, -1855)), 4, 0,
    5, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0054 : BasePool := (.leaf ⟨((-2585, 3860, -3580), (2980,
    -2215, -4540), (-4340, -3820, -985)), 4, 0, 13,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0055 : BasePool := (.node gPool2p11_pool11_part_0053
    gPool2p11_pool11_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0056 : BasePool := (.leaf ⟨((-5665, -980, -1160), (-340,
    5185, -2720), (1480, -2560, -5065)), 4, 0,
    15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0057 : BasePool := (.leaf ⟨((-5735, 740, 980), (620,
    5785,
    -740), (-1060, -620, -5735)), 4, 0, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0058 : BasePool := (.node gPool2p11_pool11_part_0056
    gPool2p11_pool11_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0059 : BasePool := (.node gPool2p11_pool11_part_0055
    gPool2p11_pool11_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0060 : BasePool := (.node gPool2p11_pool11_part_0052
    gPool2p11_pool11_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0061 : BasePool := (.node gPool2p11_pool11_part_0045
    gPool2p11_pool11_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0062 : BasePool := (.node gPool2p11_pool11_part_0030
    gPool2p11_pool11_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0063 : BasePool := (.leaf ⟨((425, -5240, -2600), (-4760,
    -1825,
    2900), (-3400, 1900, -4385)), 4, 0, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0064 : BasePool := (.leaf ⟨((4505, 3460, -1460), (340,
    1895,
    5540),
    (3740, -4340, 1255)), 4, 0, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0065 : BasePool := (.node gPool2p11_pool11_part_0063
    gPool2p11_pool11_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0066 : BasePool := (.leaf ⟨((1485, -4410, -3570), (-210,
    3645,
    -4590), (5670, 1290, 765)), 0, 0, 1, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0067 : BasePool := (.leaf ⟨((1895, -340, -5540), (-3460,
    4505, -1460),
    (4340, 3740, 1255)), 2, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0068 : BasePool := (.node gPool2p11_pool11_part_0066
    gPool2p11_pool11_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0069 : BasePool := (.node gPool2p11_pool11_part_0065
    gPool2p11_pool11_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0070 : BasePool := (.leaf ⟨((-5185, -1360, 2380), (-80,
    -5015,
    -3040), (2740, -2720, 4415)), 2, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0071 : BasePool := (.leaf ⟨((-3785, -2720, 3560), (2240,
    -5185,
    -1580), (3880, 340, 4385)), 2, 0, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0072 : BasePool := (.node gPool2p11_pool11_part_0070
    gPool2p11_pool11_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0073 : BasePool := (.leaf ⟨((5735, -340, 1180), (-1220,
    -935,
    5660), (-140, -5780, -985)), 2, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0074 : BasePool := (.leaf ⟨((4415, -3820, -560), (3860,
    4385, 520),
    (80, -760, 5815)), 2, 0, 13, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0075 : BasePool := (.node gPool2p11_pool11_part_0073
    gPool2p11_pool11_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0076 : BasePool := (.node gPool2p11_pool11_part_0072
    gPool2p11_pool11_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0077 : BasePool := (.node gPool2p11_pool11_part_0069
    gPool2p11_pool11_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0078 : BasePool := (.leaf ⟨((865, -5540, -1720), (4580,
    -415, 3640), (-3560, -1880, 4265)), 2, 0, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0079 : BasePool := (.leaf ⟨((-5695, -940, -1040), (-340,
    -3295,
    4840), (-1360, 4760, 3145)), 2, 0, 18, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0080 : BasePool := (.node gPool2p11_pool11_part_0078
    gPool2p11_pool11_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0081 : BasePool := (.leaf ⟨((4225, -1600, -3740), (4000,
    2615, 3400), (740, -5000, 2975)), 3, 0, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0082 : BasePool := (.leaf ⟨((-935, 3740, 4420), (-2420,
    3815,
    -3740), (-5260, -2420, 935)), 3, 0, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0083 : BasePool := (.node gPool2p11_pool11_part_0081
    gPool2p11_pool11_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0084 : BasePool := (.node gPool2p11_pool11_part_0080
    gPool2p11_pool11_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0085 : BasePool := (.leaf ⟨((5065, 2720, -1160),
    (2560, -5185, -980), (-1480, 340, -5665)), 3, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0086 : BasePool := (.leaf ⟨((-4895, 3140, 760), (-1540,
    -1055, -5560), (-2840, -4840, 1705)), 3, 0, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0087 : BasePool := (.node gPool2p11_pool11_part_0085
    gPool2p11_pool11_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0088 : BasePool := (.leaf ⟨((-5215, -2060, -1720),
    (2420, -1985, -4960), (1160, -5120, 2615)), 3, 0, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0089 : BasePool := (.leaf ⟨((-1375, 5260, -2200),
    (2740, -1375, -5000), (-5000, -2200, -2135)), 3, 0, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0090 : BasePool := (.node gPool2p11_pool11_part_0088
    gPool2p11_pool11_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0091 : BasePool := (.node gPool2p11_pool11_part_0087
    gPool2p11_pool11_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0092 : BasePool := (.node gPool2p11_pool11_part_0084
    gPool2p11_pool11_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0093 : BasePool := (.node gPool2p11_pool11_part_0077
    gPool2p11_pool11_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0094 : BasePool := (.leaf ⟨((-415, -1820, -5560), (-5660,
    1535, -80), (1480, 5360, -1865)), 3, 0, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0095 : BasePool := (.leaf ⟨((-385, 5500, 2000), (-5500,
    -1025, 1760), (2000, -1760, 5225)), 3, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0096 : BasePool := (.node gPool2p11_pool11_part_0094
    gPool2p11_pool11_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0097 : BasePool := (.leaf ⟨((1985, -2420, -4960), (2060,
    5215, -1720), (5120, -1160, 2615)), 3, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0098 : BasePool := (.leaf ⟨((535, -2320, -5360), (-1360,
    5185, -2380), (5680, 1460, -65)), 3, 0, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0099 : BasePool := (.node gPool2p11_pool11_part_0097
    gPool2p11_pool11_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0100 : BasePool := (.node gPool2p11_pool11_part_0096
    gPool2p11_pool11_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0101 : BasePool := (.leaf ⟨((4135, -2860, -3020), (-1820,
    2585, -4940), (3740, 4420, 935)), 3, 0,
    13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0102 : BasePool := (.leaf ⟨((5785, -220, 940), (940,
    2585,
    -5180), (-220, 5260, 2585)), 3, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0103 : BasePool := (.node gPool2p11_pool11_part_0101
    gPool2p11_pool11_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0104 : BasePool := (.leaf ⟨((-4415, 3860, -80), (3820,
    4385,
    760), (560, 520, -5815)), 3, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0105 : BasePool := (.leaf ⟨((5185, -2380, 1360), (1460,
    -65,
    -5680), (2320, 5360, 535)), 3, 0, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0106 : BasePool := (.node gPool2p11_pool11_part_0104
    gPool2p11_pool11_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0107 : BasePool := (.node gPool2p11_pool11_part_0103
    gPool2p11_pool11_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0108 : BasePool := (.node gPool2p11_pool11_part_0100
    gPool2p11_pool11_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0109 : BasePool := (.leaf ⟨((-5695, 1360, -340), (-1360,
    -5705, -40), (-340, 40, 5855)), 3, 0, 18,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0110 : BasePool := (.leaf ⟨((4415, 2740, -2720), (2380,
    -5185, -1360), (-3040, -80, -5015)), 4, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0111 : BasePool := (.node gPool2p11_pool11_part_0109
    gPool2p11_pool11_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0112 : BasePool := (.leaf ⟨((5695, -1360, -340), (-1040,
    -3145, -4840), (940, 4760, -3295)), 4, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0113 : BasePool := (.leaf ⟨((3815, -2420, -3740), (3740,
    -935, 4420), (-2420, -5260, 935)), 4, 0, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0114 : BasePool := (.node gPool2p11_pool11_part_0112
    gPool2p11_pool11_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0115 : BasePool := (.node gPool2p11_pool11_part_0111
    gPool2p11_pool11_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0116 : BasePool := (.leaf ⟨((5185, -340, 2720), (-980,
    -5665, 1160), (2560, -1480, -5065)), 4, 0,
    7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0117 : BasePool := (.leaf ⟨((-3175, 2740, -4100), (-3260,
    -4825, -700), (-3700, 1900, 4135)), 4, 0, 7,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0118 : BasePool := (.node gPool2p11_pool11_part_0116
    gPool2p11_pool11_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0119 : BasePool := (.leaf ⟨((-985, 3580, 4540), (4340,
    -2585, 2980), (3820, 3860, -2215)), 4, 0, 9,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0120 : BasePool := (.leaf ⟨((1535, -5660, -80), (-1820,
    -415, -5560), (5360, 1480, -1865)), 4, 0, 15,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0121 : BasePool := (.node gPool2p11_pool11_part_0119
    gPool2p11_pool11_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0122 : BasePool := (.node gPool2p11_pool11_part_0118
    gPool2p11_pool11_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0123 : BasePool := (.node gPool2p11_pool11_part_0115
    gPool2p11_pool11_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0124 : BasePool := (.node gPool2p11_pool11_part_0108
    gPool2p11_pool11_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0125 : BasePool := (.node gPool2p11_pool11_part_0093
    gPool2p11_pool11_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0126 : BasePool := (.node gPool2p11_pool11_part_0062
    gPool2p11_pool11_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0127 : BasePool := (.leaf ⟨((2665, -4720, 2240), (1040,
    -1985, -5420), (5120, 2860, -65)), 4, 0, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0128 : BasePool := (.leaf ⟨((4029, -3978, 1530), (522,
    -1629,
    -5610), (4230, 3990, -765)), 0, 1, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0129 : BasePool := (.node gPool2p11_pool11_part_0127
    gPool2p11_pool11_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0130 : BasePool := (.leaf ⟨((-819, 4758, 3330), (3558,
    3069,
    -3510), (-4590, 1530, -3315)), 0, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0131 : BasePool := (.leaf ⟨((2835, -5070, -810), (3246,
    1053, 4770),
    (-3978, -2754, 3315)), 0, 1, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0132 : BasePool := (.node gPool2p11_pool11_part_0130
    gPool2p11_pool11_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0133 : BasePool := (.node gPool2p11_pool11_part_0129
    gPool2p11_pool11_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0134 : BasePool := (.leaf ⟨((675, 1950, 5490), (-1614,
    5373, -1710), (-5598, -1314, 1155)), 0, 1, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0135 : BasePool := (.leaf ⟨((-5661, 102, -1530), (-1398,
    2061, 5310), (630, 5490, -1965)), 0, 1, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0136 : BasePool := (.node gPool2p11_pool11_part_0134
    gPool2p11_pool11_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0137 : BasePool := (.leaf ⟨((-5661, 1302, -810), (-102,
    -3411, -4770), (-1530, -4590, 3315)), 0, 1, 18, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0138 : BasePool := (.leaf ⟨((-4077, -1290, 4014), (2586,
    3645, 3798), (-3330, 4410, -1965)), 0, 2, 5, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0139 : BasePool := (.node gPool2p11_pool11_part_0137
    gPool2p11_pool11_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0140 : BasePool := (.node gPool2p11_pool11_part_0136
    gPool2p11_pool11_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0141 : BasePool := (.node gPool2p11_pool11_part_0133
    gPool2p11_pool11_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0142 : BasePool := (.leaf ⟨((-5085,
    -1710, 2370), (-2718, 4515, -2574), (-1074, -3330, -4707)), 0, 2, 8, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0143 : BasePool := (.leaf ⟨((1395,
    -5610, 990), (-5082, -765, 2826), (-2574, -1530, -5043)), 0, 3, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0144 : BasePool := (.node gPool2p11_pool11_part_0142
    gPool2p11_pool11_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0145 : BasePool := (.leaf ⟨((-4947, 1530, -2754), (-54,
    5085, 2922), (3150, 2490, -4275)), 0, 3, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0146 : BasePool := (.leaf ⟨((-5661, 1530, -102), (-630,
    -1965, 5490), (1398, 5310, 2061)), 0, 3, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0147 : BasePool := (.node gPool2p11_pool11_part_0145
    gPool2p11_pool11_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0148 : BasePool := (.node gPool2p11_pool11_part_0144
    gPool2p11_pool11_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0149 : BasePool := (.leaf ⟨((-4275, 2490, 3150), (-3462,
    45,
    -4734), (-2034, -5310, 1437)), 0, 3, 13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0150 : BasePool := (.leaf ⟨((3213, -1290, -4734), (1734,
    -4995, 2538), (-4590, -2790, -2355)), 0, 3, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0151 : BasePool := (.node gPool2p11_pool11_part_0149
    gPool2p11_pool11_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0152 : BasePool := (.leaf ⟨((-1965, 5526, -18), (630,
    243,
    5826), (5490, 1950, -675)), 0, 6, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0153 : BasePool := (.leaf ⟨((4515, -3690, -630), (-3690,
    -4221, -1722), (630, 1722, -5571)), 0, 6, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0154 : BasePool := (.node gPool2p11_pool11_part_0152
    gPool2p11_pool11_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0155 : BasePool := (.node gPool2p11_pool11_part_0151
    gPool2p11_pool11_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0156 : BasePool := (.node gPool2p11_pool11_part_0148
    gPool2p11_pool11_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0157 : BasePool := (.node gPool2p11_pool11_part_0141
    gPool2p11_pool11_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0158 : BasePool := (.leaf ⟨((5805, 774, 318), (-810,
    5757,
    774), (-210, -810, 5805)), 0, 6,
    13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0159 : BasePool := (.leaf ⟨((2205, -5418, -426), (-3690,
    -1155, -4410), (3990, 1926, -3843)), 0, 6, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0160 : BasePool := (.node gPool2p11_pool11_part_0158
    gPool2p11_pool11_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0161 : BasePool := (.leaf ⟨((-1005, 5562, -1566), (3510,
    -675, -4650), (-4590, -1734, -3213)), 0, 6,
    15, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0162 : BasePool := (.leaf ⟨((5715, -1290, 270), (990,
    4995,
    2910), (-870, -2790, 5085)), 0, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0163 : BasePool := (.node gPool2p11_pool11_part_0161
    gPool2p11_pool11_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0164 : BasePool := (.node gPool2p11_pool11_part_0160
    gPool2p11_pool11_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0165 : BasePool := (.leaf ⟨((-5185, -2380, 1360), (-2740,
    4415, -2720), (80, -3040, -5015)), 2, 0,
    1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0166 : BasePool := (.leaf ⟨((1025, -5500, -1760), (5500,
    385, 2000), (-1760, -2000, 5225)), 2, 0, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0167 : BasePool := (.node gPool2p11_pool11_part_0165
    gPool2p11_pool11_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0168 : BasePool := (.leaf ⟨((425, -5800, 760), (3400,
    865,
    4700), (-4760, 100, 3425)), 2, 0, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0169 : BasePool := (.leaf ⟨((5185, -80, -2740), (-1360,
    5015, -2720), (2380, 3040, 4415)), 2, 0, 17, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0170 : BasePool := (.node gPool2p11_pool11_part_0168
    gPool2p11_pool11_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0171 : BasePool := (.node gPool2p11_pool11_part_0167
    gPool2p11_pool11_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0172 : BasePool := (.node gPool2p11_pool11_part_0164
    gPool2p11_pool11_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0173 : BasePool := (.leaf ⟨((4135, -700, -4100), (1900,
    -4825, 2740), (-3700, -3260,
    -3175)), 3, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0174 : BasePool := (.leaf ⟨((-425, -3400, -4760), (-5800,
    865, -100), (760, 4700, -3425)),
    3, 0, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0175 : BasePool := (.node gPool2p11_pool11_part_0173
    gPool2p11_pool11_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0176 : BasePool := (.leaf ⟨((1025, -1760, -5500), (-1760,
    5225, -2000), (5500, 2000, 385)),
    3, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0177 : BasePool := (.leaf ⟨((665, -5420, -2140), (-740,
    -2215, 5380), (-5780, -340, -935)), 3, 0,
    9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0178 : BasePool := (.node gPool2p11_pool11_part_0176
    gPool2p11_pool11_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0179 : BasePool := (.node gPool2p11_pool11_part_0175
    gPool2p11_pool11_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0180 : BasePool := (.leaf ⟨((-1895, 4340, 3460), (5540,
    1255, 1460), (340, 3740, -4505)),
    3, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0181 : BasePool := (.leaf ⟨((1705, -4840, -2840), (5560,
    1055, 1540), (-760, -3140, 4895)), 3, 0,
    11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0182 : BasePool := (.node gPool2p11_pool11_part_0180
    gPool2p11_pool11_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0183 : BasePool := (.leaf ⟨((-2615, -1720, 4960), (-1160,
    -5215, -2420), (5120, -2060, 1985)),
    3, 0, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0184 : BasePool := (.leaf ⟨((-5215, -140, -2680), (-2380,
    -2465, 4760), (-1240, 5320, 2135)), 3,
    0, 13, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0185 : BasePool := (.node gPool2p11_pool11_part_0183
    gPool2p11_pool11_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0186 : BasePool := (.node gPool2p11_pool11_part_0182
    gPool2p11_pool11_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0187 : BasePool := (.node gPool2p11_pool11_part_0179
    gPool2p11_pool11_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0188 : BasePool := (.node gPool2p11_pool11_part_0172
    gPool2p11_pool11_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0189 : BasePool := (.node gPool2p11_pool11_part_0157
    gPool2p11_pool11_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0190 : BasePool := (.leaf ⟨((-5015, 2480, -1760), (1360,
    4865, 2980), (2720, 2140, -4735)), 3, 0, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0191 : BasePool := (.leaf ⟨((-5695, 340, -1360), (340,
    5855,
    40), (1360, -40, -5705)), 3, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0192 : BasePool := (.node gPool2p11_pool11_part_0190
    gPool2p11_pool11_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0193 : BasePool := (.leaf ⟨((-1025, 3740, 4400), (-3740,
    2975,
    -3400), (-4400, -3400, 1865)), 4, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0194 : BasePool := (.leaf ⟨((5705, 1240, -560), (1240,
    -3745, 4340),
    (560, -4340, -3905)), 4, 0, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0195 : BasePool := (.node gPool2p11_pool11_part_0193
    gPool2p11_pool11_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0196 : BasePool := (.node gPool2p11_pool11_part_0192
    gPool2p11_pool11_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0197 : BasePool := (.leaf ⟨((1985, -2060, -5120), (-2420,
    -5215, 1160), (-4960, 1720, -2615)), 4, 0, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0198 : BasePool := (.leaf ⟨((-1705, 760, 5560), (2840,
    -4895,
    1540), (4840, 3140, 1055)), 4, 0, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0199 : BasePool := (.node gPool2p11_pool11_part_0197
    gPool2p11_pool11_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0200 : BasePool := (.leaf ⟨((4415, 3820, -560), (-3860,
    4385,
    -520), (80, 760, 5815)), 4, 0, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0201 : BasePool := (.leaf ⟨((2905, -4660, 2060), (3460,
    3545, 3140),
    (-3740, -340, 4505)), 4, 0, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0202 : BasePool := (.node gPool2p11_pool11_part_0200
    gPool2p11_pool11_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0203 : BasePool := (.node gPool2p11_pool11_part_0199
    gPool2p11_pool11_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0204 : BasePool := (.node gPool2p11_pool11_part_0196
    gPool2p11_pool11_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0205 : BasePool := (.leaf ⟨((2465, -3080, -4340),
    (-4760, -3415, -280), (-2380, 3640, -3935)), 4, 0, 17, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0206 : BasePool := (.leaf ⟨((-5043, -2574, 1530),
    (990, 1395, 5610), (-2826, 5082, -765)), 0, 1, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0207 : BasePool := (.node gPool2p11_pool11_part_0205
    gPool2p11_pool11_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0208 : BasePool := (.leaf ⟨((-3069, 4758, -1530),
    (3558, 819, -4590), (-3510, -3330, -3315)), 0, 1, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0209 : BasePool := (.leaf ⟨((-3069, 4758, 1530), (3558,
    819, 4590), (3510, 3330, -3315)), 0, 1, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0210 : BasePool := (.node gPool2p11_pool11_part_0208
    gPool2p11_pool11_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0211 : BasePool := (.node gPool2p11_pool11_part_0207
    gPool2p11_pool11_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0212 : BasePool := (.leaf ⟨((5043, -2826, 990),
    (-1530, -765, 5610), (-2574, -5082, -1395)), 0, 1, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0213 : BasePool := (.leaf ⟨((-1827, 5514, 810), (2490,
    45, 5310), (4986, 1998, -2355)), 0, 1, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0214 : BasePool := (.node gPool2p11_pool11_part_0212
    gPool2p11_pool11_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0215 : BasePool := (.leaf ⟨((5325, 2250, -990), (2394,
    -5283, 870), (-558, -1194, -5715)), 0, 1, 10, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0216 : BasePool := (.leaf ⟨((-3987, 3834, -1950), (-2250,
    -4125, -3510), (-3666, -1638, 4275)), 0, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0217 : BasePool := (.node gPool2p11_pool11_part_0215
    gPool2p11_pool11_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0218 : BasePool := (.node gPool2p11_pool11_part_0214
    gPool2p11_pool11_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0219 : BasePool := (.node gPool2p11_pool11_part_0211
    gPool2p11_pool11_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0220 : BasePool := (.node gPool2p11_pool11_part_0204
    gPool2p11_pool11_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0221 : BasePool := (.leaf ⟨((4419, 3570, -1458), (2370,
    -765, 5310), (3042, -4590, -2019)), 0, 2, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0222 : BasePool := (.leaf ⟨((1251, -3570, -4482), (-5730,
    -765, -990), (18, 4590, -3651)), 0, 2, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0223 : BasePool := (.node gPool2p11_pool11_part_0221
    gPool2p11_pool11_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0224 : BasePool := (.leaf ⟨((1629, -3990, -3978), (-5610,
    -765, -1530), (522, 4230, -4029)), 0, 2, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0225 : BasePool := (.leaf ⟨((4557, -3150, 1926), (-126,
    2925, 5082), (-3690, -3990, 2205)), 0, 2, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0226 : BasePool := (.node gPool2p11_pool11_part_0224
    gPool2p11_pool11_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0227 : BasePool := (.node gPool2p11_pool11_part_0223
    gPool2p11_pool11_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0228 : BasePool := (.leaf ⟨((5715, 1290, 270), (102, 765,
    -5814), (-1314, 5670, 723)), 0, 2, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0229 : BasePool := (.leaf ⟨((-1341, -1290, 5562), (5610,
    765, 1530), (-1062, 5670, 1059)), 0, 2, 11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0230 : BasePool := (.node gPool2p11_pool11_part_0228
    gPool2p11_pool11_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0231 : BasePool := (.leaf ⟨((-3213, 4590, -1734), (4734,
    2355, -2538), (-1290, -2790, -4995)), 0, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0232 : BasePool := (.leaf ⟨((-2403, 4650, 2646), (-4854,
    -675, -3222), (-2250, -3510, 4125)), 0, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0233 : BasePool := (.node gPool2p11_pool11_part_0231
    gPool2p11_pool11_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0234 : BasePool := (.node gPool2p11_pool11_part_0230
    gPool2p11_pool11_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0235 : BasePool := (.node gPool2p11_pool11_part_0227
    gPool2p11_pool11_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0236 : BasePool := (.leaf ⟨((-3987, -1950, 3834), (-3666,
    4275, -1638), (-2250, -3510, -4125)), 0,
    2, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0237 : BasePool := (.leaf ⟨((1683, -5490, 1194), (-306,
    1155, 5742), (-5610, -1710, 45)), 0, 2, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0238 : BasePool := (.node gPool2p11_pool11_part_0236
    gPool2p11_pool11_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0239 : BasePool := (.leaf ⟨((-4131, 3570, 2142), (3570,
    1485, 4410), (2142, 4410, -3219)), 0, 2, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0240 : BasePool := (.leaf ⟨((2355, -2790, -4590), (-2538,
    -4995, 1734), (-4734, 1290, -3213)), 0, 3, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0241 : BasePool := (.node gPool2p11_pool11_part_0239
    gPool2p11_pool11_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0242 : BasePool := (.node gPool2p11_pool11_part_0238
    gPool2p11_pool11_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0243 : BasePool := (.leaf ⟨((-1005, 3510, 4590), (5562,
    -675, 1734), (1566, 4650, -3213)),
    0, 3, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0244 : BasePool := (.leaf ⟨((1395, -990, -5610), (-4158,
    -4125, -306), (-3894, 4050, -1683)), 0, 3,
    1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0245 : BasePool := (.node gPool2p11_pool11_part_0243
    gPool2p11_pool11_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0246 : BasePool := (.leaf ⟨((-5043, -1530, 2574), (2826,
    -765, 5082), (-990, 5610, 1395)), 0, 3,
    3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0247 : BasePool := (.leaf ⟨((1053, -5070, -2754), (3246,
    2835, -3978), (4770, -810, 3315)), 0, 3, 4,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0248 : BasePool := (.node gPool2p11_pool11_part_0246
    gPool2p11_pool11_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0249 : BasePool := (.node gPool2p11_pool11_part_0245
    gPool2p11_pool11_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0250 : BasePool := (.node gPool2p11_pool11_part_0242
    gPool2p11_pool11_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0251 : BasePool := (.node gPool2p11_pool11_part_0235
    gPool2p11_pool11_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0252 : BasePool := (.node gPool2p11_pool11_part_0220
    gPool2p11_pool11_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0253 : BasePool := (.node gPool2p11_pool11_part_0189
    gPool2p11_pool11_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0254 : BasePool := (.node gPool2p11_pool11_part_0126
    gPool2p11_pool11_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0255 : BasePool := (.leaf ⟨((4125, -990, -4050),
    (1458, -4995, 2706), (-3906, -2910, -3267)), 0, 3, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0256 : BasePool := (.leaf ⟨((2355, -5310, 810), (-1998,
    -45, 5514), (-4986, -2490, -1827)), 0, 3, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0257 : BasePool := (.node gPool2p11_pool11_part_0255
    gPool2p11_pool11_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0258 : BasePool := (.leaf ⟨((-4125, -990, -4050),
    (-4158, 1395, 3894), (306, 5610, -1683)), 0, 3, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0259 : BasePool := (.leaf ⟨((5757, -810, 774), (774,
    5805,
    318), (-810, -210, 5805)), 0, 3, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0260 : BasePool := (.node gPool2p11_pool11_part_0258
    gPool2p11_pool11_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0261 : BasePool := (.node gPool2p11_pool11_part_0257
    gPool2p11_pool11_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0262 : BasePool := (.leaf ⟨((-1965, 5310, -1530),
    (-5490, -2061, -102), (-630, 1398, 5661)), 0, 6, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0263 : BasePool := (.leaf ⟨((-45, 2754, 5178), (1710,
    -4947, 2646), (5610, 1530, -765)), 0, 6, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0264 : BasePool := (.node gPool2p11_pool11_part_0262
    gPool2p11_pool11_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0265 : BasePool := (.leaf ⟨((-4275, -102, -4014), (-3990,
    765, 4230), (450, 5814, -627)), 0, 6, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0266 : BasePool := (.leaf ⟨((-1965, 2142, 5094), (5310,
    -765,
    2370), (1530, 5406, -1683)), 0, 6, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0267 : BasePool := (.node gPool2p11_pool11_part_0265
    gPool2p11_pool11_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0268 : BasePool := (.node gPool2p11_pool11_part_0264
    gPool2p11_pool11_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0269 : BasePool := (.node gPool2p11_pool11_part_0261
    gPool2p11_pool11_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0270 : BasePool := (.leaf ⟨((-1965, 5166,
    1962), (4770, 2637, -2166), (-2790, 870, -5085)), 0, 6, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0271 : BasePool := (.leaf ⟨((-1965, -2790,
    4770), (4410, 2259, 3138), (-3330, 4638, 1341)), 0, 6, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0272 : BasePool := (.node gPool2p11_pool11_part_0270
    gPool2p11_pool11_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0273 : BasePool := (.leaf ⟨((-5705, 40,
    -1360), (-40, 5855, 340), (1360, 340, -5695)), 2, 0, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0274 : BasePool := (.leaf ⟨((-2215, 4540, -2980),
    (3820, -985, -4340), (-3860, -3580, -2585)), 3, 0, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0275 : BasePool := (.node gPool2p11_pool11_part_0273
    gPool2p11_pool11_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0276 : BasePool := (.node gPool2p11_pool11_part_0272
    gPool2p11_pool11_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0277 : BasePool := (.leaf ⟨((4865,
    -320, 3260), (-3040, -2615, 4280), (1220, -5240, -2335)), 3, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0278 : BasePool := (.leaf ⟨((4225, 740,
    -4000), (-3740, 2975, -3400), (1600, 5000, 2615)), 4, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0279 : BasePool := (.node gPool2p11_pool11_part_0277
    gPool2p11_pool11_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0280 : BasePool := (.leaf ⟨((-333,
    1206, 5730), (2250, 5325, -990), (-5406, 2142, -765)), 0, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0281 : BasePool := (.leaf ⟨((-5373, -1314,
    -1950), (1710, 1155, -5490), (1614, -5598, -675)), 0, 1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0282 : BasePool := (.node gPool2p11_pool11_part_0280
    gPool2p11_pool11_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0283 : BasePool := (.node gPool2p11_pool11_part_0279
    gPool2p11_pool11_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0284 : BasePool := (.node gPool2p11_pool11_part_0276
    gPool2p11_pool11_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0285 : BasePool := (.node gPool2p11_pool11_part_0269
    gPool2p11_pool11_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0286 : BasePool := (.leaf ⟨((-2397, 2754, 4590), (-270,
    -5085, 2910), (5346, 978, 2205)), 0, 1, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0287 : BasePool := (.leaf ⟨((2349, 1782, -5070), (-4518,
    3651, -810), (2910, 4230, 2835)), 0, 1, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0288 : BasePool := (.node gPool2p11_pool11_part_0286
    gPool2p11_pool11_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0289 : BasePool := (.leaf ⟨((1155, -4410, -3690), (-1926,
    -3843, 3990), (-5418, 426, -2205)), 0, 1, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0290 : BasePool := (.leaf ⟨((-5085, 870, 2790), (2166,
    -2637, 4770), (1962, 5166, 1965)), 0, 1, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0291 : BasePool := (.node gPool2p11_pool11_part_0289
    gPool2p11_pool11_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0292 : BasePool := (.node gPool2p11_pool11_part_0288
    gPool2p11_pool11_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0293 : BasePool := (.leaf ⟨((1485, -5670, -210), (1386,
    573,
    -5670), (5502, 1386, 1485)), 0, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0294 : BasePool := (.leaf ⟨((-5661, -1530, 102), (810,
    -3315, -4770), (1302, -4590, 3411)), 0, 2, 2, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0295 : BasePool := (.node gPool2p11_pool11_part_0293
    gPool2p11_pool11_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0296 : BasePool := (.leaf ⟨((4707, 2370, -2574), (-1074,
    5085, 2718), (3330, -1710, 4515)), 0, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0297 : BasePool := (.leaf ⟨((4557, 3150, 1926), (126,
    2925,
    -5082), (-3690, 3990, 2205)), 0, 2, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0298 : BasePool := (.node gPool2p11_pool11_part_0296
    gPool2p11_pool11_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0299 : BasePool := (.node gPool2p11_pool11_part_0295
    gPool2p11_pool11_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0300 : BasePool := (.node gPool2p11_pool11_part_0292
    gPool2p11_pool11_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0301 : BasePool := (.leaf ⟨((5715, -990, 870), (-558,
    -5325,
    -2394), (1194, 2250, -5283)), 0, 2, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0302 : BasePool := (.leaf ⟨((675, -5490, -1950), (-18,
    -1965, 5526), (-5826, -630, -243)), 0, 2, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0303 : BasePool := (.node gPool2p11_pool11_part_0301
    gPool2p11_pool11_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0304 : BasePool := (.leaf ⟨((4275, 2490, -3150), (-2922,
    5085, 54), (2754, 1530, 4947)), 0, 2, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0305 : BasePool := (.leaf ⟨((5229, -1290, 2322), (-1290,
    -5715, -270), (2322, -270, -5379)), 0, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0306 : BasePool := (.node gPool2p11_pool11_part_0304
    gPool2p11_pool11_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0307 : BasePool := (.node gPool2p11_pool11_part_0303
    gPool2p11_pool11_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0308 : BasePool := (.leaf ⟨((-5757, 450, -1026), (-1026,
    -4275, 3882), (-450, 3990, 4275)), 0, 2, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0309 : BasePool := (.leaf ⟨((-5661, -630, -1398), (1530,
    -1965, -5310), (102, -5490, 2061)), 0, 2, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0310 : BasePool := (.node gPool2p11_pool11_part_0308
    gPool2p11_pool11_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0311 : BasePool := (.leaf ⟨((723, -270, -5814), (-1314,
    -5715, 102), (-5670, 1290, -765)), 0, 3, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0312 : BasePool := (.leaf ⟨((5283, 2250, -1194), (2394,
    -5325, 558), (-870, -990, -5715)), 0, 3, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0313 : BasePool := (.node gPool2p11_pool11_part_0311
    gPool2p11_pool11_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0314 : BasePool := (.node gPool2p11_pool11_part_0310
    gPool2p11_pool11_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0315 : BasePool := (.node gPool2p11_pool11_part_0307
    gPool2p11_pool11_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0316 : BasePool := (.node gPool2p11_pool11_part_0300
    gPool2p11_pool11_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0317 : BasePool := (.node gPool2p11_pool11_part_0285
    gPool2p11_pool11_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0318 : BasePool := (.leaf ⟨((2835, -3978, -3246), (810,
    -3315, 4770), (-5070,
    -2754, -1053)), 0, 6, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0319 : BasePool := (.leaf ⟨((-675, -1734, 5562), (4650,
    3213, 1566), (-3510, 4590,
    1005)), 0, 6, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0320 : BasePool := (.node gPool2p11_pool11_part_0318
    gPool2p11_pool11_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0321 : BasePool := (.leaf ⟨((5085, 1074, 2718), (-2370,
    4707, 2574), (-1710, -3330,
    4515)), 0, 6, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0322 : BasePool := (.leaf ⟨((1395, -3894, -4158), (5610,
    1683, 306), (990, -4050, 4125)),
    0, 6, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0323 : BasePool := (.node gPool2p11_pool11_part_0321
    gPool2p11_pool11_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0324 : BasePool := (.node gPool2p11_pool11_part_0320
    gPool2p11_pool11_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0325 : BasePool := (.leaf ⟨((3645, 2922, -3546), (-1290,
    4995, 2790), (4410, -954,
    3747)), 0, 6, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0326 : BasePool := (.leaf ⟨((-3315, 2214, -4302), (1530,
    5427, 1614), (4590, -210,
    -3645)), 0, 6, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0327 : BasePool := (.node gPool2p11_pool11_part_0325
    gPool2p11_pool11_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0328 : BasePool := (.leaf ⟨((5479, 1972, -700), (1580,
    -5185, -2240), (-1372,
    1904, -5375)), 2, 1, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0329 : BasePool := (.leaf ⟨((-5471, 1972, -760), (2060,
    4505, -3140), (-472, -3196,
    -4895)), 2, 1, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0330 : BasePool := (.node gPool2p11_pool11_part_0328
    gPool2p11_pool11_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0331 : BasePool := (.node gPool2p11_pool11_part_0327
    gPool2p11_pool11_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0332 : BasePool := (.node gPool2p11_pool11_part_0324
    gPool2p11_pool11_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0333 : BasePool := (.leaf ⟨((-4769, -1292, -3160), (3020,
    935,
    -4940), (1592, -5644, -95)), 2, 1, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0334 : BasePool := (.leaf ⟨((-4609, 1088, 3460), (2320,
    5185, 1460),
    (-2788, 2516, -4505)), 2, 1, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0335 : BasePool := (.node gPool2p11_pool11_part_0333
    gPool2p11_pool11_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0336 : BasePool := (.leaf ⟨((5159, -2788, 100), (-1700,
    -2975,
    4760), (-2212, -4216, -3425)), 2, 1, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0337 : BasePool := (.leaf ⟨((3415, -3080, -3640), (2632,
    4951,
    -1720), (3976, -632, 4265)), 2, 1, 9, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0338 : BasePool := (.node gPool2p11_pool11_part_0336
    gPool2p11_pool11_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0339 : BasePool := (.node gPool2p11_pool11_part_0335
    gPool2p11_pool11_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0340 : BasePool := (.leaf ⟨((703, -4496, -3700),
    (-5504, 703, -1900), (1900, 3700, -4135)), 2, 1, 9, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0341 : BasePool := (.leaf ⟨((2465, -2380, -4760),
    (-4172, -4121, -100), (-3304, 3428, -3425)), 2, 1, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0342 : BasePool := (.node gPool2p11_pool11_part_0340
    gPool2p11_pool11_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0343 : BasePool := (.leaf ⟨((3097, -4604,
    -1900), (-3196, -3553, 3400), (-3820, -760, -4385)), 2, 1, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0344 : BasePool := (.leaf ⟨((-2663, 3916,
    -3460), (4084, -863, -4120), (-3260, -4280, -2335)), 2, 1, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0345 : BasePool := (.node gPool2p11_pool11_part_0343
    gPool2p11_pool11_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0346 : BasePool := (.node gPool2p11_pool11_part_0342
    gPool2p11_pool11_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0347 : BasePool := (.node gPool2p11_pool11_part_0339
    gPool2p11_pool11_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0348 : BasePool := (.node gPool2p11_pool11_part_0332
    gPool2p11_pool11_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0349 : BasePool := (.leaf ⟨((-3161, 1852, 4580), (4540,
    -1055, 3560), (1948, 5464, -865)), 2, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0350 : BasePool := (.leaf ⟨((2623, -4436, -2800), (5236,
    2023, 1700), (-320, -3260, 4865)), 2, 1, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0351 : BasePool := (.node gPool2p11_pool11_part_0349
    gPool2p11_pool11_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0352 : BasePool := (.leaf ⟨((2975, 1700, -4760), (-4828,
    -679, -3260), (-1496, 5572, 1055)), 2, 1, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0353 : BasePool := (.leaf ⟨((5695, 1360, -340), (1376,
    -5695, 268), (-268, -340, -5849)), 2, 2, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0354 : BasePool := (.node gPool2p11_pool11_part_0352
    gPool2p11_pool11_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0355 : BasePool := (.node gPool2p11_pool11_part_0351
    gPool2p11_pool11_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0356 : BasePool := (.leaf ⟨((4279, 3400, -2128), (-2872,
    425, -5096), (-2800, 4760, 1975)), 2, 2, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0357 : BasePool := (.leaf ⟨((-3937, 3740, -2216), (-2140,
    935, 5380), (3784, 4420, 737)), 2, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0358 : BasePool := (.node gPool2p11_pool11_part_0356
    gPool2p11_pool11_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0359 : BasePool := (.leaf ⟨((2623, -320, -5236), (2800,
    -4865, 1700), (-4436, -3260, -2023)), 2, 2, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0360 : BasePool := (.leaf ⟨((2329, 2380, -4828), (2228,
    -5215, -1496), (-4900, -1240, -2975)), 2, 2, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0361 : BasePool := (.node gPool2p11_pool11_part_0359
    gPool2p11_pool11_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0362 : BasePool := (.node gPool2p11_pool11_part_0358
    gPool2p11_pool11_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0363 : BasePool := (.node gPool2p11_pool11_part_0355
    gPool2p11_pool11_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0364 : BasePool := (.leaf ⟨((-4639, 3560, -452), (248,
    1055,
    5764), (3580, 4540, -985)), 2, 2, 5,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0365 : BasePool := (.leaf ⟨((-4513, -3700, -584), (-3020,
    4135, -2860), (2216, -1900, -5087)), 2, 2, 6,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0366 : BasePool := (.node gPool2p11_pool11_part_0364
    gPool2p11_pool11_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0367 : BasePool := (.leaf ⟨((-4903, 1580, -2804), (2900,
    4385, -2600), (1396, -3560, -4447)), 2, 2,
    7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0368 : BasePool := (.leaf ⟨((-3367, 4580, 1444), (1820,
    -415, 5560), (4444, 3640, -1183)), 2, 2, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0369 : BasePool := (.node gPool2p11_pool11_part_0367
    gPool2p11_pool11_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0370 : BasePool := (.node gPool2p11_pool11_part_0366
    gPool2p11_pool11_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0371 : BasePool := (.leaf ⟨((-5857, -280, 124), (280,
    -3935,
    4340), (-124, 4340, 3943)), 2,
    2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0372 : BasePool := (.leaf ⟨((4415, 560, 3820), (3136,
    -3905,
    -3052), (2252, 4340, -3239)), 2, 2, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0373 : BasePool := (.node gPool2p11_pool11_part_0371
    gPool2p11_pool11_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0374 : BasePool := (.leaf ⟨((-4865, 1360, -2980), (224,
    -5185, -2732), (-3268, -2380, 4249)), 2, 3,
    2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0375 : BasePool := (.leaf ⟨((4121, -2380, -3428), (-4172,
    -2465, -3304), (-100, 4760, -3425)), 2, 3, 2,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0376 : BasePool := (.node gPool2p11_pool11_part_0374
    gPool2p11_pool11_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0377 : BasePool := (.node gPool2p11_pool11_part_0373
    gPool2p11_pool11_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0378 : BasePool := (.node gPool2p11_pool11_part_0370
    gPool2p11_pool11_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0379 : BasePool := (.node gPool2p11_pool11_part_0363
    gPool2p11_pool11_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0380 : BasePool := (.node gPool2p11_pool11_part_0348
    gPool2p11_pool11_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0381 : BasePool := (.node gPool2p11_pool11_part_0317
    gPool2p11_pool11_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0382 : BasePool := (.leaf ⟨((-4639, -3580, -248), (-452,
    985, -5764), (3560, -4540, -1055)), 2, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0383 : BasePool := (.leaf ⟨((-65, -1460, -5680), (-5716,
    -1255,
    388), (-1312, 5540, -1409)), 2, 3, 6, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0384 : BasePool := (.node gPool2p11_pool11_part_0382
    gPool2p11_pool11_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0385 : BasePool := (.leaf ⟨((-3689, 1360, 4352), (848,
    5705,
    -1064), (-4480, -40, -3785)), 2, 3, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0386 : BasePool := (.leaf ⟨((-5089, 1220, -2648), (-1148,
    -5735,
    -436), (-2680, 140, 5215)), 2, 3, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0387 : BasePool := (.node gPool2p11_pool11_part_0385
    gPool2p11_pool11_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0388 : BasePool := (.node gPool2p11_pool11_part_0384
    gPool2p11_pool11_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0389 : BasePool := (.leaf ⟨((1943, -2320, -5024),
    (-5360, 535, -2320), (1376, 5360, -1943)), 2, 3, 6, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0390 : BasePool := (.leaf ⟨((-2585, 940, 5180), (-4076,
    3295, -2632), (-3332, -4760, -799)), 2, 3, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0391 : BasePool := (.node gPool2p11_pool11_part_0389
    gPool2p11_pool11_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0392 : BasePool := (.leaf ⟨((-3017, 2680, 4256),
    (-5000, -2135, -2200), (544, -4760, 3383)), 2, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0393 : BasePool := (.leaf ⟨((-2615, -1160, 5120), (2936,
    -5065, 352), (4352, 2720, 2839)), 2, 3, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0394 : BasePool := (.node gPool2p11_pool11_part_0392
    gPool2p11_pool11_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0395 : BasePool := (.node gPool2p11_pool11_part_0391
    gPool2p11_pool11_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0396 : BasePool := (.node gPool2p11_pool11_part_0388
    gPool2p11_pool11_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0397 : BasePool := (.leaf ⟨((5735, 740,
    -980), (-476, -2975, -5032), (-1132, 5000, -2849)), 2, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0398 : BasePool := (.leaf ⟨((5375, 2240, 700),
    (784, -65, -5812), (-2212, 5420, -359)), 2, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0399 : BasePool := (.node gPool2p11_pool11_part_0397
    gPool2p11_pool11_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0400 : BasePool := (.leaf ⟨((5449, -80, 2168),
    (2032, -1865, -5176), (760, 5560, -1705)), 2, 3, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0401 : BasePool := (.leaf ⟨((-1193, -1160, 5624), (5000,
    2615, 1600), (-2824, 5120, 457)), 2, 3, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0402 : BasePool := (.node gPool2p11_pool11_part_0400
    gPool2p11_pool11_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0403 : BasePool := (.node gPool2p11_pool11_part_0399
    gPool2p11_pool11_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0404 : BasePool := (.leaf ⟨((-4097, -4100, 896),
    (3740, -4135, -1820), (1904, -700, 5503)), 2, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0405 : BasePool := (.leaf ⟨((-4505, -2060, 3140), (2516,
    1985, 4912), (-2788, 5120, -641)), 2, 3, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0406 : BasePool := (.node gPool2p11_pool11_part_0404
    gPool2p11_pool11_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0407 : BasePool := (.leaf ⟨((-5695, -340, 1360), (884,
    3545, 4588), (-1088, 4660, -3391)), 2, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0408 : BasePool := (.leaf ⟨((2839, -5120, -352), (4352,
    2615,
    -2936), (2720, 1160, 5065)), 2, 3, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0409 : BasePool := (.node gPool2p11_pool11_part_0407
    gPool2p11_pool11_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0410 : BasePool := (.node gPool2p11_pool11_part_0406
    gPool2p11_pool11_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0411 : BasePool := (.node gPool2p11_pool11_part_0403
    gPool2p11_pool11_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0412 : BasePool := (.node gPool2p11_pool11_part_0396
    gPool2p11_pool11_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0413 : BasePool := (.leaf ⟨((-5225,
    2608, -544), (-2000, -4631, -2992), (-1760, -2480, 5015)), 2, 6, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0414 : BasePool := (.leaf ⟨((4865, 1700,
    2800), (3260, -2023, -4436), (-320, 5236, -2623)), 2, 6, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0415 : BasePool := (.node gPool2p11_pool11_part_0413
    gPool2p11_pool11_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0416 : BasePool := (.leaf ⟨((1855,
    -5228, 1904), (4940, 2471, 1972), (-2560, 980, 5185)), 2, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0417 : BasePool := (.leaf ⟨((2215, -5420,
    -340), (3860, 1313, 4216), (-3820, -1816, 4063)), 2, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0418 : BasePool := (.node gPool2p11_pool11_part_0416
    gPool2p11_pool11_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0419 : BasePool := (.node gPool2p11_pool11_part_0415
    gPool2p11_pool11_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0420 : BasePool := (.leaf ⟨((-4825, 3164, -1052), (-3260,
    -4865, 320), (-700, 848, 5761)), 2, 6, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0421 : BasePool := (.leaf ⟨((3425,
    -3304, -3428), (4760, 2465, 2380), (100, -4172, 4121)), 2, 6, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0422 : BasePool := (.node gPool2p11_pool11_part_0420
    gPool2p11_pool11_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0423 : BasePool := (.leaf ⟨((5735,
    -1228, 4), (620, 2879, -5072), (1060, 4960, 2945)), 2, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0424 : BasePool := (.leaf ⟨((-4225, 1808,
    -3644), (-1600, -5569, -908), (-3740, 340, 4505)), 2, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0425 : BasePool := (.node gPool2p11_pool11_part_0423
    gPool2p11_pool11_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0426 : BasePool := (.node gPool2p11_pool11_part_0422
    gPool2p11_pool11_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0427 : BasePool := (.node gPool2p11_pool11_part_0419
    gPool2p11_pool11_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0428 : BasePool := (.leaf ⟨((-2335, 5240, -1220), (40,
    -1313, -5716), (-5380, -2284, 487)), 2, 6, 8, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0429 : BasePool := (.leaf ⟨((4735, 2368, -2524), (-80,
    4351,
    3932), (3460, -3140, 3545)), 2, 6, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0430 : BasePool := (.node gPool2p11_pool11_part_0428
    gPool2p11_pool11_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0431 : BasePool := (.leaf ⟨((985, -452, -5764), (-3580,
    -4639, -248), (-4540, 3560, -1055)), 2, 6, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0432 : BasePool := (.leaf ⟨((-5705, -656, -1192), (560,
    -5815, 520), (-1240, 392, 5719)), 2, 6, 12, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0433 : BasePool := (.node gPool2p11_pool11_part_0431
    gPool2p11_pool11_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0434 : BasePool := (.node gPool2p11_pool11_part_0430
    gPool2p11_pool11_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0435 : BasePool := (.leaf ⟨((5735, -1060, -620), (1180,
    3937, 4184), (-340, -4216, 4063)), 2, 6, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0436 : BasePool := (.leaf ⟨((-4135, -1900, 3700), (3700,
    703, 4496), (-1900, 5504, 703)), 2, 6, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0437 : BasePool := (.node gPool2p11_pool11_part_0435
    gPool2p11_pool11_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0438 : BasePool := (.leaf ⟨((-5705, -296, 1328), (1240,
    1225, 5600), (-560, 5728, -1129)), 2, 6, 13, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0439 : BasePool := (.leaf ⟨((-5215, 2648, 436), (2680,
    5089,
    1148), (140, 1220, -5735)), 2, 6, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0440 : BasePool := (.node gPool2p11_pool11_part_0438
    gPool2p11_pool11_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0441 : BasePool := (.node gPool2p11_pool11_part_0437
    gPool2p11_pool11_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0442 : BasePool := (.node gPool2p11_pool11_part_0434
    gPool2p11_pool11_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0443 : BasePool := (.node gPool2p11_pool11_part_0427
    gPool2p11_pool11_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0444 : BasePool := (.node gPool2p11_pool11_part_0412
    gPool2p11_pool11_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0445 : BasePool := (.leaf ⟨((5185, -2516, 1088), (2740,
    4825, -1900), (-80, 2188,
    5441)), 2, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0446 : BasePool := (.leaf ⟨((5185, -752, 2636), (2720,
    2111,
    -4748), (-340, 5420, 2215)),
    2, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0447 : BasePool := (.node gPool2p11_pool11_part_0445
    gPool2p11_pool11_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0448 : BasePool := (.leaf ⟨((-935, 5764, 548), (-3740,
    -1025, 4400), (4420, 352, 3839)), 2,
    6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0449 : BasePool := (.leaf ⟨((-3785, 2720, -3560), (-4448,
    -2839, 2560), (-536, 4352, 3895)), 3, 1, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0450 : BasePool := (.node gPool2p11_pool11_part_0448
    gPool2p11_pool11_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0451 : BasePool := (.node gPool2p11_pool11_part_0447
    gPool2p11_pool11_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0452 : BasePool := (.leaf ⟨((-5633, -544, 1540), (1456,
    833,
    5620), (-740, 5780, -665)), 3,
    1, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0453 : BasePool := (.leaf ⟨((-217, 5644, 1580), (-5356,
    -833, 2240), (2380, -1360, 5185)), 3, 1, 3,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0454 : BasePool := (.node gPool2p11_pool11_part_0452
    gPool2p11_pool11_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0455 : BasePool := (.leaf ⟨((1985, -5420, 1040), (5492,
    1831, -940), (544, 1292, 5695)), 3, 1, 5,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0456 : BasePool := (.leaf ⟨((2023, -5236, -1700), (4436,
    2623, -2800), (3260, -320, 4865)), 3, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0457 : BasePool := (.node gPool2p11_pool11_part_0455
    gPool2p11_pool11_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0458 : BasePool := (.node gPool2p11_pool11_part_0454
    gPool2p11_pool11_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0459 : BasePool := (.node gPool2p11_pool11_part_0451
    gPool2p11_pool11_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0460 : BasePool := (.leaf ⟨((2615, -4280, -3040), (-2888,
    -4009, 3160), (-4384, 88, -3895)),
    3, 1, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0461 : BasePool := (.leaf ⟨((4097, 3196, 2720), (-4196,
    3047, 2740), (80, -3860, 4415)), 3, 1, 15,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0462 : BasePool := (.node gPool2p11_pool11_part_0460
    gPool2p11_pool11_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0463 : BasePool := (.leaf ⟨((-4265, -1720, 3640), (632,
    4951, 3080), (-3976, 2632, -3415)), 3, 1, 15,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0464 : BasePool := (.leaf ⟨((-4063, 1816, -3820), (4216,
    1313, -3860), (-340, -5420, -2215)), 3, 1, 18,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0465 : BasePool := (.node gPool2p11_pool11_part_0463
    gPool2p11_pool11_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0466 : BasePool := (.node gPool2p11_pool11_part_0462
    gPool2p11_pool11_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0467 : BasePool := (.leaf ⟨((3553, -3196, 3400), (3196,
    -1447, -4700), (3400, 4700, 865)), 3,
    1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0468 : BasePool := (.leaf ⟨((-4961, -2980, 952), (-548,
    2585, 5236), (-3080, 4340, -2465)), 3, 2, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0469 : BasePool := (.node gPool2p11_pool11_part_0467
    gPool2p11_pool11_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0470 : BasePool := (.leaf ⟨((4415, 3040, -2380), (-3824,
    2945, -3332), (-532, 4060, 4199)), 3, 2, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0471 : BasePool := (.leaf ⟨((-935, 3740, 4420), (5764,
    1025,
    352), (-548, 4400, -3839)), 3, 2, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0472 : BasePool := (.node gPool2p11_pool11_part_0470
    gPool2p11_pool11_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0473 : BasePool := (.node gPool2p11_pool11_part_0469
    gPool2p11_pool11_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0474 : BasePool := (.node gPool2p11_pool11_part_0466
    gPool2p11_pool11_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0475 : BasePool := (.node gPool2p11_pool11_part_0459
    gPool2p11_pool11_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0476 : BasePool := (.leaf ⟨((3161, -4940, -52), (52, 95,
    -5864), (4940, 3160, 95)),
    3, 2, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0477 : BasePool := (.leaf ⟨((-5761, -320, 1052), (-848,
    4865, -3164), (-700, -3260, -4825)), 3, 2,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0478 : BasePool := (.node gPool2p11_pool11_part_0476
    gPool2p11_pool11_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0479 : BasePool := (.leaf ⟨((-4961, 3080, -548), (952,
    2465,
    5236), (2980, 4340, -2585)), 3, 2,
    11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0480 : BasePool := (.leaf ⟨((415, -3640, -4580), (3304,
    3935, -2828), (4828, -2380, 2329)), 3, 2, 16,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0481 : BasePool := (.node gPool2p11_pool11_part_0479
    gPool2p11_pool11_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0482 : BasePool := (.node gPool2p11_pool11_part_0478
    gPool2p11_pool11_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0483 : BasePool := (.leaf ⟨((4385, 340, -3880), (-3796,
    -935, -4372), (-872, 5780, -479)),
    3, 3, 3, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0484 : BasePool := (.leaf ⟨((-3455, -1360, 4540), (544,
    -5695, -1292), (4708, -340, 3481)), 3, 3, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0485 : BasePool := (.node gPool2p11_pool11_part_0483
    gPool2p11_pool11_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0486 : BasePool := (.leaf ⟨((-4513, 3640, 884), (-3640,
    -3935, -2380), (-884, -2380, 5287)), 3, 3,
    4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0487 : BasePool := (.leaf ⟨((-5215, 1240, -2380), (1496,
    -2975, -4828), (-2228, -4900, 2329)), 3, 3, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0488 : BasePool := (.node gPool2p11_pool11_part_0486
    gPool2p11_pool11_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0489 : BasePool := (.node gPool2p11_pool11_part_0485
    gPool2p11_pool11_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0490 : BasePool := (.node gPool2p11_pool11_part_0482
    gPool2p11_pool11_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0491 : BasePool := (.leaf ⟨((1727, -2000, -5236), (-5600,
    -385, -1700), (236, 5500,
    -2023)), 3, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0492 : BasePool := (.leaf ⟨((703, -1900, -5504), (3700,
    -4135, 1900), (-4496, -3700,
    703)), 3, 3, 5, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0493 : BasePool := (.node gPool2p11_pool11_part_0491
    gPool2p11_pool11_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0494 : BasePool := (.leaf ⟨((857, -5660, -1276), (-5540,
    -415, -1880), (1724, 1480,
    -5407)), 3, 3, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0495 : BasePool := (.leaf ⟨((3175, -2740, -4100), (-1004,
    4415, -3728), (4828, 2720,
    1921)), 3, 3, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0496 : BasePool := (.node gPool2p11_pool11_part_0494
    gPool2p11_pool11_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0497 : BasePool := (.node gPool2p11_pool11_part_0493
    gPool2p11_pool11_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0498 : BasePool := (.leaf ⟨((4895, 760, 3140), (-2936,
    3425,
    3748), (-1348,
    -4700, 3239)), 3, 3, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0499 : BasePool := (.leaf ⟨((4553, 3040, -2104), (-2720,
    5015, 1360), (2504, -80,
    5303)), 3, 3, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0500 : BasePool := (.node gPool2p11_pool11_part_0498
    gPool2p11_pool11_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0501 : BasePool := (.leaf ⟨((5185, 2240, -1580), (1904,
    -5375, -1372), (-1972,
    700, -5479)), 3, 3, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0502 : BasePool := (.leaf ⟨((-2975, 3740, 3400), (4964,
    2905, 1148), (-952, 3460,
    -4639)), 3, 3, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0503 : BasePool := (.node gPool2p11_pool11_part_0501
    gPool2p11_pool11_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0504 : BasePool := (.node gPool2p11_pool11_part_0500
    gPool2p11_pool11_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0505 : BasePool := (.node gPool2p11_pool11_part_0497
    gPool2p11_pool11_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0506 : BasePool := (.node gPool2p11_pool11_part_0490
    gPool2p11_pool11_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0507 : BasePool := (.node gPool2p11_pool11_part_0475
    gPool2p11_pool11_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0508 : BasePool := (.node gPool2p11_pool11_part_0444
    gPool2p11_pool11_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0509 : BasePool := (.node gPool2p11_pool11_part_0381
    gPool2p11_pool11_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p11_pool11_part_0510 : BasePool := (.node gPool2p11_pool11_part_0254
    gPool2p11_pool11_part_0509)

/-- Generated certificate root. -/
noncomputable def pool11 : BasePool := gPool2p11_pool11_part_0510

theorem pool11_ok : poolValid 17 23 dirs17 dirs23 pool11 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
