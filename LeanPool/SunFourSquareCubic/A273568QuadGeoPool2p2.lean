/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable2

/-! # Quad Geo Pool2p2 -/

@[expose] public section

namespace Sun273568.Quad.Geo2
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool2` for the quad geo pool2p2 case. -/
noncomputable abbrev gPool2p2_pool2_part_0000 : BasePool := (.leaf ⟨((-5593, -476, 1700), (1700,
    -2975, 4760), (476, 5032, 2975)), 3, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0001 : BasePool := (.leaf ⟨((-5593, -1700, -476), (476,
    -2975,
    5032), (-1700, 4760, 2975)), 4, 3, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0002 : BasePool := (.node gPool2p2_pool2_part_0000
    gPool2p2_pool2_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0003 : BasePool := (.leaf ⟨((3689, 1360, -4352), (-1360,
    -5015, -2720), (-4352, 2720, -2839)), 4, 3, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0004 : BasePool := (.leaf ⟨((-5015, 2720, -1360), (-2720,
    -2839, 4352), (1360, 4352, 3689)), 4, 6, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0005 : BasePool := (.node gPool2p2_pool2_part_0003
    gPool2p2_pool2_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0006 : BasePool := (.node gPool2p2_pool2_part_0002
    gPool2p2_pool2_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0007 : BasePool := (.leaf ⟨((-3645, 210, 4590),
    (4410, -1485, 3570), (1290, 5670, 765)), 0, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0008 : BasePool := (.leaf ⟨((-1921, 1360, 5372), (2720,
    5185, -340), (-4828, 2380, -2329)), 3, 2, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0009 : BasePool := (.node gPool2p2_pool2_part_0007
    gPool2p2_pool2_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0010 : BasePool := (.leaf ⟨((-5695, -884, 1088), (340,
    -5287, -2516), (1360, -2380, 5185)), 3, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0011 : BasePool := (.leaf ⟨((-935, 5780, 340), (340, -289,
    5848), (5780, 952, -289)), 3, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0012 : BasePool := (.node gPool2p2_pool2_part_0010
    gPool2p2_pool2_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0013 : BasePool := (.node gPool2p2_pool2_part_0009
    gPool2p2_pool2_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0014 : BasePool := (.node gPool2p2_pool2_part_0006
    gPool2p2_pool2_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0015 : BasePool := (.leaf ⟨((425, 136, -5848),
    (-3400, 4777, -136), (4760, 3400, 425)), 3, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0016 : BasePool := (.leaf ⟨((-5015, -544, -2992), (-2720,
    3383, 3944), (1360, 4760, -3145)), 4, 5, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0017 : BasePool := (.node gPool2p2_pool2_part_0015
    gPool2p2_pool2_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0018 : BasePool := (.leaf ⟨((-2975, -1700, 4760), (476,
    -5593, -1700), (5032, -476, 2975)), 2, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0019 : BasePool := (.leaf ⟨((2329, -340, -5372), (-2380,
    5185,
    -1360), (4828, 2720, 1921)), 3, 3, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0020 : BasePool := (.node gPool2p2_pool2_part_0018
    gPool2p2_pool2_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0021 : BasePool := (.node gPool2p2_pool2_part_0017
    gPool2p2_pool2_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0022 : BasePool := (.leaf ⟨((-833, 5780, 544), (5644,
    935, -1292), (-1360, 340, -5695)), 3, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0023 : BasePool := (.leaf ⟨((4505, 2788, 2516), (3740,
    -2975,
    -3400), (-340, 4216, -4063)), 3, 6, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0024 : BasePool := (.node gPool2p2_pool2_part_0022
    gPool2p2_pool2_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0025 : BasePool := (.leaf ⟨((-5695, -1088, 884), (-1360,
    5185,
    -2380), (-340, -2516, -5287)), 3, 6, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0026 : BasePool := (.leaf ⟨((-5085, -2490, 1530), (1710,
    -45,
    5610),
    (-2370, 5310, 765)), 0, 0, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0027 : BasePool := (.node gPool2p2_pool2_part_0025
    gPool2p2_pool2_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0028 : BasePool := (.node gPool2p2_pool2_part_0024
    gPool2p2_pool2_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0029 : BasePool := (.node gPool2p2_pool2_part_0021
    gPool2p2_pool2_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0030 : BasePool := (.node gPool2p2_pool2_part_0014
    gPool2p2_pool2_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0031 : BasePool := (.leaf ⟨((5215, 1240,
    2380), (-2680, 2135, 4760), (140, -5320, 2465)), 1, 0, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0032 : BasePool := (.leaf ⟨((2135, -1240, -5320),
    (-2680, -5215, 140), (-4760, 2380, -2465)), 1, 0, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0033 : BasePool := (.node gPool2p2_pool2_part_0031
    gPool2p2_pool2_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0034 : BasePool := (.leaf ⟨((-3415, 3080,
    -3640), (-4760, -2465, 2380), (-280, 4340, 3935)), 1, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0035 : BasePool := (.leaf ⟨((5065, 1480, 2560),
    (1160, -5665, 980), (2720, -340, -5185)), 1, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0036 : BasePool := (.node gPool2p2_pool2_part_0034
    gPool2p2_pool2_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0037 : BasePool := (.node gPool2p2_pool2_part_0033
    gPool2p2_pool2_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0038 : BasePool := (.leaf ⟨((5185, 2320,
    -1460), (-1360, -535, -5680), (-2380, 5360, 65)), 1, 0, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0039 : BasePool := (.leaf ⟨((4865, -3200, -700),
    (-3200, -4375, -2240), (700, 2240, -5375)), 3, 0, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0040 : BasePool := (.node gPool2p2_pool2_part_0038
    gPool2p2_pool2_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0041 : BasePool := (.leaf ⟨((-95, 3560, 4660),
    (3160, -3895, 3040), (4940, 2560, -1855)), 3, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0042 : BasePool := (.leaf ⟨((2615, -5120, 1160), (4960,
    1985, -2420), (1720, 2060, 5215)), 3, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0043 : BasePool := (.node gPool2p2_pool2_part_0041
    gPool2p2_pool2_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0044 : BasePool := (.node gPool2p2_pool2_part_0040
    gPool2p2_pool2_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0045 : BasePool := (.node gPool2p2_pool2_part_0037
    gPool2p2_pool2_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0046 : BasePool := (.leaf ⟨((1865,
    -5360, -1480), (-80, 1535, -5660), (5560, 1820, 415)), 3, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0047 : BasePool := (.leaf ⟨((-2465, -2380,
    4760), (-4340, 3935, -280), (-3080, -3640, -3415)), 4, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0048 : BasePool := (.node gPool2p2_pool2_part_0046
    gPool2p2_pool2_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0049 : BasePool := (.leaf ⟨((-5375,
    -700, 2240), (700, 4865, 3200), (-2240, 3200, -4375)), 4, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0050 : BasePool := (.leaf ⟨((-4825, 700,
    -3260), (1900, -4135, -3700), (-2740, -4100, 3175)), 4, 0, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0051 : BasePool := (.node gPool2p2_pool2_part_0049
    gPool2p2_pool2_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0052 : BasePool := (.node gPool2p2_pool2_part_0048
    gPool2p2_pool2_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0053 : BasePool := (.leaf ⟨((2615, -4000, -3400), (1600,
    4225,
    -3740), (5000, 740, 2975)), 1, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0054 : BasePool := (.leaf ⟨((5855,
    -340, -40), (-340, -5695, -1360), (40, 1360, -5705)), 1, 0, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0055 : BasePool := (.node gPool2p2_pool2_part_0053
    gPool2p2_pool2_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0056 : BasePool := (.leaf ⟨((5785,
    -620, -740), (-740, -5735, -980), (-620, 1060, -5735)), 1, 0, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0057 : BasePool := (.leaf ⟨((-5375, -2240,
    700), (-2240, 4375, -3200), (700, -3200, -4865)), 1, 0, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0058 : BasePool := (.node gPool2p2_pool2_part_0056
    gPool2p2_pool2_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0059 : BasePool := (.node gPool2p2_pool2_part_0055
    gPool2p2_pool2_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0060 : BasePool := (.node gPool2p2_pool2_part_0052
    gPool2p2_pool2_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0061 : BasePool := (.node gPool2p2_pool2_part_0045
    gPool2p2_pool2_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0062 : BasePool := (.node gPool2p2_pool2_part_0030
    gPool2p2_pool2_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0063 : BasePool := (.leaf ⟨((4505, 2060, 3140), (-3740,
    2905,
    3460), (-340, -4660, 3545)), 1, 0,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0064 : BasePool := (.leaf ⟨((-5695, 1040, -940), (1360,
    3145,
    -4760), (-340, -4840, -3295)), 1, 0, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0065 : BasePool := (.node gPool2p2_pool2_part_0063
    gPool2p2_pool2_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0066 : BasePool := (.leaf ⟨((425, -5800, -760), (3400, 865,
    -4700), (4760, -100, 3425)), 1, 0, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0067 : BasePool := (.leaf ⟨((-5735, -140, 1220), (-1180,
    -985,
    -5660), (340, -5780, 935)), 2, 0, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0068 : BasePool := (.node gPool2p2_pool2_part_0066
    gPool2p2_pool2_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0069 : BasePool := (.node gPool2p2_pool2_part_0065
    gPool2p2_pool2_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0070 : BasePool := (.leaf ⟨((4735, -80, -3460), (-3440,
    535,
    -4720), (380, 5840, 385)), 2, 0, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0071 : BasePool := (.leaf ⟨((-2335, -40, 5380), (4120,
    -3785,
    1760), (3460, 4480, 1535)), 2, 0, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0072 : BasePool := (.node gPool2p2_pool2_part_0070
    gPool2p2_pool2_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0073 : BasePool := (.leaf ⟨((-2465, 2380, 4760), (140,
    -5215,
    2680), (5320, 1240, 2135)), 2, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0074 : BasePool := (.leaf ⟨((5185, 340, 2720), (1580, 4385,
    -3560), (-2240, 3880, 3785)), 2, 0, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0075 : BasePool := (.node gPool2p2_pool2_part_0073
    gPool2p2_pool2_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0076 : BasePool := (.node gPool2p2_pool2_part_0072
    gPool2p2_pool2_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0077 : BasePool := (.node gPool2p2_pool2_part_0069
    gPool2p2_pool2_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0078 : BasePool := (.leaf ⟨((-5815, 560, 520), (-80, -4415,
    3860), (760, 3820, 4385)), 2, 0, 12,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0079 : BasePool := (.leaf ⟨((1535, -1760, -5380), (4480,
    3785,
    40), (3460, -4120, 2335)), 3, 0, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0080 : BasePool := (.node gPool2p2_pool2_part_0078
    gPool2p2_pool2_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0081 : BasePool := (.leaf ⟨((-4135, 3700, -1900), (4100,
    3175,
    -2740), (-700, -3260, -4825)), 3, 0, 10,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0082 : BasePool := (.leaf ⟨((425, 3400, 4760), (2600,
    -4385,
    2900), (5240, 1900, -1825)), 3, 0, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0083 : BasePool := (.node gPool2p2_pool2_part_0081
    gPool2p2_pool2_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0084 : BasePool := (.node gPool2p2_pool2_part_0080
    gPool2p2_pool2_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0085 : BasePool := (.leaf ⟨((-4265, -1720, 3640), (-3560,
    -865, -4580), (1880, -5540, -415)), 3, 0,
    15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0086 : BasePool := (.leaf ⟨((665, -740, -5780), (-5420,
    -2215,
    -340), (-2140, 5380, -935)), 4, 0, 4,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0087 : BasePool := (.node gPool2p2_pool2_part_0085
    gPool2p2_pool2_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0088 : BasePool := (.leaf ⟨((4865, 700, -3200), (-700,
    -5375,
    -2240), (-3200, 2240, -4375)), 4, 0,
    11, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0089 : BasePool := (.leaf ⟨((2665, 2240, -4720), (-5120,
    65,
    -2860), (-1040, 5420, 1985)), 4, 0, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0090 : BasePool := (.node gPool2p2_pool2_part_0088
    gPool2p2_pool2_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0091 : BasePool := (.node gPool2p2_pool2_part_0087
    gPool2p2_pool2_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0092 : BasePool := (.node gPool2p2_pool2_part_0084
    gPool2p2_pool2_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0093 : BasePool := (.node gPool2p2_pool2_part_0077
    gPool2p2_pool2_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0094 : BasePool := (.leaf ⟨((5185, -2740, 80), (2380, 4415,
    -3040), (1360,
    2720, 5015)), 4, 0, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0095 : BasePool := (.leaf ⟨((-3145, -1040, 4840), (-1360,
    5695, 340), (-4760, -940,
    -3295)), 4, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0096 : BasePool := (.node gPool2p2_pool2_part_0094
    gPool2p2_pool2_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0097 : BasePool := (.leaf ⟨((-3415, 4760, -280), (3080,
    2465,
    4340), (3640, 2380,
    -3935)), 1, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0098 : BasePool := (.leaf ⟨((-385, 5600, 1700), (3200,
    -1225,
    4760), (4900, 1240, -2975)),
    1, 0, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0099 : BasePool := (.node gPool2p2_pool2_part_0097
    gPool2p2_pool2_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0100 : BasePool := (.node gPool2p2_pool2_part_0096
    gPool2p2_pool2_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0101 : BasePool := (.leaf ⟨((-2215, 5420, -340), (740, 665,
    5780), (5380, 2140,
    -935)), 1, 0, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0102 : BasePool := (.leaf ⟨((-1975, -2800, 4760), (-2800,
    4865, 1700), (-4760, -1700,
    -2975)), 1, 0, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0103 : BasePool := (.node gPool2p2_pool2_part_0101
    gPool2p2_pool2_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0104 : BasePool := (.leaf ⟨((5015, -1360, 2720), (-2480,
    -4865, 2140), (1760,
    -2980, -4735)), 1, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0105 : BasePool := (.leaf ⟨((3545, -4660, 340), (3460,
    2905,
    3740), (-3140, -2060,
    4505)), 2, 0, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0106 : BasePool := (.node gPool2p2_pool2_part_0104
    gPool2p2_pool2_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0107 : BasePool := (.node gPool2p2_pool2_part_0103
    gPool2p2_pool2_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0108 : BasePool := (.node gPool2p2_pool2_part_0100
    gPool2p2_pool2_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0109 : BasePool := (.leaf ⟨((65, -2380, -5360), (-1460,
    5185,
    -2320), (5680, 1360, -535)), 2, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0110 : BasePool := (.leaf ⟨((-3935, 2380, -3640), (4340,
    2465,
    -3080),
    (280, -4760, -3415)), 2, 0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0111 : BasePool := (.node gPool2p2_pool2_part_0109
    gPool2p2_pool2_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0112 : BasePool := (.leaf ⟨((-4265, -3560, 1880), (-1720,
    -865,
    -5540), (3640, -4580, -415)), 2, 0, 8, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0113 : BasePool := (.leaf ⟨((5185, -2720, -340), (-2560,
    -5065, 1480),
    (-980, -1160, -5665)), 2, 0, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0114 : BasePool := (.node gPool2p2_pool2_part_0112
    gPool2p2_pool2_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0115 : BasePool := (.node gPool2p2_pool2_part_0111
    gPool2p2_pool2_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0116 : BasePool := (.leaf ⟨((-5215, 1160, -2420), (1720,
    -2615, -4960), (-2060, -5120, 1985)), 2, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0117 : BasePool := (.leaf ⟨((-5185, -2560, -980), (-2720,
    5065, 1160), (340, 1480, -5665)), 2, 0, 17, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0118 : BasePool := (.node gPool2p2_pool2_part_0116
    gPool2p2_pool2_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0119 : BasePool := (.leaf ⟨((-5815, 760, 80), (520, 4385,
    -3860), (-560, -3820, -4415)), 3, 0, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0120 : BasePool := (.leaf ⟨((-4895, -760, -3140), (2840,
    1705,
    -4840), (1540, -5560, -1055)), 3, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0121 : BasePool := (.node gPool2p2_pool2_part_0119
    gPool2p2_pool2_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0122 : BasePool := (.node gPool2p2_pool2_part_0118
    gPool2p2_pool2_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0123 : BasePool := (.node gPool2p2_pool2_part_0115
    gPool2p2_pool2_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0124 : BasePool := (.node gPool2p2_pool2_part_0108
    gPool2p2_pool2_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0125 : BasePool := (.node gPool2p2_pool2_part_0093
    gPool2p2_pool2_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0126 : BasePool := (.node gPool2p2_pool2_part_0062
    gPool2p2_pool2_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0127 : BasePool := (.leaf ⟨((2465, -140, -5320), (-2380,
    5215,
    -1240), (4760, 2680, 2135)), 3, 0, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0128 : BasePool := (.leaf ⟨((5855, 340, 40), (340, -5695,
    -1360), (-40, 1360, -5705)), 4, 0, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0129 : BasePool := (.node gPool2p2_pool2_part_0127
    gPool2p2_pool2_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0130 : BasePool := (.leaf ⟨((1055, -4760, -3260), (-3560,
    -3145, 3440), (-4540, 1360, -3455)), 4, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0131 : BasePool := (.leaf ⟨((-865, -4580, -3560), (-5540,
    -415, 1880), (-1720, 3640, -4265)), 4, 0, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0132 : BasePool := (.node gPool2p2_pool2_part_0130
    gPool2p2_pool2_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0133 : BasePool := (.node gPool2p2_pool2_part_0129
    gPool2p2_pool2_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0134 : BasePool := (.leaf ⟨((2585, -5180, 940), (5260,
    2585,
    -220), (-220, 940, 5785)), 4, 0, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0135 : BasePool := (.leaf ⟨((4225, -4000, 740), (-1600,
    -2615,
    -5000), (3740, 3400, -2975)), 4, 0, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0136 : BasePool := (.node gPool2p2_pool2_part_0134
    gPool2p2_pool2_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0137 : BasePool := (.leaf ⟨((3785, 4480, 40), (-1760, 1535,
    -5380), (-4120, 3460, 2335)), 4, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0138 : BasePool := (.leaf ⟨((-5815, 520, -560), (760, 4385,
    -3820), (80, -3860, -4415)), 4, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0139 : BasePool := (.node gPool2p2_pool2_part_0137
    gPool2p2_pool2_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0140 : BasePool := (.node gPool2p2_pool2_part_0136
    gPool2p2_pool2_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0141 : BasePool := (.node gPool2p2_pool2_part_0133
    gPool2p2_pool2_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0142 : BasePool := (.leaf ⟨((-2205, 2910, 4590), (5406,
    1683,
    1530), (-558, 4806, -3315)), 0, 1, 4,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0143 : BasePool := (.leaf ⟨((5805, -210, 810), (654, -2403,
    -5310), (522, 5346, -2355)), 0, 1, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0144 : BasePool := (.node gPool2p2_pool2_part_0142
    gPool2p2_pool2_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0145 : BasePool := (.leaf ⟨((-2349, 4218, 3330), (-4218,
    -3699, 1710), (3330, -1710, 4515)), 0, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0146 : BasePool := (.leaf ⟨((-5373, -1314, 1950), (1710,
    1155,
    5490), (-1614, 5598, -675)), 0, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0147 : BasePool := (.node gPool2p2_pool2_part_0145
    gPool2p2_pool2_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0148 : BasePool := (.node gPool2p2_pool2_part_0144
    gPool2p2_pool2_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0149 : BasePool := (.leaf ⟨((5715, 270, 1290), (-1314, 723,
    5670), (102, -5814, 765)), 0, 1, 8, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0150 : BasePool := (.leaf ⟨((3213, -3366, 3570), (3690,
    -1155,
    -4410), (3234, 4662, 1485)), 0, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0151 : BasePool := (.node gPool2p2_pool2_part_0149
    gPool2p2_pool2_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0152 : BasePool := (.leaf ⟨((-3213, 4866, 630), (-3570,
    -2835,
    3690), (3366, 1638, 4515)), 0, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0153 : BasePool := (.leaf ⟨((2259, -4410, 3138), (2790,
    -1965,
    -4770), (4638, 3330, 1341)), 0, 3, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0154 : BasePool := (.node gPool2p2_pool2_part_0152
    gPool2p2_pool2_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0155 : BasePool := (.node gPool2p2_pool2_part_0151
    gPool2p2_pool2_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0156 : BasePool := (.node gPool2p2_pool2_part_0148
    gPool2p2_pool2_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0157 : BasePool := (.node gPool2p2_pool2_part_0141
    gPool2p2_pool2_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0158 : BasePool := (.leaf ⟨((2835, -2910, -4230), (-642,
    -4995, 3006), (-5094, -990,
    -2733)), 0, 3, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0159 : BasePool := (.leaf ⟨((3267, -4050, -2706), (-3906,
    -4125, 1458), (-2910, 990,
    -4995)), 0, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0160 : BasePool := (.node gPool2p2_pool2_part_0158
    gPool2p2_pool2_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0161 : BasePool := (.leaf ⟨((1155, -4410, -3690), (-4662,
    1485, -3234), (3366,
    3570, -3213)), 0, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0162 : BasePool := (.leaf ⟨((-4515, -630, -3690), (-3366,
    3213, 3570), (1638, 4866,
    -2835)), 0, 4, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0163 : BasePool := (.node gPool2p2_pool2_part_0161
    gPool2p2_pool2_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0164 : BasePool := (.node gPool2p2_pool2_part_0160
    gPool2p2_pool2_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0165 : BasePool := (.leaf ⟨((3645, -4410, 1290), (-3546,
    -3747, -2790),
    (2922, 954, -4995)), 0, 4, 14, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0166 : BasePool := (.leaf ⟨((2205, -5346, -978), (-4590,
    -2397, 2754), (-2910,
    -270, -5085)), 0, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0167 : BasePool := (.node gPool2p2_pool2_part_0165
    gPool2p2_pool2_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0168 : BasePool := (.leaf ⟨((-765, -654, 5778), (3570,
    -4653,
    -54), (4590,
    3510, 1005)), 0, 5, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0169 : BasePool := (.leaf ⟨((5805, -522, -654), (-810,
    -2355,
    -5310), (210, 5346,
    -2403)), 0, 6, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0170 : BasePool := (.node gPool2p2_pool2_part_0168
    gPool2p2_pool2_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0171 : BasePool := (.node gPool2p2_pool2_part_0167
    gPool2p2_pool2_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0172 : BasePool := (.node gPool2p2_pool2_part_0164
    gPool2p2_pool2_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0173 : BasePool := (.leaf ⟨((-765, 5178, 2646), (5610, -45,
    1710), (1530, 2754, -4947)), 0, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0174 : BasePool := (.leaf ⟨((4375, -2240, -3200), (-2240,
    -5375, 700),
    (-3200, 700, -4865)), 1, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0175 : BasePool := (.node gPool2p2_pool2_part_0173
    gPool2p2_pool2_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0176 : BasePool := (.leaf ⟨((-3745, -1240, 4340), (-1240,
    5705, 560),
    (-4340, -560, -3905)), 1, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0177 : BasePool := (.leaf ⟨((-4415, -80, -3860), (560,
    -5815,
    -520),
    (-3820, -760, 4385)), 1, 0, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0178 : BasePool := (.node gPool2p2_pool2_part_0176
    gPool2p2_pool2_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0179 : BasePool := (.node gPool2p2_pool2_part_0175
    gPool2p2_pool2_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0180 : BasePool := (.leaf ⟨((-535, 80, 5840), (3440, -4735,
    380), (4720, 3460, 385)), 1, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0181 : BasePool := (.leaf ⟨((4415, 560, -3820), (-80, 5815,
    760), (3860,
    -520, 4385)), 1, 0, 16, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0182 : BasePool := (.node gPool2p2_pool2_part_0180
    gPool2p2_pool2_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0183 : BasePool := (.leaf ⟨((-2615, 4960, -1720), (5120,
    1985,
    -2060),
    (-1160, -2420, -5215)), 2, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0184 : BasePool := (.leaf ⟨((-4135, -3700, 1900), (-4100,
    3175, -2740),
    (700, -3260, -4825)), 2, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0185 : BasePool := (.node gPool2p2_pool2_part_0183
    gPool2p2_pool2_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0186 : BasePool := (.node gPool2p2_pool2_part_0182
    gPool2p2_pool2_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0187 : BasePool := (.node gPool2p2_pool2_part_0179
    gPool2p2_pool2_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0188 : BasePool := (.node gPool2p2_pool2_part_0172
    gPool2p2_pool2_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0189 : BasePool := (.node gPool2p2_pool2_part_0157
    gPool2p2_pool2_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0190 : BasePool := (.leaf ⟨((-2975,
    -1700, 4760), (1700, 4865, 2800), (-4760, 2800, -1975)), 2, 0, 18, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0191 : BasePool := (.leaf ⟨((4415, 2380,
    -3040), (-2740, 5185, 80), (2720, 1360, 5015)), 3, 0, 2, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0192 : BasePool := (.node gPool2p2_pool2_part_0190
    gPool2p2_pool2_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0193 : BasePool := (.leaf ⟨((-3425, 4700,
    760), (-100, 865, -5800), (-4760, -3400, -425)), 3, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0194 : BasePool := (.leaf ⟨((-2975, -1240, 4900),
    (-4760, -1225, -3200), (1700, -5600, -385)), 3, 0, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0195 : BasePool := (.node gPool2p2_pool2_part_0193
    gPool2p2_pool2_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0196 : BasePool := (.node gPool2p2_pool2_part_0192
    gPool2p2_pool2_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0197 : BasePool := (.leaf ⟨((-665,
    -4060, -4180), (-5620, -665, 1540), (-1540, 4180, -3815)), 4, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0198 : BasePool := (.leaf ⟨((4385,
    -3560, -1580), (3880, 3785, 2240), (-340, -2720, 5185)), 4, 0, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0199 : BasePool := (.node gPool2p2_pool2_part_0197
    gPool2p2_pool2_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0200 : BasePool := (.leaf ⟨((-3645, -210, 4590), (1614,
    5427,
    1530), (-4302, 2214, -3315)), 0, 1, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0201 : BasePool := (.leaf ⟨((-5043, -2574, -1530), (990,
    1395,
    -5610), (2826, -5082, -765)), 0, 1, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0202 : BasePool := (.node gPool2p2_pool2_part_0200
    gPool2p2_pool2_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0203 : BasePool := (.node gPool2p2_pool2_part_0199
    gPool2p2_pool2_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0204 : BasePool := (.node gPool2p2_pool2_part_0196
    gPool2p2_pool2_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0205 : BasePool := (.leaf ⟨((5085, 1530, -2490), (54, 4947,
    3150), (2922, -2754, 4275)), 0, 1, 2,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0206 : BasePool := (.leaf ⟨((3315, -1530, -4590), (4806,
    1683,
    2910), (558, -5406, 2205)), 0, 1, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0207 : BasePool := (.node gPool2p2_pool2_part_0205
    gPool2p2_pool2_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0208 : BasePool := (.leaf ⟨((5283, 2394, -870), (2250,
    -5325,
    -990), (-1194, 558, -5715)), 0, 1, 8, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0209 : BasePool := (.leaf ⟨((-1155, 1710, 5490), (-1314,
    5373,
    -1950), (-5598, -1614, -675)), 0, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0210 : BasePool := (.node gPool2p2_pool2_part_0208
    gPool2p2_pool2_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0211 : BasePool := (.node gPool2p2_pool2_part_0207
    gPool2p2_pool2_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0212 : BasePool := (.leaf ⟨((4029, -3978, 1530), (3222,
    4221,
    2490), (-2790, -870, 5085)), 0, 1,
    10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0213 : BasePool := (.leaf ⟨((5229, 2322, -1290), (2322,
    -5379,
    -270), (-1290, -270, -5715)), 0, 1, 12,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0214 : BasePool := (.node gPool2p2_pool2_part_0212
    gPool2p2_pool2_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0215 : BasePool := (.leaf ⟨((5085, -270, -2910), (2754,
    2397,
    4590), (978, -5346, 2205)), 0, 1, 12,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0216 : BasePool := (.leaf ⟨((2259, -4638, -2790), (3138,
    -1341, 4770), (-4410, -3330, 1965)), 0, 1, 15,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0217 : BasePool := (.node gPool2p2_pool2_part_0215
    gPool2p2_pool2_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0218 : BasePool := (.node gPool2p2_pool2_part_0214
    gPool2p2_pool2_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0219 : BasePool := (.node gPool2p2_pool2_part_0211
    gPool2p2_pool2_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0220 : BasePool := (.node gPool2p2_pool2_part_0204
    gPool2p2_pool2_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0221 : BasePool := (.leaf ⟨((-5085, 870, -2790), (2166,
    -2637,
    -4770),
    (-1962, -5166, 1965)), 0, 1, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0222 : BasePool := (.leaf ⟨((-4947, 54, -3150), (1530,
    -5085,
    -2490),
    (-2754, -2922, 4275)), 0, 1, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0223 : BasePool := (.node gPool2p2_pool2_part_0221
    gPool2p2_pool2_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0224 : BasePool := (.leaf ⟨((4653, -3510, 654), (54, -1005,
    -5778),
    (3570, 4590, -765)), 0, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0225 : BasePool := (.leaf ⟨((2355, -5310, -810), (-1998,
    -45,
    -5514), (4986,
    2490, -1827)), 0, 2, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0226 : BasePool := (.node gPool2p2_pool2_part_0224
    gPool2p2_pool2_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0227 : BasePool := (.node gPool2p2_pool2_part_0223
    gPool2p2_pool2_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0228 : BasePool := (.leaf ⟨((2349, -5070, 1782), (2910,
    2835,
    4230),
    (-4518, -810, 3651)), 0, 2, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0229 : BasePool := (.leaf ⟨((-2397, 4590, 2754), (5346,
    2205,
    978), (-270,
    2910, -5085)), 0, 2, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0230 : BasePool := (.node gPool2p2_pool2_part_0228
    gPool2p2_pool2_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0231 : BasePool := (.leaf ⟨((-3069, 3510, 3558), (1530,
    -3315,
    4590),
    (4758, 3330, 819)), 0, 2, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0232 : BasePool := (.leaf ⟨((4125, -3510, -2250), (1638,
    4275,
    -3666), (3834,
    1950, 3987)), 0, 2, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0233 : BasePool := (.node gPool2p2_pool2_part_0231
    gPool2p2_pool2_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0234 : BasePool := (.node gPool2p2_pool2_part_0230
    gPool2p2_pool2_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0235 : BasePool := (.node gPool2p2_pool2_part_0227
    gPool2p2_pool2_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0236 : BasePool := (.leaf ⟨((-5661, -810, 1302), (-1530,
    3315, -4590), (-102, -4770, -3411)), 0, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0237 : BasePool := (.leaf ⟨((-3315, -3510, 3330), (-3978,
    4275, 546), (-2754, -1950, -4797)), 0, 2, 17, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0238 : BasePool := (.node gPool2p2_pool2_part_0236
    gPool2p2_pool2_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0239 : BasePool := (.leaf ⟨((-4947, -1710, -2646),
    (-2754, -45, 5178), (-1530, 5610, -765)), 0, 2, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0240 : BasePool := (.leaf ⟨((-2205, 4590, -2910), (-558,
    -3315, -4806), (-5406, -1530, 1683)), 0, 3, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0241 : BasePool := (.node gPool2p2_pool2_part_0239
    gPool2p2_pool2_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0242 : BasePool := (.node gPool2p2_pool2_part_0238
    gPool2p2_pool2_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0243 : BasePool := (.leaf ⟨((4995, 2790,
    1290), (-2538, 2355, 4734), (1734, -4590, 3213)), 0, 3, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0244 : BasePool := (.leaf ⟨((-4995, 2910, -990),
    (-642, -2835, -5094), (-3006, -4230, 2733)), 0, 3, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0245 : BasePool := (.node gPool2p2_pool2_part_0243
    gPool2p2_pool2_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0246 : BasePool := (.leaf ⟨((-5325, -990,
    -2250), (-2142, -765, 5406), (-1206, 5730, 333)), 0, 3, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0247 : BasePool := (.leaf ⟨((2403, 2250, -4854),
    (-2646, -4125, -3222), (-4650, 3510, -675)), 0, 3, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0248 : BasePool := (.node gPool2p2_pool2_part_0246
    gPool2p2_pool2_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0249 : BasePool := (.node gPool2p2_pool2_part_0245
    gPool2p2_pool2_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0250 : BasePool := (.node gPool2p2_pool2_part_0242
    gPool2p2_pool2_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0251 : BasePool := (.node gPool2p2_pool2_part_0235
    gPool2p2_pool2_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0252 : BasePool := (.node gPool2p2_pool2_part_0220
    gPool2p2_pool2_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0253 : BasePool := (.node gPool2p2_pool2_part_0189
    gPool2p2_pool2_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0254 : BasePool := (.node gPool2p2_pool2_part_0126
    gPool2p2_pool2_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0255 : BasePool := (.leaf ⟨((-4275, 3990, -450), (-102,
    -765,
    -5814), (-4014, -4230, 627)),
    0, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0256 : BasePool := (.leaf ⟨((2397, -270, -5346), (-2754,
    -5085, -978), (-4590, 2910, -2205)), 0,
    3, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0257 : BasePool := (.node gPool2p2_pool2_part_0255
    gPool2p2_pool2_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0258 : BasePool := (.leaf ⟨((3213, 1290, -4734), (-1734,
    -4995, -2538), (-4590, 2790,
    -2355)), 0, 3, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0259 : BasePool := (.leaf ⟨((-4947, -1710, 2646), (-2754,
    -45,
    -5178), (1530, -5610,
    -765)), 0, 3, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0260 : BasePool := (.node gPool2p2_pool2_part_0258
    gPool2p2_pool2_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0261 : BasePool := (.node gPool2p2_pool2_part_0257
    gPool2p2_pool2_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0262 : BasePool := (.leaf ⟨((3987, -3666, 2250), (-1950,
    -4275, -3510),
    (3834, 1638, -4125)), 0, 4, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0263 : BasePool := (.leaf ⟨((-4947, -2754, -1530), (3150,
    -4275, -2490), (54,
    -2922, 5085)), 0, 4, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0264 : BasePool := (.node gPool2p2_pool2_part_0262
    gPool2p2_pool2_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0265 : BasePool := (.leaf ⟨((-1059, 1062, 5670), (-5562,
    1341,
    -1290),
    (-1530, -5610, 765)), 0, 4, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0266 : BasePool := (.leaf ⟨((-5757, 1026, -450), (450,
    4275,
    3990), (1026,
    3882, -4275)), 0, 4, 11, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0267 : BasePool := (.node gPool2p2_pool2_part_0265
    gPool2p2_pool2_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0268 : BasePool := (.node gPool2p2_pool2_part_0264
    gPool2p2_pool2_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0269 : BasePool := (.node gPool2p2_pool2_part_0261
    gPool2p2_pool2_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0270 : BasePool := (.leaf ⟨((3747, -3546, 2790), (-4410,
    -3645, 1290), (954, -2922, -4995)), 0, 4, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0271 : BasePool := (.leaf ⟨((-3315, -1530, 4590), (-2214,
    5427,
    210), (-4302, -1614, -3645)), 0, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0272 : BasePool := (.node gPool2p2_pool2_part_0270
    gPool2p2_pool2_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0273 : BasePool := (.leaf ⟨((4125, 2250, -3510), (-3834,
    3987, -1950), (1638, 3666, 4275)), 0, 4, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0274 : BasePool := (.leaf ⟨((2403, -4854, 2250), (-4650,
    -675,
    3510), (-2646, -3222, -4125)), 0, 4, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0275 : BasePool := (.node gPool2p2_pool2_part_0273
    gPool2p2_pool2_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0276 : BasePool := (.node gPool2p2_pool2_part_0272
    gPool2p2_pool2_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0277 : BasePool := (.leaf ⟨((-4131, 4158, -210),
    (2142, 1869, -5130), (-3570, -3690, -2835)), 0, 4, 17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0278 : BasePool := (.leaf ⟨((4515, 630, 3690), (630,
    5571, -1722), (-3690, 1722, 4221)), 0, 5, 5, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0279 : BasePool := (.node gPool2p2_pool2_part_0277
    gPool2p2_pool2_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0280 : BasePool := (.leaf ⟨((-4125, 1458, -3906),
    (-990, 4995, 2910), (4050, 2706, -3267)), 0, 5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0281 : BasePool := (.leaf ⟨((-4995, -954, -2922), (-2790,
    3747, 3546), (1290, 4410, -3645)), 0, 5, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0282 : BasePool := (.node gPool2p2_pool2_part_0280
    gPool2p2_pool2_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0283 : BasePool := (.node gPool2p2_pool2_part_0279
    gPool2p2_pool2_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0284 : BasePool := (.node gPool2p2_pool2_part_0276
    gPool2p2_pool2_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0285 : BasePool := (.node gPool2p2_pool2_part_0269
    gPool2p2_pool2_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0286 : BasePool := (.leaf ⟨((4275, -3666, -1638), (-1950,
    -3987, 3834), (-3510, -2250, -4125)), 0, 5, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0287 : BasePool := (.leaf ⟨((4275, 1638, -3666), (-3510,
    4125,
    -2250), (1950, 3834, 3987)), 0, 5, 8, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0288 : BasePool := (.node gPool2p2_pool2_part_0286
    gPool2p2_pool2_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0289 : BasePool := (.leaf ⟨((5085, 54, 2922), (-1530,
    -4947,
    2754), (2490, -3150, -4275)), 0, 5, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0290 : BasePool := (.leaf ⟨((3315, -3978, -2754), (-3510,
    -4275, 1950), (-3330, 546, -4797)), 0, 5, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0291 : BasePool := (.node gPool2p2_pool2_part_0289
    gPool2p2_pool2_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0292 : BasePool := (.node gPool2p2_pool2_part_0288
    gPool2p2_pool2_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0293 : BasePool := (.leaf ⟨((-4995, 3006, -642), (990,
    2733,
    5094), (2910, 4230, -2835)), 0, 5, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0294 : BasePool := (.leaf ⟨((-1005, 5562, 1566), (3510,
    -675,
    4650), (4590, 1734, -3213)), 0, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0295 : BasePool := (.node gPool2p2_pool2_part_0293
    gPool2p2_pool2_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0296 : BasePool := (.leaf ⟨((-1485, 5670, 210), (5670,
    1491,
    -162), (-210, 162, -5859)), 0, 5, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0297 : BasePool := (.leaf ⟨((5085, -2910, 270), (-2370,
    -3789,
    3798), (-1710, -3402, -4461)), 0, 5, 16, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0298 : BasePool := (.node gPool2p2_pool2_part_0296
    gPool2p2_pool2_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0299 : BasePool := (.node gPool2p2_pool2_part_0295
    gPool2p2_pool2_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0300 : BasePool := (.node gPool2p2_pool2_part_0292
    gPool2p2_pool2_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0301 : BasePool := (.leaf ⟨((-765, 5310, -2370), (-4590,
    -2019, -3042), (-3570, 1458, 4419)), 0, 5,
    17, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0302 : BasePool := (.leaf ⟨((-3315, 4770, 810), (4590,
    3411,
    -1302), (-1530, -102, -5661)), 0, 5, 17,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0303 : BasePool := (.node gPool2p2_pool2_part_0301
    gPool2p2_pool2_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0304 : BasePool := (.leaf ⟨((1155, -306, -5742), (-5490,
    1683,
    -1194), (1710, 5610, 45)), 0, 6, 2,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0305 : BasePool := (.leaf ⟨((-5085, -2490, -1530), (-870,
    4221, -3978), (2790, -3222, -4029)), 0, 6, 4,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0306 : BasePool := (.node gPool2p2_pool2_part_0304
    gPool2p2_pool2_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0307 : BasePool := (.node gPool2p2_pool2_part_0303
    gPool2p2_pool2_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0308 : BasePool := (.leaf ⟨((-5325, -1206, -2142), (2250,
    -333, -5406), (990, -5730, 765)),
    0, 6, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0309 : BasePool := (.leaf ⟨((-1965, -630, 5490), (1530,
    -5661,
    -102), (5310, 1398, 2061)), 0, 6, 5,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0310 : BasePool := (.node gPool2p2_pool2_part_0308
    gPool2p2_pool2_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0311 : BasePool := (.leaf ⟨((-5715, 1290, -270), (1290,
    5229,
    -2322), (-270, -2322, -5379)), 0, 6, 6,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0312 : BasePool := (.leaf ⟨((-5085, -1962, 2166), (-2790,
    1965, -4770), (870, -5166, -2637)), 0, 6, 6,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0313 : BasePool := (.node gPool2p2_pool2_part_0311
    gPool2p2_pool2_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0314 : BasePool := (.node gPool2p2_pool2_part_0310
    gPool2p2_pool2_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0315 : BasePool := (.node gPool2p2_pool2_part_0307
    gPool2p2_pool2_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0316 : BasePool := (.node gPool2p2_pool2_part_0300
    gPool2p2_pool2_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0317 : BasePool := (.node gPool2p2_pool2_part_0285
    gPool2p2_pool2_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0318 : BasePool := (.leaf ⟨((-5325, 558, -2394), (990,
    5715,
    -870),
    (2250, -1194, -5283)), 0, 6, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0319 : BasePool := (.leaf ⟨((-2835, 4542, 2394), (-210,
    -2835,
    5130), (5130,
    2394, 1533)), 0, 6, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0320 : BasePool := (.node gPool2p2_pool2_part_0318
    gPool2p2_pool2_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0321 : BasePool := (.leaf ⟨((5085, -270, 2910), (-1710,
    4461,
    3402), (-2370,
    -3798, 3789)), 0, 6, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0322 : BasePool := (.leaf ⟨((765, -5814, 102), (-5670,
    -723,
    1314), (-1290, -270,
    -5715)), 0, 6, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0323 : BasePool := (.node gPool2p2_pool2_part_0321
    gPool2p2_pool2_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0324 : BasePool := (.node gPool2p2_pool2_part_0320
    gPool2p2_pool2_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0325 : BasePool := (.leaf ⟨((-765, 654, 5778), (-3570,
    -4653,
    54), (4590,
    -3510, 1005)), 0, 6, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0326 : BasePool := (.leaf ⟨((-3455, 4540, 1360), (3260,
    1055,
    4760), (3440, 3560,
    -3145)), 1, 0, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0327 : BasePool := (.node gPool2p2_pool2_part_0325
    gPool2p2_pool2_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0328 : BasePool := (.leaf ⟨((-3455, 4540, -1360), (3260,
    1055,
    -4760), (-3440,
    -3560, -3145)), 2, 0, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0329 : BasePool := (.leaf ⟨((-2215, 5420, 340), (740, 665,
    -5780), (-5380, -2140,
    -935)), 2, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0330 : BasePool := (.node gPool2p2_pool2_part_0328
    gPool2p2_pool2_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0331 : BasePool := (.node gPool2p2_pool2_part_0327
    gPool2p2_pool2_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0332 : BasePool := (.node gPool2p2_pool2_part_0324
    gPool2p2_pool2_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0333 : BasePool := (.leaf ⟨((-4135, 1820, -3740), (2860,
    -2585,
    -4420), (-3020, -4940, 935)), 2, 0, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0334 : BasePool := (.leaf ⟨((-5015, -1760, 2480), (2720,
    -4735,
    2140), (1360, 2980, 4865)), 2, 0, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0335 : BasePool := (.node gPool2p2_pool2_part_0333
    gPool2p2_pool2_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0336 : BasePool := (.leaf ⟨((-4653, -54, -3570), (3510,
    1005,
    -4590), (654, -5778, -765)), 0, 1, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0337 : BasePool := (.leaf ⟨((-1437, 2034, 5310), (-3150,
    4275,
    -2490),
    (-4734, -3462, 45)), 0, 1, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0338 : BasePool := (.node gPool2p2_pool2_part_0336
    gPool2p2_pool2_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0339 : BasePool := (.node gPool2p2_pool2_part_0335
    gPool2p2_pool2_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0340 : BasePool := (.leaf ⟨((-3645, 1290, 4410), (-2586,
    4077,
    -3330), (-3798, -4014, -1965)), 0, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0341 : BasePool := (.leaf ⟨((3699, -4218, -1710), (4218,
    2349,
    3330), (-1710, -3330, 4515)), 0, 1, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0342 : BasePool := (.node gPool2p2_pool2_part_0340
    gPool2p2_pool2_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0343 : BasePool := (.leaf ⟨((3843, -426, 4410), (-3990,
    2205, 3690), (-1926, -5418, 1155)), 0, 1, 14, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0344 : BasePool := (.leaf ⟨((765, -1530, -5610), (-2826,
    -5043, 990), (-5082, 2574, -1395)), 0, 1, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0345 : BasePool := (.node gPool2p2_pool2_part_0343
    gPool2p2_pool2_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0346 : BasePool := (.node gPool2p2_pool2_part_0342
    gPool2p2_pool2_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0347 : BasePool := (.node gPool2p2_pool2_part_0339
    gPool2p2_pool2_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0348 : BasePool := (.node gPool2p2_pool2_part_0332
    gPool2p2_pool2_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0349 : BasePool := (.leaf ⟨((-4275, -3150, 2490), (2034,
    1437,
    5310), (-3462, 4734, 45)), 0, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0350 : BasePool := (.leaf ⟨((2403,
    654, -5310), (-210, -5805, -810), (-5346, 522, -2355)), 0, 1, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0351 : BasePool := (.node gPool2p2_pool2_part_0349
    gPool2p2_pool2_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0352 : BasePool := (.leaf ⟨((1683,
    -1530, -5406), (5094, -1965, 2142), (-2370, -5310, 765)), 0, 2, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0353 : BasePool := (.leaf ⟨((5085, -2490,
    1530), (2922, 4275, -2754), (54, 3150, 4947)), 0, 2, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0354 : BasePool := (.node gPool2p2_pool2_part_0352
    gPool2p2_pool2_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0355 : BasePool := (.node gPool2p2_pool2_part_0351
    gPool2p2_pool2_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0356 : BasePool := (.leaf ⟨((3411,
    -4770, -102), (4590, 3315, -1530), (1302, 810, 5661)), 0, 2, 1, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0357 : BasePool := (.leaf ⟨((-4653, 3570,
    -54), (-654, -765, 5778), (3510, 4590, 1005)), 0, 2, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0358 : BasePool := (.node gPool2p2_pool2_part_0356
    gPool2p2_pool2_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0359 : BasePool := (.leaf ⟨((-3645, 4590,
    -210), (-4302, -3315, 2214), (1614, 1530, 5427)), 0, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0360 : BasePool := (.leaf ⟨((5805, 810, -210),
    (-522, 2355, -5346), (-654, 5310, 2403)), 0, 2, 5, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0361 : BasePool := (.node gPool2p2_pool2_part_0359
    gPool2p2_pool2_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0362 : BasePool := (.node gPool2p2_pool2_part_0358
    gPool2p2_pool2_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0363 : BasePool := (.node gPool2p2_pool2_part_0355
    gPool2p2_pool2_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0364 : BasePool := (.leaf ⟨((-5373, 1950, -1314), (-1614,
    -675, 5598), (1710, 5490, 1155)), 0, 2, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0365 : BasePool := (.leaf ⟨((1485, 210, -5670), (-5502,
    1485,
    -1386), (1386, 5670, 573)), 0, 2, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0366 : BasePool := (.node gPool2p2_pool2_part_0364
    gPool2p2_pool2_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0367 : BasePool := (.leaf ⟨((1437, -3150, -4734), (-2034,
    4275, -3462), (5310, 2490, -45)), 0, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0368 : BasePool := (.leaf ⟨((4461, 270, 3798), (-1710,
    -5085,
    2370), (3402, -2910, -3789)), 0, 2, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0369 : BasePool := (.node gPool2p2_pool2_part_0367
    gPool2p2_pool2_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0370 : BasePool := (.node gPool2p2_pool2_part_0366
    gPool2p2_pool2_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0371 : BasePool := (.leaf ⟨((-5373, 1710, -1614), (-1314,
    1155, 5598), (1950, 5490, -675)), 0, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0372 : BasePool := (.leaf ⟨((-765, 990, 5730), (2142,
    -5325,
    1206), (5406, 2250, 333)), 0, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0373 : BasePool := (.node gPool2p2_pool2_part_0371
    gPool2p2_pool2_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0374 : BasePool := (.leaf ⟨((-4947, 1710, -2646), (2754,
    -45,
    -5178), (-1530, -5610, -765)), 0, 2, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0375 : BasePool := (.leaf ⟨((4029, -2790, 3222), (-1530,
    -5085, -2490), (3978, 870, -4221)), 0, 2, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0376 : BasePool := (.node gPool2p2_pool2_part_0374
    gPool2p2_pool2_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0377 : BasePool := (.node gPool2p2_pool2_part_0373
    gPool2p2_pool2_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0378 : BasePool := (.node gPool2p2_pool2_part_0370
    gPool2p2_pool2_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0379 : BasePool := (.node gPool2p2_pool2_part_0363
    gPool2p2_pool2_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0380 : BasePool := (.node gPool2p2_pool2_part_0348
    gPool2p2_pool2_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0381 : BasePool := (.node gPool2p2_pool2_part_0317
    gPool2p2_pool2_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0382 : BasePool := (.leaf ⟨((-3651, 4590, 18), (-990, -765,
    -5730),
    (-4482, -3570, 1251)), 0, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0383 : BasePool := (.leaf ⟨((5427, 1530, 1614), (2214,
    -3315,
    -4302), (-210,
    4590, -3645)), 0, 3, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0384 : BasePool := (.node gPool2p2_pool2_part_0382
    gPool2p2_pool2_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0385 : BasePool := (.leaf ⟨((4275, 3510, -1950), (1638,
    -4125,
    -3834),
    (-3666, 2250, -3987)), 0, 3, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0386 : BasePool := (.leaf ⟨((573, -3150, -4914), (4914,
    2925,
    -1302), (3150,
    -3990, 2925)), 0, 3, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0387 : BasePool := (.node gPool2p2_pool2_part_0385
    gPool2p2_pool2_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0388 : BasePool := (.node gPool2p2_pool2_part_0384
    gPool2p2_pool2_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0389 : BasePool := (.leaf ⟨((-1533, 5130, 2394), (-2394,
    -2835,
    4542), (5130, 210, 2835)), 0, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0390 : BasePool := (.leaf ⟨((-5661, -102, -1530), (-1302,
    3411, 4590),
    (810, 4770, -3315)), 0, 4, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0391 : BasePool := (.node gPool2p2_pool2_part_0389
    gPool2p2_pool2_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0392 : BasePool := (.leaf ⟨((4125, -4050, 990), (-3906,
    -3267,
    2910),
    (-1458, -2706, -4995)), 0, 4, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0393 : BasePool := (.leaf ⟨((669, -5742, -990), (-5742,
    -819,
    870), (-990,
    870, -5715)), 0, 4, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0394 : BasePool := (.node gPool2p2_pool2_part_0392
    gPool2p2_pool2_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0395 : BasePool := (.node gPool2p2_pool2_part_0391
    gPool2p2_pool2_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0396 : BasePool := (.node gPool2p2_pool2_part_0388
    gPool2p2_pool2_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0397 : BasePool := (.leaf ⟨((-765, 3570, 4590), (-4434,
    2637,
    -2790), (-3762, -3834, 2355)), 0, 4, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0398 : BasePool := (.leaf ⟨((3651, 1782, -4230), (4518,
    -2349,
    2910), (-810, -5070, -2835)), 0, 4, 7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0399 : BasePool := (.node gPool2p2_pool2_part_0397
    gPool2p2_pool2_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0400 : BasePool := (.leaf ⟨((4797, -546, 3330), (1950,
    -4275,
    -3510), (2754, 3978, -3315)), 0, 4, 8, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0401 : BasePool := (.leaf ⟨((-45, -2490, -5310), (-5514,
    1827,
    -810),
    (1998, 4986, -2355)), 0, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0402 : BasePool := (.node gPool2p2_pool2_part_0400
    gPool2p2_pool2_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0403 : BasePool := (.node gPool2p2_pool2_part_0399
    gPool2p2_pool2_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0404 : BasePool := (.leaf ⟨((-5859, 162, -210), (162,
    -1491,
    -5670), (-210, -5670, 1485)), 0, 4, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0405 : BasePool := (.leaf ⟨((-1683, 5094, 2370), (-1530,
    1965,
    -5310), (-5406, -2142, 765)), 0, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0406 : BasePool := (.node gPool2p2_pool2_part_0404
    gPool2p2_pool2_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0407 : BasePool := (.leaf ⟨((1683, -3894, -4050), (-5610,
    -1395, -990), (-306, 4158, -4125)), 0, 4, 18, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0408 : BasePool := (.leaf ⟨((-4125, 4158, -306), (990,
    1395,
    5610), (4050, 3894, -1683)), 0, 5, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0409 : BasePool := (.node gPool2p2_pool2_part_0407
    gPool2p2_pool2_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0410 : BasePool := (.node gPool2p2_pool2_part_0406
    gPool2p2_pool2_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0411 : BasePool := (.node gPool2p2_pool2_part_0403
    gPool2p2_pool2_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0412 : BasePool := (.node gPool2p2_pool2_part_0396
    gPool2p2_pool2_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0413 : BasePool := (.leaf ⟨((-1965,
    5310, 1530), (-5490, -2061, 102), (630, -1398, 5661)), 0, 5, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0414 : BasePool := (.leaf ⟨((-4275, -102,
    4014), (-3990, 765, -4230), (-450, -5814, -627)), 0, 5, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0415 : BasePool := (.node gPool2p2_pool2_part_0413
    gPool2p2_pool2_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0416 : BasePool := (.leaf ⟨((4275, -546,
    -3978), (-1950, 4797, -2754), (3510, 3330, 3315)), 0, 5, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0417 : BasePool := (.leaf ⟨((-3645, 3678, 2754),
    (210, 3645, -4590), (-4590, -2754, -2397)), 0, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0418 : BasePool := (.node gPool2p2_pool2_part_0416
    gPool2p2_pool2_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0419 : BasePool := (.node gPool2p2_pool2_part_0415
    gPool2p2_pool2_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0420 : BasePool := (.leaf ⟨((2205, 558,
    -5406), (-4590, 3315, -1530), (2910, 4806, 1683)), 0, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0421 : BasePool := (.leaf ⟨((-1965, 1962, 5166),
    (2790, 5085, -870), (-4770, 2166, -2637)), 0, 5, 12, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0422 : BasePool := (.node gPool2p2_pool2_part_0420
    gPool2p2_pool2_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0423 : BasePool := (.leaf ⟨((-4125, 2646,
    -3222), (-2250, 2403, 4854), (3510, 4650, -675)), 0, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0424 : BasePool := (.leaf ⟨((-4995, -642,
    -3006), (-2910, 2835, 4230), (990, 5094, -2733)), 0, 5, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0425 : BasePool := (.node gPool2p2_pool2_part_0423
    gPool2p2_pool2_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0426 : BasePool := (.node gPool2p2_pool2_part_0422
    gPool2p2_pool2_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0427 : BasePool := (.node gPool2p2_pool2_part_0419
    gPool2p2_pool2_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0428 : BasePool := (.leaf ⟨((3645, -2586, -3798), (1290,
    -4077, 4014), (-4410, -3330, -1965)), 0, 5, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0429 : BasePool := (.leaf ⟨((-3645, -3678, 2754), (-210,
    3645,
    4590), (-4590, 2754, -2397)), 0, 6, 1, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0430 : BasePool := (.node gPool2p2_pool2_part_0428
    gPool2p2_pool2_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0431 : BasePool := (.leaf ⟨((-5325, -2142, 1206), (-990,
    -765,
    -5730), (2250, -5406, 333)), 0, 6, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0432 : BasePool := (.leaf ⟨((3315, -1530, 4590), (-810,
    -5661,
    -1302), (4770, 102, -3411)), 0, 6, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0433 : BasePool := (.node gPool2p2_pool2_part_0431
    gPool2p2_pool2_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0434 : BasePool := (.node gPool2p2_pool2_part_0430
    gPool2p2_pool2_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0435 : BasePool := (.leaf ⟨((-4995, -2538, 1734), (-2790,
    2355, -4590), (1290, -4734, -3213)), 0,
    6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0436 : BasePool := (.leaf ⟨((-3645, -1614, 4302), (-210,
    -5427, -2214), (4590, -1530, 3315)), 0, 6, 5,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0437 : BasePool := (.node gPool2p2_pool2_part_0435
    gPool2p2_pool2_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0438 : BasePool := (.leaf ⟨((4275, -1638, -3666), (3510,
    4125,
    2250), (1950, -3834, 3987)), 0, 6, 6,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0439 : BasePool := (.leaf ⟨((1155, -1314, -5598), (1710,
    -5373, 1614), (-5490, -1950, -675)), 0, 6, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0440 : BasePool := (.node gPool2p2_pool2_part_0438
    gPool2p2_pool2_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0441 : BasePool := (.node gPool2p2_pool2_part_0437
    gPool2p2_pool2_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0442 : BasePool := (.node gPool2p2_pool2_part_0434
    gPool2p2_pool2_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0443 : BasePool := (.node gPool2p2_pool2_part_0427
    gPool2p2_pool2_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0444 : BasePool := (.node gPool2p2_pool2_part_0412
    gPool2p2_pool2_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0445 : BasePool := (.leaf ⟨((2925, -5082, 126), (-3990,
    -2205,
    3690), (-3150, -1926, -4557)), 0, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0446 : BasePool := (.leaf ⟨((-4125, -3222, 2646), (-3510,
    675,
    -4650), (2250, -4854, -2403)), 0, 6, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0447 : BasePool := (.node gPool2p2_pool2_part_0445
    gPool2p2_pool2_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0448 : BasePool := (.leaf ⟨((1629, -3978, -3990), (522,
    -4029, 4230), (-5610, -1530, -765)), 0, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0449 : BasePool := (.leaf ⟨((3219, -4410, 2142), (4410,
    1485,
    -3570), (2142, 3570, 4131)), 0, 2, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0450 : BasePool := (.node gPool2p2_pool2_part_0448
    gPool2p2_pool2_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0451 : BasePool := (.node gPool2p2_pool2_part_0447
    gPool2p2_pool2_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0452 : BasePool := (.leaf ⟨((2403, 210, -5346), (654,
    5805, 522), (5310, -810, 2355)), 0, 2, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0453 : BasePool := (.leaf ⟨((3651, -990, -4482), (-4590,
    -765,
    -3570), (18, 5730, -1251)), 0, 2, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0454 : BasePool := (.node gPool2p2_pool2_part_0452
    gPool2p2_pool2_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0455 : BasePool := (.leaf ⟨((-4221, -3690, 1722), (-3690,
    4515, 630), (-1722, -630, -5571)), 0, 2, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0456 : BasePool := (.leaf ⟨((3315, -4590, 1530), (558,
    2205,
    5406), (-4806, -2910, 1683)), 0, 3, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0457 : BasePool := (.node gPool2p2_pool2_part_0455
    gPool2p2_pool2_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0458 : BasePool := (.node gPool2p2_pool2_part_0454
    gPool2p2_pool2_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0459 : BasePool := (.node gPool2p2_pool2_part_0451
    gPool2p2_pool2_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0460 : BasePool := (.leaf ⟨((-5661, -1530,
    -102), (810, -3315, 4770), (-1302, 4590, 3411)), 0, 3, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0461 : BasePool := (.leaf ⟨((-1629, 5610, 522),
    (-3990, -765, -4230), (-3978, -1530, 4029)), 0, 3, 3, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0462 : BasePool := (.node gPool2p2_pool2_part_0460
    gPool2p2_pool2_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0463 : BasePool := (.leaf ⟨((-3315, -810,
    4770), (3978, 2835, 3246), (-2754, 5070, -1053)), 0, 3, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0464 : BasePool := (.leaf ⟨((-4221, -1722,
    3690), (1722, -5571, -630), (3690, 630, 4515)), 0, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0465 : BasePool := (.node gPool2p2_pool2_part_0463
    gPool2p2_pool2_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0466 : BasePool := (.node gPool2p2_pool2_part_0462
    gPool2p2_pool2_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0467 : BasePool := (.leaf ⟨((-2835,
    5130, -210), (2394, 1533, 5130), (4542, 2394, -2835)), 0, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0468 : BasePool := (.leaf ⟨((1155, -5742,
    -306), (-1710, -45, -5610), (5490, 1194, -1683)), 0, 5, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0469 : BasePool := (.node gPool2p2_pool2_part_0467
    gPool2p2_pool2_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0470 : BasePool := (.leaf ⟨((-5085, -2370,
    -1710), (-2910, 3789, 3402), (-270, 3798, -4461)), 0, 5, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0471 : BasePool := (.leaf ⟨((5805, 522, -654),
    (810, -2355, 5310), (210, -5346, -2403)), 0, 5, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0472 : BasePool := (.node gPool2p2_pool2_part_0470
    gPool2p2_pool2_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0473 : BasePool := (.node gPool2p2_pool2_part_0469
    gPool2p2_pool2_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0474 : BasePool := (.node gPool2p2_pool2_part_0466
    gPool2p2_pool2_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0475 : BasePool := (.node gPool2p2_pool2_part_0459
    gPool2p2_pool2_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0476 : BasePool := (.leaf ⟨((4515, -3330, 1710), (-3330,
    -2349, 4218), (-1710, -4218, -3699)), 0, 5, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0477 : BasePool := (.leaf ⟨((-5085, 1530, -2490), (2790,
    4029,
    -3222), (870, -3978, -4221)), 0, 6, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0478 : BasePool := (.node gPool2p2_pool2_part_0476
    gPool2p2_pool2_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0479 : BasePool := (.leaf ⟨((-5325, 2142, -1206), (990,
    -765,
    -5730), (-2250, -5406, 333)), 0, 6, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0480 : BasePool := (.leaf ⟨((2355, 522, -5346), (-810,
    5805,
    210), (5310, 654, 2403)), 0, 6, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0481 : BasePool := (.node gPool2p2_pool2_part_0479
    gPool2p2_pool2_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0482 : BasePool := (.node gPool2p2_pool2_part_0478
    gPool2p2_pool2_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0483 : BasePool := (.leaf ⟨((-4951, -1768, 2600), (2600,
    425,
    5240), (-1768, 5576, 425)), 1, 1, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0484 : BasePool := (.leaf ⟨((4735, -2720, 2140), (1328,
    -1921,
    -5380), (3196, 4828, -935)), 1, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0485 : BasePool := (.node gPool2p2_pool2_part_0483
    gPool2p2_pool2_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0486 : BasePool := (.leaf ⟨((1831, -1292, -5420), (-940,
    -5695, 1040), (-5492, 544, -1985)), 1, 1, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0487 : BasePool := (.leaf ⟨((4415, 2720, -2740), (3728,
    -1921,
    4100), (1004, -4828, -3175)), 1, 1, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0488 : BasePool := (.node gPool2p2_pool2_part_0486
    gPool2p2_pool2_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0489 : BasePool := (.node gPool2p2_pool2_part_0485
    gPool2p2_pool2_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0490 : BasePool := (.node gPool2p2_pool2_part_0482
    gPool2p2_pool2_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0491 : BasePool := (.leaf ⟨((2791, 2788, -4340), (4900,
    -2975,
    1240), (-1612, -4216, -3745)), 1, 1,
    3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0492 : BasePool := (.leaf ⟨((217, 5356, 2380), (-5644, 833,
    -1360), (-1580, -2240, 5185)), 1, 1, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0493 : BasePool := (.node gPool2p2_pool2_part_0491
    gPool2p2_pool2_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0494 : BasePool := (.leaf ⟨((-5159, -2612, -980), (-2420,
    5215, -1160), (1388, -616, -5665)), 1, 1, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0495 : BasePool := (.leaf ⟨((-4711, -1948, 2900), (1700,
    2975,
    4760), (-3052, 4664, -1825)), 1, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0496 : BasePool := (.node gPool2p2_pool2_part_0494
    gPool2p2_pool2_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0497 : BasePool := (.node gPool2p2_pool2_part_0493
    gPool2p2_pool2_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0498 : BasePool := (.leaf ⟨((-4639, 248, -3580), (3560,
    1055,
    -4540), (452, -5764, -985)), 1, 1, 7,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0499 : BasePool := (.leaf ⟨((3895, 2560, -3560), (-4352,
    2839,
    -2720), (536, 4448, 3785)), 1, 1, 8, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0500 : BasePool := (.node gPool2p2_pool2_part_0498
    gPool2p2_pool2_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0501 : BasePool := (.leaf ⟨((4769, 1592, 3020), (-3160, 95,
    4940), (1292, -5644, 935)), 1, 1, 8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0502 : BasePool := (.leaf ⟨((4199, 3332, -2380), (-1820,
    -1535, -5360), (-3668, 4576, -65)), 1, 1, 8,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0503 : BasePool := (.node gPool2p2_pool2_part_0501
    gPool2p2_pool2_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0504 : BasePool := (.node gPool2p2_pool2_part_0500
    gPool2p2_pool2_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0505 : BasePool := (.node gPool2p2_pool2_part_0497
    gPool2p2_pool2_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0506 : BasePool := (.node gPool2p2_pool2_part_0490
    gPool2p2_pool2_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0507 : BasePool := (.node gPool2p2_pool2_part_0475
    gPool2p2_pool2_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0508 : BasePool := (.node gPool2p2_pool2_part_0444
    gPool2p2_pool2_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0509 : BasePool := (.node gPool2p2_pool2_part_0381
    gPool2p2_pool2_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool2p2_pool2_part_0510 : BasePool := (.node gPool2p2_pool2_part_0254
    gPool2p2_pool2_part_0509)

/-- Generated certificate root. -/
noncomputable def pool2 : BasePool := gPool2p2_pool2_part_0510

theorem pool2_ok : poolValid 17 23 dirs17 dirs23 pool2 = true := by
  decide +kernel

end Sun273568.Quad.Geo2
