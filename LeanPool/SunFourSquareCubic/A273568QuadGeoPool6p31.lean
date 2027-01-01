/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable6

/-! # Quad Geo Pool6p31 -/

@[expose] public section

namespace Sun273568.Quad.Geo6
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool31` for the quad geo pool6p31 case. -/
noncomputable abbrev gPool6p31_pool31_part_0000 : BasePool := (.leaf ⟨((-3135, -3420, 6840), (-3420,
    -5985, -4560), (6840, -4560, 855)), 0, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0001 : BasePool := (.leaf ⟨((2465, 7540, -2320), (6380,
    -3335,
    -4060), (-4640, -580, -6815)), 3, 0, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0002 : BasePool := (.node gPool6p31_pool31_part_0000
    gPool6p31_pool31_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0003 : BasePool := (.leaf ⟨((-3135, 3420, -6840), (3420,
    -5985, -4560), (-6840, -4560, 855)), 0, 0, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0004 : BasePool := (.leaf ⟨((435, -2610, 7830), (7830,
    -2349,
    -1218), (2610, 7482, 2349)), 0, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0005 : BasePool := (.node gPool6p31_pool31_part_0003
    gPool6p31_pool31_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0006 : BasePool := (.node gPool6p31_pool31_part_0002
    gPool6p31_pool31_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0007 : BasePool := (.leaf ⟨((2465, -7540, 2320),
    (-6380, -3335, -4060), (4640, -580, -6815)), 2, 0, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0008 : BasePool := (.leaf ⟨((-2465, -4640, 6380),
    (2320, -6815, -4060), (7540, 580, 3335)), 2, 0, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0009 : BasePool := (.node gPool6p31_pool31_part_0007
    gPool6p31_pool31_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0010 : BasePool := (.leaf ⟨((1827, 1914, -7830),
    (4350, 6525, 2610), (6786, -4698, 435)), 0, 4, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0011 : BasePool := (.leaf ⟨((1235, -6650, 4750), (4750,
    -3325, -5890), (6650, 3610, 3325)), 4, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0012 : BasePool := (.node gPool6p31_pool31_part_0010
    gPool6p31_pool31_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0013 : BasePool := (.node gPool6p31_pool31_part_0009
    gPool6p31_pool31_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0014 : BasePool := (.node gPool6p31_pool31_part_0006
    gPool6p31_pool31_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0015 : BasePool := (.leaf ⟨((1235, -190,
    8170), (-2470, -7885, 190), (7790, -2470, -1235)), 2, 0, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0016 : BasePool := (.leaf ⟨((6525, 1914, 4698),
    (-4350, -1827, 6786), (2610, -7830, -435)), 0, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0017 : BasePool := (.node gPool6p31_pool31_part_0015
    gPool6p31_pool31_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0018 : BasePool := (.leaf ⟨((2755, 5510,
    -5510), (-7790, 1805, -2090), (-190, 5890, 5795)), 3, 0, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0019 : BasePool := (.leaf ⟨((1805, -2090, 7790),
    (5890, 5795, 190), (-5510, 5510, 2755)), 3, 0, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0020 : BasePool := (.node gPool6p31_pool31_part_0018
    gPool6p31_pool31_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0021 : BasePool := (.node gPool6p31_pool31_part_0017
    gPool6p31_pool31_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0022 : BasePool := (.leaf ⟨((-3625, 5800,
    -4640), (-7192, -4031, 580), (-1856, 4292, 6815)), 4, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0023 : BasePool := (.leaf ⟨((-4959, -4788, 4560),
    (6612, -3591, 3420), (0, 5700, 5985)), 0, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0024 : BasePool := (.node gPool6p31_pool31_part_0022
    gPool6p31_pool31_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0025 : BasePool := (.leaf ⟨((-4553, -2320, -6496),
    (2320, 6815, -4060), (6496, -4060, -3103)), 4, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0026 : BasePool := (.leaf ⟨((6815, -3248, 3364),
    (-2320, -7511, -2552), (4060, 1160, -7105)), 4, 6, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0027 : BasePool := (.node gPool6p31_pool31_part_0025
    gPool6p31_pool31_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0028 : BasePool := (.node gPool6p31_pool31_part_0024
    gPool6p31_pool31_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0029 : BasePool := (.node gPool6p31_pool31_part_0021
    gPool6p31_pool31_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0030 : BasePool := (.node gPool6p31_pool31_part_0014
    gPool6p31_pool31_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0031 : BasePool := (.leaf ⟨((-6525, 2610, -4350), (4698,
    435, -6786), (-1914, -7830, -1827)), 0, 2, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0032 : BasePool := (.leaf ⟨((-7337, 3016, -2320), (3016,
    1537, -7540), (-2320, -7540, -2465)), 2, 4, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0033 : BasePool := (.node gPool6p31_pool31_part_0031
    gPool6p31_pool31_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0034 : BasePool := (.leaf ⟨((1827, -7830, -1914), (6786,
    435, 4698), (-4350, -2610, 6525)), 0, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0035 : BasePool := (.leaf ⟨((-969, 0, -8208), (0, 8265,
    0),
    (8208, 0, -969)), 0, 3, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0036 : BasePool := (.node gPool6p31_pool31_part_0034
    gPool6p31_pool31_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0037 : BasePool := (.node gPool6p31_pool31_part_0033
    gPool6p31_pool31_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0038 : BasePool := (.leaf ⟨((-5249, 2668, -5800), (-6380,
    -2465, 4640), (-232, 7424, 3625)), 2, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0039 : BasePool := (.leaf ⟨((-855, -4560, 6840), (8208,
    -855, 456), (456, 6840, 4617)), 0, 3, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0040 : BasePool := (.node gPool6p31_pool31_part_0038
    gPool6p31_pool31_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0041 : BasePool := (.leaf ⟨((1537, 3016, -7540), (-3016,
    7337, 2320), (7540, 2320, 2465)), 2, 1, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0042 : BasePool := (.leaf ⟨((-7965, 2190, -270), (1590,
    4995, -6390), (-1530, -6210, -5235)), 0, 0, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0043 : BasePool := (.node gPool6p31_pool31_part_0041
    gPool6p31_pool31_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0044 : BasePool := (.node gPool6p31_pool31_part_0040
    gPool6p31_pool31_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0045 : BasePool := (.node gPool6p31_pool31_part_0037
    gPool6p31_pool31_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0046 : BasePool := (.leaf ⟨((-6973, 3686, 2470), (3914,
    7277, 190), (-2090, 1330, -7885)), 2, 1, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0047 : BasePool := (.leaf ⟨((4541, 1862, -6650), (6650,
    -3325, 3610), (-1862, -7334, -3325)), 2, 4, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0048 : BasePool := (.node gPool6p31_pool31_part_0046
    gPool6p31_pool31_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0049 : BasePool := (.leaf ⟨((-4365, -1110, -6930),
    (-6990,
    -45, 4410), (-630, 8190, -915)), 0, 0, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0050 : BasePool := (.leaf ⟨((1485, -7470, 3210), (7830,
    435,
    -2610), (2190, 3510, 7155)), 0, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0051 : BasePool := (.node gPool6p31_pool31_part_0049
    gPool6p31_pool31_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0052 : BasePool := (.node gPool6p31_pool31_part_0048
    gPool6p31_pool31_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0053 : BasePool := (.leaf ⟨((4995, 990, -6510), (4410,
    5565,
    4230), (4890, -6030, 2835)), 0, 0, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0054 : BasePool := (.leaf ⟨((2835, 1890, -7530), (-7290,
    3405, -1890), (2670, 7290, 2835)), 0, 0, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0055 : BasePool := (.node gPool6p31_pool31_part_0053
    gPool6p31_pool31_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0056 : BasePool := (.leaf ⟨((-1485, 90, 8130), (990,
    8205,
    90), (-8070, 990, -1485)), 0, 0, 18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0057 : BasePool := (.leaf ⟨((5491, -2470, 5662), (-1862,
    -7885, -1634), (5890, -190, -5795)), 3, 3, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0058 : BasePool := (.node gPool6p31_pool31_part_0056
    gPool6p31_pool31_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0059 : BasePool := (.node gPool6p31_pool31_part_0055
    gPool6p31_pool31_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0060 : BasePool := (.node gPool6p31_pool31_part_0052
    gPool6p31_pool31_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0061 : BasePool := (.node gPool6p31_pool31_part_0045
    gPool6p31_pool31_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0062 : BasePool := (.node gPool6p31_pool31_part_0030
    gPool6p31_pool31_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0063 : BasePool := (.leaf ⟨((-1985, -1960, -7780), (5480,
    -6185, 160), (-5860, -5120,
    2785)), 4, 0, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0064 : BasePool := (.leaf ⟨((-1985, 6920, -4060), (-7160,
    -3415, -2320), (-3620, 2960,
    6815)), 4, 0, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0065 : BasePool := (.node gPool6p31_pool31_part_0063
    gPool6p31_pool31_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0066 : BasePool := (.leaf ⟨((2785, 1760, 7580), (-3520,
    7465, -440), (-6940, -3080,
    3265)), 4, 0, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0067 : BasePool := (.leaf ⟨((435, -2610, -7830), (-3510,
    -7155, 2190), (-7470, 3210,
    -1485)), 0, 0, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0068 : BasePool := (.node gPool6p31_pool31_part_0066
    gPool6p31_pool31_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0069 : BasePool := (.node gPool6p31_pool31_part_0065
    gPool6p31_pool31_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0070 : BasePool := (.leaf ⟨((2115, 3270, 7290), (-5970,
    -4365, 3690),
    (5310, -6210, 1245)), 0, 0, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0071 : BasePool := (.leaf ⟨((1805, -7790, 2090), (-1406,
    1805, 7942), (-7942,
    -2090, -931)), 3, 2, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0072 : BasePool := (.node gPool6p31_pool31_part_0070
    gPool6p31_pool31_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0073 : BasePool := (.leaf ⟨((4541, -6650, 1862), (-1862,
    -3325, -7334),
    (6650, 3610, -3325)), 3, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0074 : BasePool := (.leaf ⟨((-589, 2698, -7790), (-8170,
    -1235, 190), (-1102,
    7714, 2755)), 4, 1, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0075 : BasePool := (.node gPool6p31_pool31_part_0073
    gPool6p31_pool31_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0076 : BasePool := (.node gPool6p31_pool31_part_0072
    gPool6p31_pool31_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0077 : BasePool := (.node gPool6p31_pool31_part_0069
    gPool6p31_pool31_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0078 : BasePool := (.leaf ⟨((-2695, 3740, -6860), (7660,
    2695, -1540), (1540, -6860, -4345)), 2, 0, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0079 : BasePool := (.leaf ⟨((-2815, -1420, -7640), (7540,
    -2465, -2320), (-1880, -7760, 2135)), 2, 0, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0080 : BasePool := (.node gPool6p31_pool31_part_0078
    gPool6p31_pool31_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0081 : BasePool := (.leaf ⟨((7465, -3520, 440),
    (1760, 2785, -7580), (3080, 6940, 3265)), 4, 0, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0082 : BasePool := (.leaf ⟨((-1827, -1914, -7830),
    (-1530, 7965, -1590), (7914, 1098, -2115)), 0, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0083 : BasePool := (.node gPool6p31_pool31_part_0081
    gPool6p31_pool31_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0084 : BasePool := (.node gPool6p31_pool31_part_0080
    gPool6p31_pool31_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0085 : BasePool := (.leaf ⟨((-1485,
    4050, 7050), (4950, -5235, 4050), (6450, 4950, -1485)), 0, 0, 8, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0086 : BasePool := (.leaf ⟨((-1485, -90,
    -8130), (-990, 8205, 90), (8070, 990, -1485)), 0, 0, 19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0087 : BasePool := (.node gPool6p31_pool31_part_0085
    gPool6p31_pool31_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0088 : BasePool := (.leaf ⟨((-4225, 2360,
    6700), (-3640, 5975, -4400), (-6100, -5200, -2015)), 2, 0, 3, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0089 : BasePool := (.leaf ⟨((-7735, 800,
    2800), (800, 8225, -140), (-2800, 140, -7775)), 2, 0, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0090 : BasePool := (.node gPool6p31_pool31_part_0088
    gPool6p31_pool31_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0091 : BasePool := (.node gPool6p31_pool31_part_0087
    gPool6p31_pool31_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0092 : BasePool := (.node gPool6p31_pool31_part_0084
    gPool6p31_pool31_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0093 : BasePool := (.node gPool6p31_pool31_part_0077
    gPool6p31_pool31_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0094 : BasePool := (.leaf ⟨((4735, -4760, 4820), (680,
    6185,
    5440), (-6740, -2720, 3935)), 2, 0, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0095 : BasePool := (.leaf ⟨((-1865, 7120, -3760), (3440,
    -2785, -6980), (-7280, -3140, -2335)), 2, 0, 14, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0096 : BasePool := (.node gPool6p31_pool31_part_0094
    gPool6p31_pool31_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0097 : BasePool := (.leaf ⟨((-6535, -4820, 1540), (-5060,
    6215, -2020), (20, -2540, -7865)), 4, 0, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0098 : BasePool := (.leaf ⟨((-3385, 7420, -1340), (-7540,
    -3335, 580), (-20, 1460, 8135)), 4, 0, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0099 : BasePool := (.node gPool6p31_pool31_part_0097
    gPool6p31_pool31_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0100 : BasePool := (.node gPool6p31_pool31_part_0096
    gPool6p31_pool31_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0101 : BasePool := (.leaf ⟨((-2465, 4640, 6380), (6880,
    4535, -640), (-3860, 5120, -5215)), 4, 0, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0102 : BasePool := (.leaf ⟨((3265, 1700, 7400), (4900,
    -6625, -640), (5800, 4640, -3625)), 4, 0, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0103 : BasePool := (.node gPool6p31_pool31_part_0101
    gPool6p31_pool31_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0104 : BasePool := (.leaf ⟨((7255, -1240, -3760), (1960,
    -5695, 5660), (-3440, -5860, -4705)), 4, 0, 14, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0105 : BasePool := (.leaf ⟨((-3213, -1134, 7530), (1650,
    7875, 1890), (-7434, 2238, -2835)), 0, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0106 : BasePool := (.node gPool6p31_pool31_part_0104
    gPool6p31_pool31_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0107 : BasePool := (.node gPool6p31_pool31_part_0103
    gPool6p31_pool31_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0108 : BasePool := (.node gPool6p31_pool31_part_0100
    gPool6p31_pool31_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0109 : BasePool := (.leaf ⟨((-3555, -2610, 6990), (5646,
    -6003, 630), (4878, 5046, 4365)),
    0, 4, 3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0110 : BasePool := (.leaf ⟨((-3891, -162, 7290), (162,
    8259,
    270), (-7290, 270, -3885)), 0, 4, 13,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0111 : BasePool := (.node gPool6p31_pool31_part_0109
    gPool6p31_pool31_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0112 : BasePool := (.leaf ⟨((1725, -4950, 6390), (7686,
    3027, 270), (-2502, 5886, 5235)), 0, 4, 17,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0113 : BasePool := (.leaf ⟨((-5565, -990, -6030), (6030,
    -2211, -5202), (-990, -7902, 2211)), 0, 6, 8,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0114 : BasePool := (.node gPool6p31_pool31_part_0112
    gPool6p31_pool31_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0115 : BasePool := (.node gPool6p31_pool31_part_0111
    gPool6p31_pool31_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0116 : BasePool := (.leaf ⟨((-6045, -162, -5634), (-1890,
    -7725, 2250), (-5310, 2934,
    5613)), 0, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0117 : BasePool := (.leaf ⟨((-2115, 5310, 5970), (6990,
    4221, -1278), (-3870, 4722,
    -5571)), 0, 6, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0118 : BasePool := (.node gPool6p31_pool31_part_0116
    gPool6p31_pool31_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0119 : BasePool := (.leaf ⟨((-5085, -270, 6510), (5670,
    3885, 4590), (-3210,
    7290, -2205)), 0, 0, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0120 : BasePool := (.leaf ⟨((4995, -1590, 6390), (-2190,
    -7965, -270), (6210, -1530,
    -5235)), 0, 0, 12, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0121 : BasePool := (.node gPool6p31_pool31_part_0119
    gPool6p31_pool31_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0122 : BasePool := (.node gPool6p31_pool31_part_0118
    gPool6p31_pool31_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0123 : BasePool := (.node gPool6p31_pool31_part_0115
    gPool6p31_pool31_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0124 : BasePool := (.node gPool6p31_pool31_part_0108
    gPool6p31_pool31_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0125 : BasePool := (.node gPool6p31_pool31_part_0093
    gPool6p31_pool31_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0126 : BasePool := (.node gPool6p31_pool31_part_0062
    gPool6p31_pool31_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0127 : BasePool := (.leaf ⟨((1015, 5800,
    -5800), (200, 5825, 5860), (8200, -860, 575)), 2, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0128 : BasePool := (.leaf ⟨((3265, -7400, 1700),
    (-5800, -3625, -4640), (4900, 640, -6625)), 2, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0129 : BasePool := (.node gPool6p31_pool31_part_0127
    gPool6p31_pool31_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0130 : BasePool := (.leaf ⟨((-385, 6380,
    -5240), (7060, -2465, -3520), (-4280, -4640, -5335)), 2, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0131 : BasePool := (.leaf ⟨((7105, 1960,
    3740), (1160, -7945, 1960), (4060, -1160, -7105)), 2, 0, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0132 : BasePool := (.node gPool6p31_pool31_part_0130
    gPool6p31_pool31_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0133 : BasePool := (.node gPool6p31_pool31_part_0129
    gPool6p31_pool31_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0134 : BasePool := (.leaf ⟨((-1535, -4760, -6580), (8120,
    -1015, -1160), (-140, -6680, 4865)), 2, 0, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0135 : BasePool := (.leaf ⟨((7735, -2800, -800), (-2800,
    -7775, 140), (-800, 140, -8225)), 3, 0, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0136 : BasePool := (.node gPool6p31_pool31_part_0134
    gPool6p31_pool31_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0137 : BasePool := (.leaf ⟨((-4985, 5660, -3380), (4780,
    185, -6740), (-4540, -6020, -3385)), 3, 0, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0138 : BasePool := (.leaf ⟨((-65, -280, 8260), (3640,
    7415,
    280), (-7420, 3640, 65)), 3, 0, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0139 : BasePool := (.node gPool6p31_pool31_part_0137
    gPool6p31_pool31_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0140 : BasePool := (.node gPool6p31_pool31_part_0136
    gPool6p31_pool31_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0141 : BasePool := (.node gPool6p31_pool31_part_0133
    gPool6p31_pool31_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0142 : BasePool := (.leaf ⟨((-7105, 4060, -1160), (2140,
    1505, -7840), (-3640, -7040, -2345)), 4, 0, 4,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0143 : BasePool := (.leaf ⟨((-3625, 5800, -4640), (7400,
    3265, -1700), (640, -4900, -6625)), 4, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0144 : BasePool := (.node gPool6p31_pool31_part_0142
    gPool6p31_pool31_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0145 : BasePool := (.leaf ⟨((-65, -280, -8260), (3640,
    7415,
    -280), (7420, -3640, 65)), 4, 0, 12, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0146 : BasePool := (.leaf ⟨((-1971, 7722, -2190), (-8022,
    -1971, 270), (-270, 2190, 7965)), 0, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0147 : BasePool := (.node gPool6p31_pool31_part_0145
    gPool6p31_pool31_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0148 : BasePool := (.node gPool6p31_pool31_part_0144
    gPool6p31_pool31_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0149 : BasePool := (.leaf ⟨((4995, -4890, 4410), (3114,
    -3123, -6990), (5802, 5886, -45)), 0, 1, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0150 : BasePool := (.leaf ⟨((-2547, -7746, 1350), (6030,
    -2835, -4890), (5046, -522, 6525)), 0, 1, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0151 : BasePool := (.node gPool6p31_pool31_part_0149
    gPool6p31_pool31_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0152 : BasePool := (.leaf ⟨((-2211, 7902, -990), (5202,
    2211, 6030), (6030, 990, -5565)), 0, 1, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0153 : BasePool := (.leaf ⟨((8205, 90, 990), (-666,
    -5613,
    6030), (738, -6066, -5565)), 0, 1, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0154 : BasePool := (.node gPool6p31_pool31_part_0152
    gPool6p31_pool31_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0155 : BasePool := (.node gPool6p31_pool31_part_0151
    gPool6p31_pool31_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0156 : BasePool := (.node gPool6p31_pool31_part_0148
    gPool6p31_pool31_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0157 : BasePool := (.node gPool6p31_pool31_part_0141
    gPool6p31_pool31_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0158 : BasePool := (.leaf ⟨((-4803, -4554, -4950),
    (-4950,
    -1725, 6390), (-4554, 6678,
    -1725)), 0, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0159 : BasePool := (.leaf ⟨((6237, 5166, 1650), (4830,
    -6435, 1890), (2466, -462,
    -7875)), 0, 1, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0160 : BasePool := (.node gPool6p31_pool31_part_0158
    gPool6p31_pool31_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0161 : BasePool := (.leaf ⟨((-5613, -5310, -2934),
    (-5634,
    6045, -162), (2250,
    1890, -7725)), 0, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0162 : BasePool := (.leaf ⟨((-2211, -990, 7902), (6030,
    -5565, 990), (5202, 6030,
    2211)), 0, 2, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0163 : BasePool := (.node gPool6p31_pool31_part_0161
    gPool6p31_pool31_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0164 : BasePool := (.node gPool6p31_pool31_part_0160
    gPool6p31_pool31_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0165 : BasePool := (.leaf ⟨((-819, -2730, 7758), (-4410,
    -6435, -2730),
    (6942, -4410, -819)), 0, 2, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0166 : BasePool := (.leaf ⟨((-1485, 90, -8130), (5862,
    -5715, -1134),
    (-5634, -5970, 963)), 0, 2, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0167 : BasePool := (.node gPool6p31_pool31_part_0165
    gPool6p31_pool31_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0168 : BasePool := (.leaf ⟨((-3891, 7290, 162), (-7290,
    -3885,
    -270), (-162, -270, 8259)), 0, 2, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0169 : BasePool := (.leaf ⟨((-8205, -90, -990), (522,
    -7395,
    -3654),
    (-846, -3690, 7347)), 0, 2, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0170 : BasePool := (.node gPool6p31_pool31_part_0168
    gPool6p31_pool31_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0171 : BasePool := (.node gPool6p31_pool31_part_0167
    gPool6p31_pool31_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0172 : BasePool := (.node gPool6p31_pool31_part_0164
    gPool6p31_pool31_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0173 : BasePool := (.leaf ⟨((3, 1350, -8154), (2646,
    -7725, -1278), (-7830, -2610, -435)), 0, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0174 : BasePool := (.leaf ⟨((963, 8130, -1134), (5634,
    -1485,
    -5862), (-5970, -90, -5715)), 0, 3, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0175 : BasePool := (.node gPool6p31_pool31_part_0173
    gPool6p31_pool31_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0176 : BasePool := (.leaf ⟨((-5565, -990, -6030), (-738,
    8205, -666), (6066, 90, -5613)), 0, 3, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0177 : BasePool := (.leaf ⟨((2349, -6510, 4518), (2610,
    5085,
    5970), (-7482, -270, 3501)), 0, 3, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0178 : BasePool := (.node gPool6p31_pool31_part_0176
    gPool6p31_pool31_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0179 : BasePool := (.node gPool6p31_pool31_part_0175
    gPool6p31_pool31_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0180 : BasePool := (.leaf ⟨((-4365, -3690, 5970),
    (-6342, 5085, -1494), (-3006, -5370, -5517)), 0, 3, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0181 : BasePool := (.leaf ⟨((861, 8190, 702), (-8190,
    915, -630), (-702, -630, 8211)), 0, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0182 : BasePool := (.node gPool6p31_pool31_part_0180
    gPool6p31_pool31_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0183 : BasePool := (.leaf ⟨((-2205, 4590, -6510), (-6942,
    2205, 3906), (3906, 6510, 3267)), 0, 3, 14, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0184 : BasePool := (.leaf ⟨((-867, -7794, 2610), (7650,
    -1725,
    -2610), (3006, 2142, 7395)), 0, 4, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0185 : BasePool := (.node gPool6p31_pool31_part_0183
    gPool6p31_pool31_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0186 : BasePool := (.node gPool6p31_pool31_part_0182
    gPool6p31_pool31_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0187 : BasePool := (.node gPool6p31_pool31_part_0179
    gPool6p31_pool31_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0188 : BasePool := (.node gPool6p31_pool31_part_0172
    gPool6p31_pool31_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0189 : BasePool := (.node gPool6p31_pool31_part_0157
    gPool6p31_pool31_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0190 : BasePool := (.leaf ⟨((3885, 5670, -4590), (5994,
    483,
    5670), (4158, -5994, -3885)), 0, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0191 : BasePool := (.leaf ⟨((6045,
    1890, 5310), (5454, 3, -6210), (-1422, 8046, -1245)), 0, 4, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0192 : BasePool := (.node gPool6p31_pool31_part_0190
    gPool6p31_pool31_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0193 : BasePool := (.leaf ⟨((45,
    -4410, -6990), (-4026, 6093, -3870), (7218, 3426, -2115)), 0, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0194 : BasePool := (.leaf ⟨((-1677,
    -3114, 7470), (-4410, -6045, -3510), (6786, -4698, -435)), 0, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0195 : BasePool := (.node gPool6p31_pool31_part_0193
    gPool6p31_pool31_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0196 : BasePool := (.node gPool6p31_pool31_part_0192
    gPool6p31_pool31_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0197 : BasePool := (.leaf ⟨((-1485, 7830, -2190), (-1914,
    1827, 7830), (7902, 1914, 1485)), 0, 4, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0198 : BasePool := (.leaf ⟨((-915, 8190, 630), (8190,
    861,
    702), (630, 702, -8211)), 0, 6, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0199 : BasePool := (.node gPool6p31_pool31_part_0197
    gPool6p31_pool31_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0200 : BasePool := (.leaf ⟨((2205, 2454, 7578), (7290,
    2547,
    -2946), (-3210, 7470, -1485)), 0, 6, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0201 : BasePool := (.leaf ⟨((-6525, 1914, 4698), (1350,
    -6723, 4614), (4890, 4410, 4995)), 0, 6, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0202 : BasePool := (.node gPool6p31_pool31_part_0200
    gPool6p31_pool31_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0203 : BasePool := (.node gPool6p31_pool31_part_0199
    gPool6p31_pool31_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0204 : BasePool := (.node gPool6p31_pool31_part_0196
    gPool6p31_pool31_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0205 : BasePool := (.leaf ⟨((-1485, -1914, 7902), (-7830,
    -1827, -1914), (2190, -7830, -1485)), 0,
    6, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0206 : BasePool := (.leaf ⟨((-3885, -1782, -7074),
    (-7290,
    1245, 3690), (270, 7974, -2157)), 0, 6, 18,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0207 : BasePool := (.node gPool6p31_pool31_part_0205
    gPool6p31_pool31_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0208 : BasePool := (.leaf ⟨((1485, -2190, -7830), (-4050,
    -7101, 1218), (-7050, 3618, -2349)), 0, 6,
    19, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0209 : BasePool := (.leaf ⟨((-4031, 7192, -580), (7160,
    3905, -1340), (-892, -1156, -8135)), 2, 1, 10,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0210 : BasePool := (.node gPool6p31_pool31_part_0208
    gPool6p31_pool31_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0211 : BasePool := (.node gPool6p31_pool31_part_0207
    gPool6p31_pool31_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0212 : BasePool := (.leaf ⟨((-575, 7900, 2360), (-4252,
    -2311, 6700), (7064, -748, 4225)),
    2, 1, 11, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0213 : BasePool := (.leaf ⟨((-3871, 6272, -3740), (4400,
    -1375, -6860), (-5828, -5204, -2695)), 2,
    1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0214 : BasePool := (.node gPool6p31_pool31_part_0212
    gPool6p31_pool31_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0215 : BasePool := (.leaf ⟨((-1495, -6040, 5440), (-104,
    5545, 6128), (-8128, 1040, -1079)),
    2, 2, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0216 : BasePool := (.leaf ⟨((-2551, -3640, -6968), (6968,
    2345, -3776), (3640, -7040, 2345)), 2, 2,
    6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0217 : BasePool := (.node gPool6p31_pool31_part_0215
    gPool6p31_pool31_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0218 : BasePool := (.node gPool6p31_pool31_part_0214
    gPool6p31_pool31_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0219 : BasePool := (.node gPool6p31_pool31_part_0211
    gPool6p31_pool31_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0220 : BasePool := (.node gPool6p31_pool31_part_0204
    gPool6p31_pool31_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0221 : BasePool := (.leaf ⟨((-3167, 3760, 6644), (-5440,
    3935, -4820),
    (-5356, -6220, 967)), 2, 2, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0222 : BasePool := (.leaf ⟨((-1567, -7900, -1856),
    (-8060,
    1735, -580), (944,
    1700, -8033)), 2, 2, 14, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0223 : BasePool := (.node gPool6p31_pool31_part_0221
    gPool6p31_pool31_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0224 : BasePool := (.leaf ⟨((3385, -6740, 3380), (-7244,
    -3935, -592),
    (2092, -2720, -7519)), 2, 2, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0225 : BasePool := (.leaf ⟨((7679, 2828, -1160), (3020,
    -6535, 4060), (472,
    -4196, -7105)), 2, 4, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0226 : BasePool := (.node gPool6p31_pool31_part_0224
    gPool6p31_pool31_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0227 : BasePool := (.node gPool6p31_pool31_part_0223
    gPool6p31_pool31_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0228 : BasePool := (.leaf ⟨((-7127, -4064, -1000), (-736,
    -727,
    8200), (-4120, 7160, 265)), 2, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0229 : BasePool := (.leaf ⟨((5063, 5516, -3500), (-5684,
    1537, -5800),
    (-3220, 5960, 4735)), 2, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0230 : BasePool := (.node gPool6p31_pool31_part_0228
    gPool6p31_pool31_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0231 : BasePool := (.leaf ⟨((-2519, -5408, 5720), (2080,
    5335,
    5960), (-7592, 3256, -265)), 2, 4, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0232 : BasePool := (.leaf ⟨((-5369, -1508, -6100),
    (-2140,
    -7105,
    3640), (-5908, 3944, 4225)), 2, 4, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0233 : BasePool := (.node gPool6p31_pool31_part_0231
    gPool6p31_pool31_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0234 : BasePool := (.node gPool6p31_pool31_part_0230
    gPool6p31_pool31_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0235 : BasePool := (.node gPool6p31_pool31_part_0227
    gPool6p31_pool31_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0236 : BasePool := (.leaf ⟨((7879, 1828,
    1700), (580, -6815, 4640), (2428, -4304, -6625)), 2, 4, 17, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0237 : BasePool := (.leaf ⟨((2615, -3760, 6880),
    (-6320, -5303, -496), (4640, -5104, -4553)), 2, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0238 : BasePool := (.node gPool6p31_pool31_part_0236
    gPool6p31_pool31_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0239 : BasePool := (.leaf ⟨((4105, 3256,
    6392), (440, -7465, 3520), (7160, -1408, -3881)), 2, 6, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0240 : BasePool := (.leaf ⟨((-7585, -140, -3280),
    (1516, 7175, -3812), (2912, -4100, -6559)), 3, 2, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0241 : BasePool := (.node gPool6p31_pool31_part_0239
    gPool6p31_pool31_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0242 : BasePool := (.node gPool6p31_pool31_part_0238
    gPool6p31_pool31_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0243 : BasePool := (.leaf ⟨((3847,
    -3196, 6580), (-3196, 5953, 4760), (-6580, -4760, 1535)), 3, 4, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0244 : BasePool := (.leaf ⟨((1415,
    -6644, -4708), (-8140, -1025, -1000), (220, 4808, -6719)), 3, 6, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0245 : BasePool := (.node gPool6p31_pool31_part_0243
    gPool6p31_pool31_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0246 : BasePool := (.leaf ⟨((3457, 4376, -6100), (1576,
    6143, 5300), (7340, -3380, 1735)), 4, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0247 : BasePool := (.leaf ⟨((-4873,
    -2264, 6280), (4136, -7127, 640), (5240, 3520, 5335)), 4, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0248 : BasePool := (.node gPool6p31_pool31_part_0246
    gPool6p31_pool31_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0249 : BasePool := (.node gPool6p31_pool31_part_0245
    gPool6p31_pool31_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0250 : BasePool := (.node gPool6p31_pool31_part_0242
    gPool6p31_pool31_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0251 : BasePool := (.node gPool6p31_pool31_part_0235
    gPool6p31_pool31_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0252 : BasePool := (.node gPool6p31_pool31_part_0220
    gPool6p31_pool31_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0253 : BasePool := (.node gPool6p31_pool31_part_0189
    gPool6p31_pool31_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0254 : BasePool := (.node gPool6p31_pool31_part_0126
    gPool6p31_pool31_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0255 : BasePool := (.leaf ⟨((575, 7900, -2360), (7972,
    71,
    2180), (2104,
    -2428, -7615)), 4, 1, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0256 : BasePool := (.leaf ⟨((-5279, 6128, 1700), (-5120,
    -2785, -5860), (-3772,
    -4796, 5575)), 4, 1, 11, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0257 : BasePool := (.node gPool6p31_pool31_part_0255
    gPool6p31_pool31_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0258 : BasePool := (.leaf ⟨((6905, -860, -4460), (-1532,
    7199, -3760),
    (4276, 3968, 5855)), 4, 1, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0259 : BasePool := (.leaf ⟨((505, 1340, -8140), (-2876,
    -7615, -1432),
    (-7732, 2920, 1)), 4, 3, 3, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0260 : BasePool := (.node gPool6p31_pool31_part_0258
    gPool6p31_pool31_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0261 : BasePool := (.node gPool6p31_pool31_part_0257
    gPool6p31_pool31_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0262 : BasePool := (.leaf ⟨((1975, -640, 8000), (-6784,
    -4535,
    1312), (4288, -6880, -1609)), 4, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0263 : BasePool := (.leaf ⟨((5831, -3740, -4508), (1508,
    7105,
    -3944), (5660, 1960, 5695)), 4, 3, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0264 : BasePool := (.node gPool6p31_pool31_part_0262
    gPool6p31_pool31_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0265 : BasePool := (.leaf ⟨((5545, -6040, 1040), (-104,
    -1495,
    -8128), (6128, 5440, -1079)), 4, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0266 : BasePool := (.leaf ⟨((-8063, -1516, -1000), (1684,
    -4537,
    -6700), (680, -6740, 4735)), 4, 4, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0267 : BasePool := (.node gPool6p31_pool31_part_0265
    gPool6p31_pool31_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0268 : BasePool := (.node gPool6p31_pool31_part_0264
    gPool6p31_pool31_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0269 : BasePool := (.node gPool6p31_pool31_part_0261
    gPool6p31_pool31_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0270 : BasePool := (.leaf ⟨((3455, 2260,
    -7160), (7468, -1849, 3020), (-776, -7732, -2815)), 4, 4, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0271 : BasePool := (.leaf ⟨((959, -3512, 7420),
    (-6520, -4865, -1460), (4988, -5684, -3335)), 4, 4, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0272 : BasePool := (.node gPool6p31_pool31_part_0270
    gPool6p31_pool31_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0273 : BasePool := (.leaf ⟨((-3713, -3016,
    6740), (-7384, 1537, -3380), (-20, -7540, -3385)), 4, 4, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0274 : BasePool := (.leaf ⟨((-343, 2824, -7760),
    (-6776, 4343, 1880), (4720, 6440, 2135)), 4, 4, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0275 : BasePool := (.node gPool6p31_pool31_part_0273
    gPool6p31_pool31_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0276 : BasePool := (.node gPool6p31_pool31_part_0272
    gPool6p31_pool31_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0277 : BasePool := (.leaf ⟨((5575, -6100,
    140), (-5708, -5281, -2800), (2156, 1792, -7775)), 4, 4, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0278 : BasePool := (.leaf ⟨((-3905, -1156,
    -7192), (-1340, 8135, -580), (7160, 892, -4031)), 4, 6, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0279 : BasePool := (.node gPool6p31_pool31_part_0277
    gPool6p31_pool31_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0280 : BasePool := (.leaf ⟨((-1505, 4004,
    -7072), (8060, -185, -1820), (-1040, -7228, -3871)), 4, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0281 : BasePool := (.leaf ⟨((-5545, -1616,
    -5912), (1040, -8105, 1240), (-6040, 88, 5641)), 4, 6, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0282 : BasePool := (.node gPool6p31_pool31_part_0280
    gPool6p31_pool31_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0283 : BasePool := (.node gPool6p31_pool31_part_0279
    gPool6p31_pool31_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0284 : BasePool := (.node gPool6p31_pool31_part_0276
    gPool6p31_pool31_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0285 : BasePool := (.node gPool6p31_pool31_part_0269
    gPool6p31_pool31_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0286 : BasePool := (.leaf ⟨((1415, 2068, 7876), (6380,
    -5249, 232), (5060, 6040, -2495)), 4, 6, 6, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0287 : BasePool := (.leaf ⟨((4295, -5732, -4124), (3940,
    5951, -4168), (5860, 200, 5825)), 4, 6, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0288 : BasePool := (.node gPool6p31_pool31_part_0286
    gPool6p31_pool31_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0289 : BasePool := (.leaf ⟨((2815, 7640, -1420), (-7160,
    3137, 2684), (3020, 316, 7687)), 4, 6, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0290 : BasePool := (.leaf ⟨((3335,
    4060, -6380), (1820, 6337, 4984), (7340, -3416, 1663)), 4, 6, 13, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0291 : BasePool := (.node gPool6p31_pool31_part_0289
    gPool6p31_pool31_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0292 : BasePool := (.node gPool6p31_pool31_part_0288
    gPool6p31_pool31_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0293 : BasePool := (.leaf ⟨((1975, 5312, -6016), (8000,
    -809, 1912), (640, -6280, -5335)), 4, 6, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0294 : BasePool := (.leaf ⟨((-4345, -2156, -6692), (5740,
    3455, -4840), (4060, -7192, -319)), 4, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0295 : BasePool := (.node gPool6p31_pool31_part_0293
    gPool6p31_pool31_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0296 : BasePool := (.leaf ⟨((-2349, 1218, 7830), (-7482,
    2349, -2610), (-2610, -7830, 435)), 0, 1, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0297 : BasePool := (.leaf ⟨((-1827, 4350, -6786), (1914,
    -6525, -4698), (-7830, -2610, 435)), 0, 2, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0298 : BasePool := (.node gPool6p31_pool31_part_0296
    gPool6p31_pool31_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0299 : BasePool := (.node gPool6p31_pool31_part_0295
    gPool6p31_pool31_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0300 : BasePool := (.node gPool6p31_pool31_part_0292
    gPool6p31_pool31_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0301 : BasePool := (.leaf ⟨((-855, 4560, 6840), (-8208,
    -855, -456), (456, -6840, 4617)), 0, 3, 0,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0302 : BasePool := (.leaf ⟨((-7105, 4060, -1160), (3364,
    6815, 3248), (2552, 2320, -7511)), 4, 3, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0303 : BasePool := (.node gPool6p31_pool31_part_0301
    gPool6p31_pool31_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0304 : BasePool := (.leaf ⟨((435, -2610, 7830), (-3510,
    -7155, -2190), (7470, -3210, -1485)), 0, 0, 4,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0305 : BasePool := (.leaf ⟨((5235, -270, -6390), (-1530,
    7965, -1590), (6210, 2190, 4995)), 0, 0, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0306 : BasePool := (.node gPool6p31_pool31_part_0304
    gPool6p31_pool31_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0307 : BasePool := (.node gPool6p31_pool31_part_0303
    gPool6p31_pool31_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0308 : BasePool := (.leaf ⟨((5795, 4826, 3382), (5510,
    -2755, -5510), (-2090, 6118, -5149)), 2, 6,
    0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0309 : BasePool := (.leaf ⟨((-2755, 7714, -1102), (190,
    1235, 8170), (7790, 2698, -589)), 3, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0310 : BasePool := (.node gPool6p31_pool31_part_0308
    gPool6p31_pool31_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0311 : BasePool := (.leaf ⟨((1235, 190, 8170), (7714,
    -2755,
    -1102), (2698, 7790, -589)), 4, 3, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0312 : BasePool := (.leaf ⟨((-2115, -7830, -1590), (7914,
    -1827, -1530), (1098, -1914, 7965)), 0, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0313 : BasePool := (.node gPool6p31_pool31_part_0311
    gPool6p31_pool31_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0314 : BasePool := (.node gPool6p31_pool31_part_0310
    gPool6p31_pool31_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0315 : BasePool := (.node gPool6p31_pool31_part_0307
    gPool6p31_pool31_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0316 : BasePool := (.node gPool6p31_pool31_part_0300
    gPool6p31_pool31_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0317 : BasePool := (.node gPool6p31_pool31_part_0285
    gPool6p31_pool31_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0318 : BasePool := (.leaf ⟨((2925, 7650, -1110), (354,
    1053,
    8190), (7722,
    -2946, 45)), 0, 4, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0319 : BasePool := (.leaf ⟨((6045, 5310, -1890), (-3510,
    5715, 4830), (4410, -2730,
    6435)), 0, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0320 : BasePool := (.node gPool6p31_pool31_part_0318
    gPool6p31_pool31_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0321 : BasePool := (.leaf ⟨((-8105, 1040, 1240), (-1040,
    1505, -8060), (-1240,
    -8060, -1345)), 3, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0322 : BasePool := (.leaf ⟨((-4345, 1540, 6860), (6860,
    2695, 3740), (-1540, 7660,
    -2695)), 3, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0323 : BasePool := (.node gPool6p31_pool31_part_0321
    gPool6p31_pool31_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0324 : BasePool := (.node gPool6p31_pool31_part_0320
    gPool6p31_pool31_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0325 : BasePool := (.leaf ⟨((1735, 3380, 7340), (-8060,
    185,
    1820), (580,
    -7540, 3335)), 4, 0, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0326 : BasePool := (.leaf ⟨((-3335, -4780, -5860), (4060,
    -6535, 3020), (-6380,
    -1660, 4985)), 4, 0, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0327 : BasePool := (.node gPool6p31_pool31_part_0325
    gPool6p31_pool31_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0328 : BasePool := (.leaf ⟨((-6335, -5080, -1540),
    (-1160,
    -1015, 8120),
    (-5180, 6440, 65)), 4, 0, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0329 : BasePool := (.leaf ⟨((5565, 4230, -4410), (2826,
    3507, 6930), (5418,
    -6174, 915)), 0, 4, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0330 : BasePool := (.node gPool6p31_pool31_part_0328
    gPool6p31_pool31_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0331 : BasePool := (.node gPool6p31_pool31_part_0327
    gPool6p31_pool31_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0332 : BasePool := (.node gPool6p31_pool31_part_0324
    gPool6p31_pool31_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0333 : BasePool := (.leaf ⟨((-1971, -7722, 2190), (8022,
    -1971, 270), (270, 2190, 7965)), 0, 4, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0334 : BasePool := (.leaf ⟨((5613, 6066, -90), (6030,
    -5565,
    990),
    (666, -738, -8205)), 0, 4, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0335 : BasePool := (.node gPool6p31_pool31_part_0333
    gPool6p31_pool31_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0336 : BasePool := (.leaf ⟨((915, 4410, -6930), (-4410,
    -5619, -4158),
    (-6930, 4158, 1731)), 0, 6, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0337 : BasePool := (.leaf ⟨((-7395, -3654, 522), (-90,
    1347,
    8154), (-3690,
    7290, -1245)), 0, 6, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0338 : BasePool := (.node gPool6p31_pool31_part_0336
    gPool6p31_pool31_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0339 : BasePool := (.node gPool6p31_pool31_part_0335
    gPool6p31_pool31_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0340 : BasePool := (.leaf ⟨((3361, -6752, 3380), (-3760,
    -4705,
    -5660), (6548, 764, -4985)), 2, 1, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0341 : BasePool := (.leaf ⟨((127, 7636, -3160), (-8236,
    377,
    580),
    (680, 3140, 7615)), 2, 1, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0342 : BasePool := (.node gPool6p31_pool31_part_0340
    gPool6p31_pool31_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0343 : BasePool := (.leaf ⟨((-319, -7192, 4060), (-4840,
    3455, 5740),
    (-6692, -2156, -4345)), 2, 1, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0344 : BasePool := (.leaf ⟨((-7519, -592, -3380), (2720,
    3935, -6740),
    (2092, -7244, -3385)), 2, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0345 : BasePool := (.node gPool6p31_pool31_part_0343
    gPool6p31_pool31_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0346 : BasePool := (.node gPool6p31_pool31_part_0342
    gPool6p31_pool31_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0347 : BasePool := (.node gPool6p31_pool31_part_0339
    gPool6p31_pool31_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0348 : BasePool := (.node gPool6p31_pool31_part_0332
    gPool6p31_pool31_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0349 : BasePool := (.leaf ⟨((-7175, -4100,
    140), (-388, 959, 8200), (-4084, 7112, -1025)), 2, 4, 5, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0350 : BasePool := (.leaf ⟨((5249, 232, -6380),
    (2360, -7745, 1660), (-5932, -2876, -4985)), 4, 1, 12, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0351 : BasePool := (.node gPool6p31_pool31_part_0349
    gPool6p31_pool31_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0352 : BasePool := (.leaf ⟨((6457, 4124,
    -3100), (3676, -193, 7400), (3620, -7160, -1985)), 4, 4, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0353 : BasePool := (.leaf ⟨((2815, 7160, 3020),
    (7640, -3137, 316), (1420, 2684, -7687)), 4, 6, 8, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0354 : BasePool := (.node gPool6p31_pool31_part_0352
    gPool6p31_pool31_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0355 : BasePool := (.node gPool6p31_pool31_part_0351
    gPool6p31_pool31_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0356 : BasePool := (.leaf ⟨((-1805,
    -5510, -5890), (-7790, 2755, -190), (2090, 5510, -5795)), 2, 0, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0357 : BasePool := (.leaf ⟨((1235, 190,
    -8170), (2470, -7885, 190), (-7790, -2470, -1235)), 3, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0358 : BasePool := (.node gPool6p31_pool31_part_0356
    gPool6p31_pool31_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0359 : BasePool := (.leaf ⟨((-2465,
    -2320, -7540), (-2320, -7337, 3016), (-7540, 3016, 1537)), 4, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0360 : BasePool := (.leaf ⟨((841, -7888,
    2320), (-2320, -2465, -7540), (7888, 116, -2465)), 3, 4, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0361 : BasePool := (.node gPool6p31_pool31_part_0359
    gPool6p31_pool31_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0362 : BasePool := (.node gPool6p31_pool31_part_0358
    gPool6p31_pool31_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0363 : BasePool := (.node gPool6p31_pool31_part_0355
    gPool6p31_pool31_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0364 : BasePool := (.leaf ⟨((-4959, 4788, -4560), (-6612,
    -3591, 3420), (0, 5700, 5985)), 0, 1, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0365 : BasePool := (.leaf ⟨((-2465, 4640, -6380), (-2320,
    -6815, -4060), (-7540, 580, 3335)), 3, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0366 : BasePool := (.node gPool6p31_pool31_part_0364
    gPool6p31_pool31_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0367 : BasePool := (.leaf ⟨((3629, 4978, -5510), (-5890,
    -1805, -5510), (-4522, 6346, 2755)), 4, 4, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0368 : BasePool := (.leaf ⟨((-7885, 1330, -2090), (2318,
    1501, -7790), (-874, -8018, -1805)), 4, 4, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0369 : BasePool := (.node gPool6p31_pool31_part_0367
    gPool6p31_pool31_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0370 : BasePool := (.node gPool6p31_pool31_part_0366
    gPool6p31_pool31_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0371 : BasePool := (.leaf ⟨((-6815, -2320, -4060), (2960,
    3415, -6920), (3620, -7160, -1985)), 4, 0, 5,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0372 : BasePool := (.leaf ⟨((-1341, -5862, -5670), (6138,
    -4509, 3210), (-5370, -3690, 5085)), 0, 4, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0373 : BasePool := (.node gPool6p31_pool31_part_0371
    gPool6p31_pool31_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0374 : BasePool := (.leaf ⟨((57, 3420, -7524), (-7524,
    3135,
    1368), (3420, 6840, 3135)), 0, 2, 0,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0375 : BasePool := (.leaf ⟨((3455, 4840, 5740), (-6040,
    5545, -1040), (-4460, -3760, 5855)), 4, 0, 14,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0376 : BasePool := (.node gPool6p31_pool31_part_0374
    gPool6p31_pool31_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0377 : BasePool := (.node gPool6p31_pool31_part_0373
    gPool6p31_pool31_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0378 : BasePool := (.node gPool6p31_pool31_part_0370
    gPool6p31_pool31_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0379 : BasePool := (.node gPool6p31_pool31_part_0363
    gPool6p31_pool31_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0380 : BasePool := (.node gPool6p31_pool31_part_0348
    gPool6p31_pool31_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0381 : BasePool := (.node gPool6p31_pool31_part_0317
    gPool6p31_pool31_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0382 : BasePool := (.leaf ⟨((-2615, -1120, 7760), (-4640,
    6815, -580), (-6320, -4540, -2785)), 4, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0383 : BasePool := (.leaf ⟨((-1725, -7650, -2610), (-126,
    -2643, 7830), (-8082, 1674, 435)), 0, 1, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0384 : BasePool := (.node gPool6p31_pool31_part_0382
    gPool6p31_pool31_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0385 : BasePool := (.leaf ⟨((6045, 1890, -5310), (-162,
    -7725, -2934), (-5634, 2250, -5613)), 0, 3, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0386 : BasePool := (.leaf ⟨((-4995, -6390, -1590),
    (-1974,
    3357, -7290), (6282, -4026, -3555)), 0, 4, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0387 : BasePool := (.node gPool6p31_pool31_part_0385
    gPool6p31_pool31_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0388 : BasePool := (.node gPool6p31_pool31_part_0384
    gPool6p31_pool31_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0389 : BasePool := (.leaf ⟨((-45, 1110,
    8190), (-666, 8163, -1110), (-8238, -666, 45)), 0, 4, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0390 : BasePool := (.leaf ⟨((-6435, -1386, 4998),
    (-2730, 7677, -1386), (-4410, -2730, -6435)), 0, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0391 : BasePool := (.node gPool6p31_pool31_part_0389
    gPool6p31_pool31_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0392 : BasePool := (.leaf ⟨((-1705, -3760,
    -7160), (-7888, -841, 2320), (-1784, 7312, -3415)), 2, 4, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0393 : BasePool := (.leaf ⟨((2825, -5704,
    5272), (2360, 5975, 5200), (-7400, -272, 3671)), 2, 6, 13, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0394 : BasePool := (.node gPool6p31_pool31_part_0392
    gPool6p31_pool31_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0395 : BasePool := (.node gPool6p31_pool31_part_0391
    gPool6p31_pool31_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0396 : BasePool := (.node gPool6p31_pool31_part_0388
    gPool6p31_pool31_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0397 : BasePool := (.leaf ⟨((-4031, -7192, 580), (-7160,
    3905, -1340), (892, -1156, -8135)), 3, 4, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0398 : BasePool := (.leaf ⟨((-7127, -736, -4120), (4064,
    727, -7160), (1000, -8200, -265)), 4, 1, 13, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0399 : BasePool := (.node gPool6p31_pool31_part_0397
    gPool6p31_pool31_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0400 : BasePool := (.leaf ⟨((7175, -4100, -140), (-3812,
    -6559, -3280), (1516, 2912, -7585)), 4, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0401 : BasePool := (.leaf ⟨((3905, -1340, -7160), (7228,
    1721, 3620), (904, -7972, 1985)), 4, 4, 8, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0402 : BasePool := (.node gPool6p31_pool31_part_0400
    gPool6p31_pool31_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0403 : BasePool := (.node gPool6p31_pool31_part_0399
    gPool6p31_pool31_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0404 : BasePool := (.leaf ⟨((-2135, 1880, 7760), (-6440,
    4343, -2824), (-4720, -6776, 343)), 4, 6, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0405 : BasePool := (.leaf ⟨((-5795, 190, -5890), (-5510,
    2755, 5510), (2090, 7790, -1805)), 2, 0, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0406 : BasePool := (.node gPool6p31_pool31_part_0404
    gPool6p31_pool31_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0407 : BasePool := (.leaf ⟨((-5235, 1530, -6210), (270,
    -7965, -2190), (-6390, -1590, 4995)), 0, 0, 7, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0408 : BasePool := (.leaf ⟨((-5235, 6210, 1530), (6390,
    4995, 1590), (270, 2190, -7965)), 0, 0, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0409 : BasePool := (.node gPool6p31_pool31_part_0407
    gPool6p31_pool31_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0410 : BasePool := (.node gPool6p31_pool31_part_0406
    gPool6p31_pool31_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0411 : BasePool := (.node gPool6p31_pool31_part_0403
    gPool6p31_pool31_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0412 : BasePool := (.node gPool6p31_pool31_part_0396
    gPool6p31_pool31_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0413 : BasePool := (.leaf ⟨((185, -8140, 1420), (220,
    -1415,
    -8140), (8260, 220, 185)), 2,
    0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0414 : BasePool := (.leaf ⟨((3335, 4060, 6380), (4780,
    -6535, 1660), (5860, 3020, -4985)), 3, 0, 20,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0415 : BasePool := (.node gPool6p31_pool31_part_0413
    gPool6p31_pool31_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0416 : BasePool := (.leaf ⟨((2785, 5120, -5860), (160,
    6185,
    5480), (7780, -1960, 1985)), 4, 0, 5,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0417 : BasePool := (.leaf ⟨((-4105, -6440, 3160), (-7160,
    3455, -2260), (440, -3860, -7295)), 4, 0, 7,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0418 : BasePool := (.node gPool6p31_pool31_part_0416
    gPool6p31_pool31_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0419 : BasePool := (.node gPool6p31_pool31_part_0415
    gPool6p31_pool31_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0420 : BasePool := (.leaf ⟨((-5571, 1278, 5970), (-4722,
    4221, -5310), (-3870, -6990,
    -2115)), 0, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0421 : BasePool := (.leaf ⟨((-2717, 7790, -494), (4750,
    1235, -6650), (-6194, -2470,
    -4883)), 3, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0422 : BasePool := (.node gPool6p31_pool31_part_0420
    gPool6p31_pool31_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0423 : BasePool := (.leaf ⟨((-4535, 6880, -640), (4640,
    2465, -6380), (-5120,
    -3860, -5215)), 2, 0, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0424 : BasePool := (.leaf ⟨((2785, 5860, 5120), (-7780,
    1985, 1960), (160, -5480,
    6185)), 2, 0, 8, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0425 : BasePool := (.node gPool6p31_pool31_part_0423
    gPool6p31_pool31_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0426 : BasePool := (.node gPool6p31_pool31_part_0422
    gPool6p31_pool31_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0427 : BasePool := (.node gPool6p31_pool31_part_0419
    gPool6p31_pool31_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0428 : BasePool := (.leaf ⟨((-505, -4460, -6940), (1340,
    -6905,
    4340), (-8140, -860, 1145)), 3, 0, 10, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0429 : BasePool := (.leaf ⟨((1015, -5800, 5800), (-8200,
    -575, 860),
    (-200, -5860, -5825)), 3, 0, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0430 : BasePool := (.node gPool6p31_pool31_part_0428
    gPool6p31_pool31_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0431 : BasePool := (.leaf ⟨((1735, -7900, -1700), (5300,
    2425,
    -5860), (6100, 140, 5575)), 3, 0, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0432 : BasePool := (.leaf ⟨((-4735, 6280, 2540), (5960,
    5335, -2080),
    (-3220, 640, -7585)), 3, 0, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0433 : BasePool := (.node gPool6p31_pool31_part_0431
    gPool6p31_pool31_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0434 : BasePool := (.node gPool6p31_pool31_part_0430
    gPool6p31_pool31_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0435 : BasePool := (.leaf ⟨((-7395, -2610, 2610), (-3006,
    867, -7650), (2142, -7794, -1725)), 0, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0436 : BasePool := (.leaf ⟨((-7965, 1530, 1590), (1914,
    1827,
    7830), (1098, 7914, -2115)), 0, 1, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0437 : BasePool := (.node gPool6p31_pool31_part_0435
    gPool6p31_pool31_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0438 : BasePool := (.leaf ⟨((-4365, 3690, -5970), (6342,
    5085,
    -1494), (3006, -5370, -5517)), 0, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0439 : BasePool := (.leaf ⟨((5715, 4830, -3510), (-5886,
    5373,
    -2190), (1002, 4014, 7155)), 0, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0440 : BasePool := (.node gPool6p31_pool31_part_0438
    gPool6p31_pool31_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0441 : BasePool := (.node gPool6p31_pool31_part_0437
    gPool6p31_pool31_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0442 : BasePool := (.node gPool6p31_pool31_part_0434
    gPool6p31_pool31_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0443 : BasePool := (.node gPool6p31_pool31_part_0427
    gPool6p31_pool31_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0444 : BasePool := (.node gPool6p31_pool31_part_0412
    gPool6p31_pool31_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0445 : BasePool := (.leaf ⟨((-2205, 7962, 234), (7290,
    2115,
    -3270), (-3210, -666, -7587)), 0, 6, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0446 : BasePool := (.leaf ⟨((5825, 200, 5860), (4168,
    -5951,
    -3940), (4124, 5732, -4295)), 2, 1, 4, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0447 : BasePool := (.node gPool6p31_pool31_part_0445
    gPool6p31_pool31_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0448 : BasePool := (.leaf ⟨((-1567, 7844, 2080), (7556,
    2183, -2540), (-2960, 1420, -7585)), 2, 1, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0449 : BasePool := (.leaf ⟨((-2465, 7540, -2320), (5524,
    3385, 5132), (5632, -20, -6049)), 2, 2, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0450 : BasePool := (.node gPool6p31_pool31_part_0448
    gPool6p31_pool31_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0451 : BasePool := (.node gPool6p31_pool31_part_0447
    gPool6p31_pool31_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0452 : BasePool := (.leaf ⟨((2425, 5860, 5300), (6404,
    -4705, 2272), (4628, 3440, -5921)), 2, 2, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0453 : BasePool := (.leaf ⟨((2047, 5704, -5620), (-2696,
    5953, 5060), (7540, 580, 3335)), 2, 4, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0454 : BasePool := (.node gPool6p31_pool31_part_0452
    gPool6p31_pool31_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0455 : BasePool := (.leaf ⟨((-1505, 7840, -2140), (-7472,
    -479, 3500), (3196, 2572, 7175)), 2, 4, 11, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0456 : BasePool := (.leaf ⟨((-3071, 3080, -7028), (-6328,
    3265, 4196), (4340, 6940, 1145)), 3, 2, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0457 : BasePool := (.node gPool6p31_pool31_part_0455
    gPool6p31_pool31_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0458 : BasePool := (.node gPool6p31_pool31_part_0454
    gPool6p31_pool31_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0459 : BasePool := (.node gPool6p31_pool31_part_0451
    gPool6p31_pool31_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0460 : BasePool := (.leaf ⟨((7711, 860, 2848), (2948,
    -1145,
    -7636), (-400, 8140, -1375)), 3, 2,
    15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0461 : BasePool := (.leaf ⟨((-1607, 7580, -2876), (-6980,
    -2785, -3440), (-4124, 1760, 6943)), 3, 2, 20,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0462 : BasePool := (.node gPool6p31_pool31_part_0460
    gPool6p31_pool31_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0463 : BasePool := (.leaf ⟨((-3385, -6020, -4540), (6748,
    -4639, 1120), (-3364, -3248, 6815)), 3, 4,
    8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0464 : BasePool := (.leaf ⟨((8063, -1784, -340), (1816,
    7937, 1420), (20, -1460, 8135)), 3, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0465 : BasePool := (.node gPool6p31_pool31_part_0463
    gPool6p31_pool31_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0466 : BasePool := (.node gPool6p31_pool31_part_0462
    gPool6p31_pool31_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0467 : BasePool := (.leaf ⟨((-7481, 308, -3500), (3500,
    1375, -7360), (308, -8144, -1375)), 3, 4,
    11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0468 : BasePool := (.leaf ⟨((-2593, 7024, 3500), (5824,
    4193, -4100), (-5260, 1180, -6265)), 3, 4, 13,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0469 : BasePool := (.node gPool6p31_pool31_part_0467
    gPool6p31_pool31_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0470 : BasePool := (.leaf ⟨((-7721, -2272, -1880),
    (-1120,
    -2615, 7760), (-2728, 7504, 2135)), 3, 4,
    13, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0471 : BasePool := (.leaf ⟨((-2345, 5576, 5632), (-3640,
    -5975, 4400), (7040, -1232, 4151)), 3, 6, 6,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0472 : BasePool := (.node gPool6p31_pool31_part_0470
    gPool6p31_pool31_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0473 : BasePool := (.node gPool6p31_pool31_part_0469
    gPool6p31_pool31_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0474 : BasePool := (.node gPool6p31_pool31_part_0466
    gPool6p31_pool31_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0475 : BasePool := (.node gPool6p31_pool31_part_0459
    gPool6p31_pool31_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0476 : BasePool := (.leaf ⟨((-7615, -2360, 2180), (-2920,
    7423, -2164),
    (-1340, -2764, -7673)), 3, 6, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0477 : BasePool := (.leaf ⟨((-7615, -2876, -1432), (1340,
    505, -8140),
    (2920, -7732, 1)), 3, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0478 : BasePool := (.node gPool6p31_pool31_part_0476
    gPool6p31_pool31_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0479 : BasePool := (.leaf ⟨((2047, -5704, -5620), (2696,
    5953, -5060),
    (7540, -580, 3335)), 4, 1, 11, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0480 : BasePool := (.leaf ⟨((-4703, 5996, 3200), (-6796,
    -4103, -2300), (-80,
    -3940, 7265)), 4, 1, 11, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0481 : BasePool := (.node gPool6p31_pool31_part_0479
    gPool6p31_pool31_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0482 : BasePool := (.node gPool6p31_pool31_part_0478
    gPool6p31_pool31_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0483 : BasePool := (.leaf ⟨((2785, -7120, 3140), (-7648,
    -1889,
    2500), (-1436, -3748, -7225)), 4, 1, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0484 : BasePool := (.leaf ⟨((3233, -4544, 6100), (5456,
    -3233,
    -5300), (5300, 6100, 1735)), 4, 4, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0485 : BasePool := (.node gPool6p31_pool31_part_0483
    gPool6p31_pool31_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0486 : BasePool := (.leaf ⟨((-8225, 500, -640), (212,
    7609,
    3220), (784, 3188, -7585)), 4, 4, 9, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0487 : BasePool := (.leaf ⟨((-7511, 3248, 1160), (-80,
    2615,
    -7840),
    (-3448, -7136, -2345)), 4, 4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0488 : BasePool := (.node gPool6p31_pool31_part_0486
    gPool6p31_pool31_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0489 : BasePool := (.node gPool6p31_pool31_part_0485
    gPool6p31_pool31_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0490 : BasePool := (.node gPool6p31_pool31_part_0482
    gPool6p31_pool31_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0491 : BasePool := (.leaf ⟨((-6905, 140, -4540),
    (4172, -3071, -6440), (-1796, -7672, 2495)), 4, 4, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0492 : BasePool := (.leaf ⟨((-7615, 2104, 2428),
    (-2360, 575, -7900), (-2180, -7972, 71)), 4, 6, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0493 : BasePool := (.node gPool6p31_pool31_part_0491
    gPool6p31_pool31_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0494 : BasePool := (.leaf ⟨((2615, -5552, 5536),
    (6320, -1961, -4952), (4640, 5800, 3625)), 4, 6, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0495 : BasePool := (.leaf ⟨((1985, -7400, 3100), (7160,
    193, -4124), (3620, 3676, 6457)), 4, 6, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0496 : BasePool := (.node gPool6p31_pool31_part_0494
    gPool6p31_pool31_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0497 : BasePool := (.node gPool6p31_pool31_part_0493
    gPool6p31_pool31_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0498 : BasePool := (.leaf ⟨((2135, -3152, 7336),
    (2320, 7511, 2552), (-7640, 1400, 2825)), 4, 6, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0499 : BasePool := (.leaf ⟨((2785, 3140, -7120), (-6940,
    4423, -764), (3520, 6236, 4127)), 4, 6, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0500 : BasePool := (.node gPool6p31_pool31_part_0498
    gPool6p31_pool31_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0501 : BasePool := (.leaf ⟨((-7105, -2552, -3364),
    (-1160, 7511, -3248), (4060, -2320, -6815)), 3, 6, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0502 : BasePool := (.leaf ⟨((2465, -7540, 2320), (116,
    2465, 7888), (-7888, -2320, 841)), 2, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0503 : BasePool := (.node gPool6p31_pool31_part_0501
    gPool6p31_pool31_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0504 : BasePool := (.node gPool6p31_pool31_part_0500
    gPool6p31_pool31_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0505 : BasePool := (.node gPool6p31_pool31_part_0497
    gPool6p31_pool31_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0506 : BasePool := (.node gPool6p31_pool31_part_0490
    gPool6p31_pool31_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0507 : BasePool := (.node gPool6p31_pool31_part_0475
    gPool6p31_pool31_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0508 : BasePool := (.node gPool6p31_pool31_part_0444
    gPool6p31_pool31_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0509 : BasePool := (.node gPool6p31_pool31_part_0381
    gPool6p31_pool31_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool6p31_pool31_part_0510 : BasePool := (.node gPool6p31_pool31_part_0254
    gPool6p31_pool31_part_0509)

/-- Generated certificate root. -/
noncomputable def pool31 : BasePool := gPool6p31_pool31_part_0510

theorem pool31_ok : poolValid 19 29 dirs19 dirs29 pool31 = true := by
  decide +kernel

end Sun273568.Quad.Geo6
