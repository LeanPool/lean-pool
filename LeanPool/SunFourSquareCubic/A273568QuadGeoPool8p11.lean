/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p11 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool11` for the quad geo pool8p11 case. -/
noncomputable abbrev gPool8p11_pool11_part_0000 : BasePool := (.leaf ⟨((-7483, 6556, 1060), (-1844,
    -517, -9820), (-6380, -7540, 1595)), 4, 1, 7, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0001 : BasePool := (.leaf ⟨((9523, -1936, -2380), (2864,
    2827,
    9160), (-1100, -9400, 3245)), 4, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0002 : BasePool := (.node gPool8p11_pool11_part_0000
    gPool8p11_pool11_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0003 : BasePool := (.leaf ⟨((3245, 280, 9460), (-1576,
    -9845, 832), (9332, -1760, -3149)), 4, 2, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0004 : BasePool := (.leaf ⟨((-245, 4280, -9040), (9544,
    -2605,
    -1492), (-2992, -8660, -4019)), 4, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0005 : BasePool := (.node gPool8p11_pool11_part_0003
    gPool8p11_pool11_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0006 : BasePool := (.node gPool8p11_pool11_part_0002
    gPool8p11_pool11_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0007 : BasePool := (.leaf ⟨((-6125, 7880, -700),
    (7784, 5845, -2312), (-1412, -1960, -9709)), 4, 3, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0008 : BasePool := (.leaf ⟨((-2605, 6280, -7340),
    (3560, -6443, -6776), (-8980, -4376, -557)), 4, 6, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0009 : BasePool := (.node gPool8p11_pool11_part_0007
    gPool8p11_pool11_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0010 : BasePool := (.leaf ⟨((-1305, -9570,
    2610), (-6090, -1305, -7830), (7830, -2610, -5655)), 0, 0, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0011 : BasePool := (.leaf ⟨((1305, -3654,
    9222), (6090, -7047, -3654), (7830, 6090, 1305)), 0, 6, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0012 : BasePool := (.node gPool8p11_pool11_part_0010
    gPool8p11_pool11_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0013 : BasePool := (.node gPool8p11_pool11_part_0009
    gPool8p11_pool11_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0014 : BasePool := (.node gPool8p11_pool11_part_0006
    gPool8p11_pool11_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0015 : BasePool := (.leaf ⟨((-4025, 7130, -5750), (-4370,
    4025, 8050), (8050, 5750, 1495)), 3, 0, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0016 : BasePool := (.leaf ⟨((-5481, 7830, -2958), (6090,
    1305, -7830), (-5742, -6090, -5481)), 0, 2, 8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0017 : BasePool := (.node gPool8p11_pool11_part_0015
    gPool8p11_pool11_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0018 : BasePool := (.leaf ⟨((1305, -7830, -6090), (-4710,
    -5895, 6570), (-8730, 2010, -4455)), 0, 0, 3, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0019 : BasePool := (.leaf ⟨((-1305, 8730, -4710), (6090,
    4455, 6570), (7830, -2010, -5895)), 0, 0, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0020 : BasePool := (.node gPool8p11_pool11_part_0018
    gPool8p11_pool11_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0021 : BasePool := (.node gPool8p11_pool11_part_0017
    gPool8p11_pool11_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0022 : BasePool := (.leaf ⟨((4025, -9154, 322), (-8050,
    -3703, -4646), (4370, 1610, -8855)), 2, 6,
    0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0023 : BasePool := (.leaf ⟨((-9545, -2806, -1058), (1610,
    -1817, -9706), (2530, -9430, 2185)), 3, 5, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0024 : BasePool := (.node gPool8p11_pool11_part_0022
    gPool8p11_pool11_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0025 : BasePool := (.leaf ⟨((855, -9570, 2790), (-9810,
    -1305, -1470), (1770, -2610, -9495)), 0, 0,
    9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0026 : BasePool := (.leaf ⟨((-4025, -7130, -5750),
    (-9062,
    2185, 3634), (-1334, 6670, -7337)), 1, 2, 0,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0027 : BasePool := (.node gPool8p11_pool11_part_0025
    gPool8p11_pool11_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0028 : BasePool := (.node gPool8p11_pool11_part_0024
    gPool8p11_pool11_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0029 : BasePool := (.node gPool8p11_pool11_part_0021
    gPool8p11_pool11_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0030 : BasePool := (.node gPool8p11_pool11_part_0014
    gPool8p11_pool11_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0031 : BasePool := (.leaf ⟨((-1165, 1520, 9820), (-9920,
    -755, -1060), (580,
    -9860, 1595)), 2, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0032 : BasePool := (.leaf ⟨((-6873, 6786, -2610), (6570,
    7335, 1770), (3114, -498,
    -9495)), 0, 1, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0033 : BasePool := (.node gPool8p11_pool11_part_0031
    gPool8p11_pool11_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0034 : BasePool := (.leaf ⟨((-3795, -8280, 4140), (1656,
    3795, 9108), (-9108,
    4140, -69)), 0, 2, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0035 : BasePool := (.leaf ⟨((-7163, 5684, 4060), (5684,
    1363, 8120), (4060, 8120,
    -4205)), 3, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0036 : BasePool := (.node gPool8p11_pool11_part_0034
    gPool8p11_pool11_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0037 : BasePool := (.node gPool8p11_pool11_part_0033
    gPool8p11_pool11_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0038 : BasePool := (.leaf ⟨((-2295, 4770, -8490), (-5790,
    6345, 5130),
    (7830, 6090, 1305)), 0, 0, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0039 : BasePool := (.leaf ⟨((-8855, 4370, -1610), (4370,
    6601, -6118),
    (-1610, -6118, -7751)), 3, 6, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0040 : BasePool := (.node gPool8p11_pool11_part_0038
    gPool8p11_pool11_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0041 : BasePool := (.leaf ⟨((3595, -9320, -560), (8680,
    3115,
    3880), (-3440, -1880, 9205)), 1, 0, 10, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0042 : BasePool := (.leaf ⟨((-9005, 4180, 1240), (-20,
    -2885, 9580),
    (4360, 8620, 2605)), 1, 0, 12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0043 : BasePool := (.node gPool8p11_pool11_part_0041
    gPool8p11_pool11_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0044 : BasePool := (.node gPool8p11_pool11_part_0040
    gPool8p11_pool11_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0045 : BasePool := (.node gPool8p11_pool11_part_0037
    gPool8p11_pool11_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0046 : BasePool := (.leaf ⟨((3245, -6520, 6860),
    (280, 7315, 6820), (-9460, -2020, 2555)), 1, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0047 : BasePool := (.leaf ⟨((-3595, -7960, -4880),
    (-6040, -2005, 7720), (-7120, 5720, -4085)), 2, 0, 7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0048 : BasePool := (.node gPool8p11_pool11_part_0046
    gPool8p11_pool11_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0049 : BasePool := (.leaf ⟨((-3475, 8120,
    -4700), (-200, -5075, -8620), (-9380, -2900, 1925)), 2, 0, 15, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0050 : BasePool := (.leaf ⟨((-2995, -8240,
    4820), (-9440, 1805, -2780), (1420, -5380, -8315)), 3, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0051 : BasePool := (.node gPool8p11_pool11_part_0049
    gPool8p11_pool11_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0052 : BasePool := (.node gPool8p11_pool11_part_0048
    gPool8p11_pool11_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0053 : BasePool := (.leaf ⟨((2439, 7302, -6390), (8898,
    -4311, -1530), (-3870, -5310, -7545)), 0, 1, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0054 : BasePool := (.leaf ⟨((-1527, -2790, -9486),
    (-9486,
    -2295, 2202), (-2790, 9330, -2295)), 0, 2, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0055 : BasePool := (.node gPool8p11_pool11_part_0053
    gPool8p11_pool11_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0056 : BasePool := (.leaf ⟨((4311, -5310, 7302), (1530,
    -7545, -6390), (8898, 3870, -2439)), 0, 3, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0057 : BasePool := (.leaf ⟨((-7143, -6426, -2790), (6930,
    -7065, -1470), (-1026, -2982, 9495)), 0, 4, 6,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0058 : BasePool := (.node gPool8p11_pool11_part_0056
    gPool8p11_pool11_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0059 : BasePool := (.node gPool8p11_pool11_part_0055
    gPool8p11_pool11_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0060 : BasePool := (.node gPool8p11_pool11_part_0052
    gPool8p11_pool11_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0061 : BasePool := (.node gPool8p11_pool11_part_0045
    gPool8p11_pool11_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0062 : BasePool := (.node gPool8p11_pool11_part_0030
    gPool8p11_pool11_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0063 : BasePool := (.leaf ⟨((5655, 8154, -1278), (2610,
    -297, 9654),
    (7830, -5790, -2295)), 0, 5, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0064 : BasePool := (.leaf ⟨((3255, 9270, 1890), (-4050,
    -441, 9138), (8550,
    -3738, 3609)), 0, 6, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0065 : BasePool := (.node gPool8p11_pool11_part_0063
    gPool8p11_pool11_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0066 : BasePool := (.leaf ⟨((-4455, -7686, -4602), (8190,
    -5577, 1386),
    (-3630, -3150, 8775)), 0, 6, 20, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0067 : BasePool := (.leaf ⟨((5645, -6940, -4480), (-4892,
    -7181, 4960),
    (-6656, -608, -7445)), 1, 1, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0068 : BasePool := (.node gPool8p11_pool11_part_0066
    gPool8p11_pool11_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0069 : BasePool := (.node gPool8p11_pool11_part_0065
    gPool8p11_pool11_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0070 : BasePool := (.leaf ⟨((4147, -140, 9104), (-7540,
    5555, 3520), (-5104, -8320, 2197)), 2, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0071 : BasePool := (.leaf ⟨((4795, -8780, 140), (8764,
    4795,
    548), (-548, -140, 9989)), 2, 3, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0072 : BasePool := (.node gPool8p11_pool11_part_0070
    gPool8p11_pool11_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0073 : BasePool := (.leaf ⟨((-755, 9040, 4220), (-8912,
    1291,
    -4360), (-4484, -4088, 7955)), 2, 4, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0074 : BasePool := (.leaf ⟨((-5333, 2600, 8056), (-4360,
    -9005, 20),
    (7256, -3500, 5933)), 3, 2, 23, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0075 : BasePool := (.node gPool8p11_pool11_part_0073
    gPool8p11_pool11_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0076 : BasePool := (.node gPool8p11_pool11_part_0072
    gPool8p11_pool11_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0077 : BasePool := (.node gPool8p11_pool11_part_0069
    gPool8p11_pool11_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0078 : BasePool := (.leaf ⟨((6955, -1960, -6920),
    (-7160, -2797, -6404), (-680, 9404, -3347)), 3, 6, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0079 : BasePool := (.leaf ⟨((1595, 6380, 7540), (580,
    -7685, 6380), (9860, -580, -1595)), 2, 0, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0080 : BasePool := (.node gPool8p11_pool11_part_0078
    gPool8p11_pool11_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0081 : BasePool := (.leaf ⟨((4025, 8050, -4370), (5750,
    1495, 8050), (7130, -5750, -4025)), 4, 0, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0082 : BasePool := (.leaf ⟨((-5365, 7888, 3016), (-2320,
    2059,
    -9512), (-8120, -5800, 725)), 4, 6, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0083 : BasePool := (.node gPool8p11_pool11_part_0081
    gPool8p11_pool11_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0084 : BasePool := (.node gPool8p11_pool11_part_0080
    gPool8p11_pool11_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0085 : BasePool := (.leaf ⟨((-2871, 522, -9570),
    (-9222, -2871, 2610), (-2610, 9570, 1305)), 0, 1, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0086 : BasePool := (.leaf ⟨((-8763, 2484, 4140), (2484,
    -5037, 8280), (4140, 8280, 3795)), 0, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0087 : BasePool := (.node gPool8p11_pool11_part_0085
    gPool8p11_pool11_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0088 : BasePool := (.leaf ⟨((725, -3016, 9512), (8120,
    -5365, -2320), (5800, 7888, 2059)), 1, 5, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0089 : BasePool := (.leaf ⟨((-9715, -2320, -580), (928,
    -1421,
    -9860), (2204, -9628, 1595)), 1, 1, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0090 : BasePool := (.node gPool8p11_pool11_part_0088
    gPool8p11_pool11_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0091 : BasePool := (.node gPool8p11_pool11_part_0087
    gPool8p11_pool11_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0092 : BasePool := (.node gPool8p11_pool11_part_0084
    gPool8p11_pool11_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0093 : BasePool := (.node gPool8p11_pool11_part_0077
    gPool8p11_pool11_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0094 : BasePool := (.leaf ⟨((3973,
    9164, -580), (-8236, 3277, -4640), (-4060, 2320, 8845)), 4, 1, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0095 : BasePool := (.leaf ⟨((-2059, 5800,
    -7888), (9512, -725, -3016), (-2320, -8120, -5365)), 3, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0096 : BasePool := (.node gPool8p11_pool11_part_0094
    gPool8p11_pool11_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0097 : BasePool := (.leaf ⟨((1595,
    580, -9860), (-2204, -9715, -928), (-9628, 2320, -1421)), 4, 3, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0098 : BasePool := (.leaf ⟨((-1595,
    -2204, 9628), (-580, -9715, -2320), (9860, -928, 1421)), 1, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0099 : BasePool := (.node gPool8p11_pool11_part_0097
    gPool8p11_pool11_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0100 : BasePool := (.node gPool8p11_pool11_part_0096
    gPool8p11_pool11_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0101 : BasePool := (.leaf ⟨((-1595, 580, -9860), (9860,
    -493, -1624), (-580, -9976, -493)), 1, 5, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0102 : BasePool := (.leaf ⟨((6293, 7424, -2320), (-7424,
    4843, -4640), (-2320, 4640, 8555)), 1, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0103 : BasePool := (.node gPool8p11_pool11_part_0101
    gPool8p11_pool11_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0104 : BasePool := (.leaf ⟨((-3335, 9430, -230), (1334,
    713,
    9890), (9338, 3266, -1495)), 1, 4, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0105 : BasePool := (.leaf ⟨((4025,
    -4370, -8050), (322, 8855, -4646), (9154, 1610, 3703)), 3, 3, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0106 : BasePool := (.node gPool8p11_pool11_part_0104
    gPool8p11_pool11_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0107 : BasePool := (.node gPool8p11_pool11_part_0103
    gPool8p11_pool11_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0108 : BasePool := (.node gPool8p11_pool11_part_0100
    gPool8p11_pool11_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0109 : BasePool := (.leaf ⟨((-5075, 8468, 1624), (-2900,
    -3451, 8932), (8120, 4060, 4205)), 3, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0110 : BasePool := (.leaf ⟨((713, 1334, -9890), (9430,
    -3335, 230), (-3266, -9338, -1495)), 2, 1, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0111 : BasePool := (.node gPool8p11_pool11_part_0109
    gPool8p11_pool11_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0112 : BasePool := (.leaf ⟨((-3335, -6670, 6670), (-5842,
    7015, 4094), (-7406, -2530, -6233)), 3, 2, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0113 : BasePool := (.leaf ⟨((-8855, 4462, -1334), (2530,
    7015, 6670), (3910, 5566, -7337)), 1, 5, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0114 : BasePool := (.node gPool8p11_pool11_part_0112
    gPool8p11_pool11_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0115 : BasePool := (.node gPool8p11_pool11_part_0111
    gPool8p11_pool11_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0116 : BasePool := (.leaf ⟨((8855, -1610, -4370), (-4646,
    -3703, -8050), (-322, 9154, -4025)), 4, 1, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0117 : BasePool := (.leaf ⟨((5481, -6090, -5742), (7830,
    1305, 6090), (-2958, -7830, 5481)), 0, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0118 : BasePool := (.node gPool8p11_pool11_part_0116
    gPool8p11_pool11_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0119 : BasePool := (.leaf ⟨((7751, 6118, -1610), (-6118,
    6601, -4370), (-1610, 4370, 8855)), 4, 1, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0120 : BasePool := (.leaf ⟨((8855, -4370, -1610), (-322,
    -4025, 9154), (-4646, -8050, -3703)), 4, 2, 0,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0121 : BasePool := (.node gPool8p11_pool11_part_0119
    gPool8p11_pool11_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0122 : BasePool := (.node gPool8p11_pool11_part_0118
    gPool8p11_pool11_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0123 : BasePool := (.node gPool8p11_pool11_part_0115
    gPool8p11_pool11_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0124 : BasePool := (.node gPool8p11_pool11_part_0108
    gPool8p11_pool11_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0125 : BasePool := (.node gPool8p11_pool11_part_0093
    gPool8p11_pool11_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0126 : BasePool := (.node gPool8p11_pool11_part_0062
    gPool8p11_pool11_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0127 : BasePool := (.leaf ⟨((1421, 2320, -9628), (-928,
    9715, 2204), (9860, 580, 1595)), 3, 3, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0128 : BasePool := (.leaf ⟨((-955, -6860, -7220), (-9940,
    205,
    1120), (-620, 7280, -6835)), 4, 0, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0129 : BasePool := (.node gPool8p11_pool11_part_0127
    gPool8p11_pool11_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0130 : BasePool := (.leaf ⟨((825, 5130, 8550), (5130,
    -7575,
    4050), (8550, 4050, -3255)), 0, 0, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0131 : BasePool := (.leaf ⟨((8435, -4480, -2980), (-80,
    -5645, 8260),
    (-5380, -6940, -4795)), 1, 0, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0132 : BasePool := (.node gPool8p11_pool11_part_0130
    gPool8p11_pool11_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0133 : BasePool := (.node gPool8p11_pool11_part_0129
    gPool8p11_pool11_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0134 : BasePool := (.leaf ⟨((-9355, 3080, 1760), (3080,
    9515, -280), (-1760, 280, -9845)), 1, 0, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0135 : BasePool := (.leaf ⟨((6805, 5680, 4640), (-7120,
    6635,
    2320), (-1760, -4880, 8555)), 2, 0, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0136 : BasePool := (.node gPool8p11_pool11_part_0134
    gPool8p11_pool11_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0137 : BasePool := (.leaf ⟨((-1915, 9220, 3380), (9820,
    1805,
    640), (-20, 3440, -9395)), 3, 0, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0138 : BasePool := (.leaf ⟨((-153, -7470, -6654), (-9846,
    -1065, 1422),
    (-1770, 6570, -7335)), 0, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0139 : BasePool := (.node gPool8p11_pool11_part_0137
    gPool8p11_pool11_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0140 : BasePool := (.node gPool8p11_pool11_part_0136
    gPool8p11_pool11_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0141 : BasePool := (.node gPool8p11_pool11_part_0133
    gPool8p11_pool11_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0142 : BasePool := (.leaf ⟨((-9303, -990, -3546),
    (3654, -1305, -9222), (450, -9870, 1575)), 0, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0143 : BasePool := (.leaf ⟨((-7335, -5358, 4194), (4470,
    855, 8910), (-5130, 8406, 1767)), 0, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0144 : BasePool := (.node gPool8p11_pool11_part_0142
    gPool8p11_pool11_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0145 : BasePool := (.leaf ⟨((-3255, -4050, -8550),
    (-4050, -7575, 5130), (-8550, 5130, 825)), 0, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0146 : BasePool := (.leaf ⟨((4205, 8120, -4060),
    (-3080, 5485, 7780), (8540, -2020, 4805)), 1, 0, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0147 : BasePool := (.node gPool8p11_pool11_part_0145
    gPool8p11_pool11_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0148 : BasePool := (.node gPool8p11_pool11_part_0144
    gPool8p11_pool11_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0149 : BasePool := (.leaf ⟨((-2165,
    4480, 8680), (4480, -7445, 4960), (8680, 4960, -395)), 1, 0, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0150 : BasePool := (.leaf ⟨((3595, 8680,
    -3440), (-9320, 3115, -1880), (-560, 3880, 9205)), 1, 0, 22, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0151 : BasePool := (.node gPool8p11_pool11_part_0149
    gPool8p11_pool11_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0152 : BasePool := (.leaf ⟨((-5165,
    -6380, 5720), (-6380, -1595, -7540), (5720, -7540, -3245)), 2, 0, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0153 : BasePool := (.leaf ⟨((-8635,
    -580, 5020), (2780, -8845, 3760), (4220, 4640, 7795)), 2, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0154 : BasePool := (.node gPool8p11_pool11_part_0152
    gPool8p11_pool11_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0155 : BasePool := (.node gPool8p11_pool11_part_0151
    gPool8p11_pool11_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0156 : BasePool := (.node gPool8p11_pool11_part_0148
    gPool8p11_pool11_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0157 : BasePool := (.node gPool8p11_pool11_part_0141
    gPool8p11_pool11_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0158 : BasePool := (.leaf ⟨((2555, -9580, -1340), (8780,
    1715, 4480), (-4060, -2320, 8845)), 2, 0, 21,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0159 : BasePool := (.leaf ⟨((-9715, 1180, -2080), (580,
    9605, 2740), (2320, 2540, -9395)), 3, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0160 : BasePool := (.node gPool8p11_pool11_part_0158
    gPool8p11_pool11_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0161 : BasePool := (.leaf ⟨((-955, -7580, 6460), (9820,
    365,
    1880), (-1660, 6520, 7405)), 4, 0, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0162 : BasePool := (.leaf ⟨((-8845, -4640, 580), (-2960,
    4595, -8380), (3620, -7580, -5435)), 4, 0, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0163 : BasePool := (.node gPool8p11_pool11_part_0161
    gPool8p11_pool11_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0164 : BasePool := (.node gPool8p11_pool11_part_0160
    gPool8p11_pool11_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0165 : BasePool := (.leaf ⟨((-7795, -2660, 5680), (-1540,
    9595, 2380), (-6080, 980, -7885)), 4, 0,
    11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0166 : BasePool := (.leaf ⟨((-7685, 4220, 4820), (580,
    7955,
    -6040), (-6380, -4360, -6355)), 4, 0, 11,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0167 : BasePool := (.node gPool8p11_pool11_part_0165
    gPool8p11_pool11_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0168 : BasePool := (.leaf ⟨((7623, -4386, -4770), (6330,
    3465, 6930), (-1386, -8298, 5415)), 0, 1,
    2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0169 : BasePool := (.leaf ⟨((2169, -2850, 9342), (-2010,
    -9495, -2430), (9558, -1350, -2631)), 0, 2, 7,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0170 : BasePool := (.node gPool8p11_pool11_part_0168
    gPool8p11_pool11_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0171 : BasePool := (.node gPool8p11_pool11_part_0167
    gPool8p11_pool11_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0172 : BasePool := (.node gPool8p11_pool11_part_0164
    gPool8p11_pool11_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0173 : BasePool := (.leaf ⟨((4311, 7710, -4698), (2010,
    -5895, -7830), (-8802, 2430,
    -4089)), 0, 3, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0174 : BasePool := (.leaf ⟨((-1527, 2790, 9486), (9486,
    -2295, 2202), (2790, 9330,
    -2295)), 0, 3, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0175 : BasePool := (.node gPool8p11_pool11_part_0173
    gPool8p11_pool11_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0176 : BasePool := (.leaf ⟨((-297, -9654, -2610), (5790,
    -2295, 7830), (-8154,
    -1278, 5655)), 0, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0177 : BasePool := (.leaf ⟨((9657, 1674, -2010), (2610,
    -5655, 7830), (174, -8082,
    -5895)), 0, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0178 : BasePool := (.node gPool8p11_pool11_part_0176
    gPool8p11_pool11_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0179 : BasePool := (.node gPool8p11_pool11_part_0175
    gPool8p11_pool11_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0180 : BasePool := (.leaf ⟨((4743, 7626, -4410), (-5250,
    -1575, -8370),
    (-7074, 6282, 3255)), 0, 4, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0181 : BasePool := (.leaf ⟨((8439, -5202, -1350), (-4698,
    -8361, 2850),
    (-2610, -1770, -9495)), 0, 4, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0182 : BasePool := (.node gPool8p11_pool11_part_0180
    gPool8p11_pool11_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0183 : BasePool := (.leaf ⟨((-9369, -2958, -1890), (-42,
    5481,
    -8370), (3510, -7830, -5145)), 0, 4, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0184 : BasePool := (.leaf ⟨((-825, -1026, -9918), (8550,
    -5193,
    -174), (-5130, -8490, 1305)), 0, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0185 : BasePool := (.node gPool8p11_pool11_part_0183
    gPool8p11_pool11_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0186 : BasePool := (.node gPool8p11_pool11_part_0182
    gPool8p11_pool11_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0187 : BasePool := (.node gPool8p11_pool11_part_0179
    gPool8p11_pool11_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0188 : BasePool := (.node gPool8p11_pool11_part_0172
    gPool8p11_pool11_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0189 : BasePool := (.node gPool8p11_pool11_part_0157
    gPool8p11_pool11_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0190 : BasePool := (.leaf ⟨((-585, 7146, 6978), (7470,
    4953,
    -4446), (-6630, 4950, -5625)), 0, 5, 2, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0191 : BasePool := (.leaf ⟨((-2985, -8334, -4662), (6570,
    -5337, 5334), (-6930, -1470, 7065)), 0, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0192 : BasePool := (.node gPool8p11_pool11_part_0190
    gPool8p11_pool11_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0193 : BasePool := (.leaf ⟨((6615, -7194, -2142), (-3630,
    -567, -9306), (6570, 6930, -2985)), 0, 5, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0194 : BasePool := (.leaf ⟨((5415, -7578, -3654), (-4770,
    -6345, 6090), (-6930, -1554, -7047)), 0, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0195 : BasePool := (.node gPool8p11_pool11_part_0193
    gPool8p11_pool11_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0196 : BasePool := (.node gPool8p11_pool11_part_0192
    gPool8p11_pool11_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0197 : BasePool := (.leaf ⟨((-7545, -3258, 5706), (3870,
    -9225, -150), (5310, 2094, 8217)), 0, 5,
    18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0198 : BasePool := (.leaf ⟨((-3465, -6534, -6738),
    (-6930,
    -3063, 6534), (-6330, 6930, -3465)), 0, 6, 3,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0199 : BasePool := (.node gPool8p11_pool11_part_0197
    gPool8p11_pool11_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0200 : BasePool := (.leaf ⟨((5655, 7830, -2610), (-7290,
    3255, -6030), (-3870, 5310, 7545)), 0, 0,
    14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0201 : BasePool := (.leaf ⟨((1595, -1060, -9820), (9860,
    755, 1520), (580, -9920, 1165)), 1, 0, 3,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0202 : BasePool := (.node gPool8p11_pool11_part_0200
    gPool8p11_pool11_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0203 : BasePool := (.node gPool8p11_pool11_part_0199
    gPool8p11_pool11_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0204 : BasePool := (.node gPool8p11_pool11_part_0196
    gPool8p11_pool11_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0205 : BasePool := (.leaf ⟨((-7405, 4220, 5240), (5380,
    -965, 8380), (4040, 9020,
    -1555)), 1, 0, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0206 : BasePool := (.leaf ⟨((1555, -9860, -680), (9860,
    1595, -580), (680, -580, 9965)),
    1, 0, 12, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0207 : BasePool := (.node gPool8p11_pool11_part_0205
    gPool8p11_pool11_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0208 : BasePool := (.leaf ⟨((9605, -580, -2740), (-1180,
    -9715, -2080), (-2540, 2320,
    -9395)), 1, 0, 22, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0209 : BasePool := (.leaf ⟨((-965, 5380, 8380), (4220,
    -7405, 5240), (9020, 4040, -1555)),
    1, 0, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0210 : BasePool := (.node gPool8p11_pool11_part_0208
    gPool8p11_pool11_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0211 : BasePool := (.node gPool8p11_pool11_part_0207
    gPool8p11_pool11_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0212 : BasePool := (.leaf ⟨((-9205, 3920, -40), (-2320,
    -5365, 8120), (3160, 7480,
    5845)), 1, 0, 22, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0213 : BasePool := (.leaf ⟨((-9715, -1180, 2080), (-580,
    9605, 2740), (-2320, 2540,
    -9395)), 2, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0214 : BasePool := (.node gPool8p11_pool11_part_0212
    gPool8p11_pool11_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0215 : BasePool := (.leaf ⟨((245, -2000, 9800), (-10000,
    -245, 200), (200, -9800,
    -2005)), 3, 0, 7, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0216 : BasePool := (.leaf ⟨((8525, -3380, -4000), (-1900,
    5125, -8380), (4880, 7900,
    3725)), 3, 0, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0217 : BasePool := (.node gPool8p11_pool11_part_0215
    gPool8p11_pool11_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0218 : BasePool := (.node gPool8p11_pool11_part_0214
    gPool8p11_pool11_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0219 : BasePool := (.node gPool8p11_pool11_part_0211
    gPool8p11_pool11_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0220 : BasePool := (.node gPool8p11_pool11_part_0204
    gPool8p11_pool11_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0221 : BasePool := (.leaf ⟨((2675, 7120, -6500), (-8000,
    -2125, -5620), (-5380, 6700, 5125)), 4, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0222 : BasePool := (.leaf ⟨((-5193, -174, 8550), (-8490,
    1305, -5130), (-1026, -9918, -825)), 0, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0223 : BasePool := (.node gPool8p11_pool11_part_0221
    gPool8p11_pool11_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0224 : BasePool := (.leaf ⟨((1575, 450, 9870), (-3546,
    -9303, 990), (9222, -3654, -1305)), 0, 1, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0225 : BasePool := (.leaf ⟨((1575, 5250, -8370), (-7626,
    -4743,
    -4410), (-6282, 7074, 3255)), 0, 1, 9, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0226 : BasePool := (.node gPool8p11_pool11_part_0224
    gPool8p11_pool11_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0227 : BasePool := (.node gPool8p11_pool11_part_0223
    gPool8p11_pool11_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0228 : BasePool := (.leaf ⟨((-9975, 450, 630), (-774,
    -5607, -8250), (-18, -8274, 5625)), 0, 1, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0229 : BasePool := (.leaf ⟨((-4089, 8910, 1998), (-7830,
    -2295,
    -5790), (-4698, -3930, 7911)), 0, 2, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0230 : BasePool := (.node gPool8p11_pool11_part_0228
    gPool8p11_pool11_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0231 : BasePool := (.leaf ⟨((-9225, 3630, 1350), (2442,
    2745, 9306), (3006, 8910, -3417)), 0, 2, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0232 : BasePool := (.leaf ⟨((2439, 6030, -7602), (-9450,
    3255,
    -450), (2202, 7290, 6489)), 0, 3, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0233 : BasePool := (.node gPool8p11_pool11_part_0231
    gPool8p11_pool11_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0234 : BasePool := (.node gPool8p11_pool11_part_0230
    gPool8p11_pool11_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0235 : BasePool := (.node gPool8p11_pool11_part_0227
    gPool8p11_pool11_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0236 : BasePool := (.leaf ⟨((1305, -1470,
    9810), (-9222, 3465, 1746), (-3654, -9270, -903)), 0, 3, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0237 : BasePool := (.leaf ⟨((3879, 8478,
    -3630), (-4122, -1929, -8910), (-8250, 4950, 2745)), 0, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0238 : BasePool := (.node gPool8p11_pool11_part_0236
    gPool8p11_pool11_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0239 : BasePool := (.leaf ⟨((8679,
    -1422, -4770), (4122, -3321, 8490), (-2790, -9330, -2295)), 0, 4, 14, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0240 : BasePool := (.leaf ⟨((-1305,
    -2610, -9570), (-6966, 7113, -990), (7062, 6534, -2745)), 0, 4, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0241 : BasePool := (.node gPool8p11_pool11_part_0239
    gPool8p11_pool11_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0242 : BasePool := (.node gPool8p11_pool11_part_0238
    gPool8p11_pool11_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0243 : BasePool := (.leaf ⟨((9975, 234, -738), (450,
    -9513,
    3066), (-630, -3090, -9495)), 0, 5, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0244 : BasePool := (.leaf ⟨((-2295, -5790, 7830), (3930,
    -7911, -4698), (8910, 1998, 4089)), 0, 5, 8, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0245 : BasePool := (.node gPool8p11_pool11_part_0243
    gPool8p11_pool11_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0246 : BasePool := (.leaf ⟨((5415, -8298, 1386), (-6930,
    -3465, 6330), (-4770, -4386, -7623)), 0, 5, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0247 : BasePool := (.leaf ⟨((-2295, 4770, -8490), (-2790,
    -8679, -4122), (-9330, 1422, 3321)), 0, 5, 15, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0248 : BasePool := (.node gPool8p11_pool11_part_0246
    gPool8p11_pool11_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0249 : BasePool := (.node gPool8p11_pool11_part_0245
    gPool8p11_pool11_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0250 : BasePool := (.node gPool8p11_pool11_part_0242
    gPool8p11_pool11_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0251 : BasePool := (.node gPool8p11_pool11_part_0235
    gPool8p11_pool11_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0252 : BasePool := (.node gPool8p11_pool11_part_0220
    gPool8p11_pool11_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0253 : BasePool := (.node gPool8p11_pool11_part_0189
    gPool8p11_pool11_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0254 : BasePool := (.node gPool8p11_pool11_part_0126
    gPool8p11_pool11_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0255 : BasePool := (.leaf ⟨((2745, -2442, -9306), (-3630,
    -9225,
    1350), (-8910, 3006, -3417)), 0, 5, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0256 : BasePool := (.leaf ⟨((-1305, -8490, 5130), (-9570,
    2439,
    1602), (-2610, -4698, -8439)), 0, 5, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0257 : BasePool := (.node gPool8p11_pool11_part_0255
    gPool8p11_pool11_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0258 : BasePool := (.leaf ⟨((8505, -450, -5250), (2790,
    8841, 3762), (4470, -4662, 7641)), 0, 6, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0259 : BasePool := (.leaf ⟨((9495, -1350, -2850), (2610,
    8439,
    4698), (1770, -5202, 8361)), 0, 6, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0260 : BasePool := (.node gPool8p11_pool11_part_0258
    gPool8p11_pool11_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0261 : BasePool := (.node gPool8p11_pool11_part_0257
    gPool8p11_pool11_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0262 : BasePool := (.leaf ⟨((9495, 2850, -1350),
    (1770, -8361, -5202), (-2610, 4698, -8439)), 0, 6, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0263 : BasePool := (.leaf ⟨((-8149, -232, -5800),
    (4040, -7405, -5380), (-4168, -6724, 6125)), 1, 1, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0264 : BasePool := (.node gPool8p11_pool11_part_0262
    gPool8p11_pool11_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0265 : BasePool := (.leaf ⟨((10003, 4, -200),
    (4, 9997, 400), (200, -400, 9995)), 1, 1, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0266 : BasePool := (.leaf ⟨((2605, -4280, -8660), (9544,
    -245,
    2992), (-1492, -9040, 4019)), 1, 2, 18, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0267 : BasePool := (.node gPool8p11_pool11_part_0265
    gPool8p11_pool11_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0268 : BasePool := (.node gPool8p11_pool11_part_0264
    gPool8p11_pool11_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0269 : BasePool := (.node gPool8p11_pool11_part_0261
    gPool8p11_pool11_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0270 : BasePool := (.leaf ⟨((9677, 1520,
    2036), (-2320, 8555, 4640), (-1036, -4960, 8627)), 1, 2, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0271 : BasePool := (.leaf ⟨((9205, 3160, 2320),
    (3112, -9491, 580), (2384, 188, -9715)), 1, 4, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0272 : BasePool := (.node gPool8p11_pool11_part_0270
    gPool8p11_pool11_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0273 : BasePool := (.leaf ⟨((-9901, -1432, 140),
    (-680, 5515, 8320), (-1268, 8224, -5555)), 1, 4, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0274 : BasePool := (.leaf ⟨((5069, -7792, -3700),
    (2320, 5365, -8120), (8308, 3256, 4525)), 1, 4, 22, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0275 : BasePool := (.node gPool8p11_pool11_part_0273
    gPool8p11_pool11_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0276 : BasePool := (.node gPool8p11_pool11_part_0272
    gPool8p11_pool11_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0277 : BasePool := (.leaf ⟨((9965, -196,
    872), (580, 8845, -4640), (-680, 4672, 8821)), 1, 5, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0278 : BasePool := (.leaf ⟨((-9595, 2660, 980),
    (-980, 133, -9956), (-2660, -9644, 133)), 1, 5, 5, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0279 : BasePool := (.node gPool8p11_pool11_part_0277
    gPool8p11_pool11_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0280 : BasePool := (.leaf ⟨((5165, -8404, -1672),
    (6380, 5075, -5800), (5720, 1928, 7979)), 1, 5, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0281 : BasePool := (.leaf ⟨((955, 1156, 9892), (-620,
    9925, -1100), (-9940, -508, 1019)), 1, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0282 : BasePool := (.node gPool8p11_pool11_part_0280
    gPool8p11_pool11_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0283 : BasePool := (.node gPool8p11_pool11_part_0279
    gPool8p11_pool11_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0284 : BasePool := (.node gPool8p11_pool11_part_0276
    gPool8p11_pool11_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0285 : BasePool := (.node gPool8p11_pool11_part_0269
    gPool8p11_pool11_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0286 : BasePool := (.leaf ⟨((-4205, 4060, 8120), (7588,
    -3341, 5600), (4984, 8512, -1675)), 2, 1, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0287 : BasePool := (.leaf ⟨((5125, -6500, -5620), (2132,
    7301, -6500), (8324, 2132, 5125)), 2, 1, 8, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0288 : BasePool := (.node gPool8p11_pool11_part_0286
    gPool8p11_pool11_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0289 : BasePool := (.leaf ⟨((-8005, 2660, 5380), (5972,
    4421, 6700), (-596, 8572, -5125)), 2, 1, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0290 : BasePool := (.leaf ⟨((-3443, -9020, 2624), (9020,
    -3955, -1760), (2624, 1760, 9493)), 2, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0291 : BasePool := (.node gPool8p11_pool11_part_0289
    gPool8p11_pool11_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0292 : BasePool := (.node gPool8p11_pool11_part_0288
    gPool8p11_pool11_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0293 : BasePool := (.leaf ⟨((-1165, 5180, -8480), (3004,
    -7955, -5272), (-9472, -3160, -629)), 2, 3, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0294 : BasePool := (.leaf ⟨((-9797, -1940, 596), (-2020,
    9605, -1940), (-196, -2020, -9797)), 2, 3, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0295 : BasePool := (.node gPool8p11_pool11_part_0293
    gPool8p11_pool11_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0296 : BasePool := (.leaf ⟨((-9605, 340, 2780), (-452,
    -9989, -340), (2764, -452, 9605)), 2, 4, 19, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0297 : BasePool := (.leaf ⟨((-10003, -196, 40), (-196,
    9203,
    -3920), (40, -3920, -9205)), 2, 4, 21, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0298 : BasePool := (.node gPool8p11_pool11_part_0296
    gPool8p11_pool11_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0299 : BasePool := (.node gPool8p11_pool11_part_0295
    gPool8p11_pool11_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0300 : BasePool := (.node gPool8p11_pool11_part_0292
    gPool8p11_pool11_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0301 : BasePool := (.leaf ⟨((6355, -7724, -232), (-6380,
    -5075, -5800), (4360, 3832,
    -8149)), 2, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0302 : BasePool := (.leaf ⟨((-7435, 6128, -2696), (-2320,
    1421, 9628), (6280, 7780, 365)),
    2, 5, 6, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0303 : BasePool := (.node gPool8p11_pool11_part_0301
    gPool8p11_pool11_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0304 : BasePool := (.leaf ⟨((4795, -548, -8764), (140,
    9989,
    -548), (8780, 140, 4795)), 2,
    5, 8, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0305 : BasePool := (.leaf ⟨((3451, 8780, -3332), (-8932,
    4165, 1724), (2900, 2380, 9275)), 3, 2, 3,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0306 : BasePool := (.node gPool8p11_pool11_part_0304
    gPool8p11_pool11_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0307 : BasePool := (.node gPool8p11_pool11_part_0303
    gPool8p11_pool11_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0308 : BasePool := (.leaf ⟨((-1421, -4960, 8572), (928,
    8555, 5104), (-9860, 1520, -755)),
    3, 2, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0309 : BasePool := (.leaf ⟨((1613, -6740, -7216), (8620,
    -2605, 4360), (-4816, -6920, 5387)), 3, 2,
    8, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0310 : BasePool := (.node gPool8p11_pool11_part_0308
    gPool8p11_pool11_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0311 : BasePool := (.leaf ⟨((-59, -580, 9988), (6388,
    7685,
    484), (-7700, 6380, 325)), 3, 2, 9,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0312 : BasePool := (.leaf ⟨((1291, -4360, -8912), (4088,
    -7955, 4484), (-9040, -4220, 755)), 3, 2, 15,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0313 : BasePool := (.node gPool8p11_pool11_part_0311
    gPool8p11_pool11_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0314 : BasePool := (.node gPool8p11_pool11_part_0310
    gPool8p11_pool11_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0315 : BasePool := (.node gPool8p11_pool11_part_0307
    gPool8p11_pool11_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0316 : BasePool := (.node gPool8p11_pool11_part_0300
    gPool8p11_pool11_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0317 : BasePool := (.node gPool8p11_pool11_part_0285
    gPool8p11_pool11_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0318 : BasePool := (.leaf ⟨((-1363, -8120, 5684), (1960,
    -5845,
    -7880), (9716, 40, 2387)), 3, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0319 : BasePool := (.leaf ⟨((-1211, -1900, 9748), (-8348,
    -5125,
    -2036), (5380, -8380, -965)), 3, 3, 11, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0320 : BasePool := (.node gPool8p11_pool11_part_0318
    gPool8p11_pool11_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0321 : BasePool := (.leaf ⟨((-9485, -1120, 2980), (3136,
    -1675, 9352), (-548, 9800, 1939)), 3, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0322 : BasePool := (.leaf ⟨((-7987, 6016, -340), (3616,
    5237,
    7720), (4820, 6040, -6355)), 3, 4, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0323 : BasePool := (.node gPool8p11_pool11_part_0321
    gPool8p11_pool11_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0324 : BasePool := (.node gPool8p11_pool11_part_0320
    gPool8p11_pool11_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0325 : BasePool := (.leaf ⟨((8429, -2372, -4840),
    (-1660, 7405, -6520), (5128, 6296, 5845)), 3, 4, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0326 : BasePool := (.leaf ⟨((-955, 6460, 7580), (6860,
    5947, -4204), (-7220, 4796, -4997)), 3, 5, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0327 : BasePool := (.node gPool8p11_pool11_part_0325
    gPool8p11_pool11_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0328 : BasePool := (.leaf ⟨((-7685, 6404, 172),
    (-6380, -7675, 700), (580, 428, 9979)), 3, 5, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0329 : BasePool := (.leaf ⟨((4805, 8764, 452), (1420,
    -1285, 9820), (8660, -4652, -1861)), 3, 5, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0330 : BasePool := (.node gPool8p11_pool11_part_0328
    gPool8p11_pool11_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0331 : BasePool := (.node gPool8p11_pool11_part_0327
    gPool8p11_pool11_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0332 : BasePool := (.node gPool8p11_pool11_part_0324
    gPool8p11_pool11_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0333 : BasePool := (.leaf ⟨((955,
    -1156, 9892), (620, 9925, 1100), (-9940, 508, 1019)), 3, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0334 : BasePool := (.leaf ⟨((7685, 484,
    -6388), (6380, 325, 7700), (580, -9988, -59)), 3, 5, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0335 : BasePool := (.node gPool8p11_pool11_part_0333
    gPool8p11_pool11_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0336 : BasePool := (.leaf ⟨((-7795, 6244,
    -592), (-5020, -5645, 6560), (3760, 5408, 7531)), 3, 6, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0337 : BasePool := (.leaf ⟨((8635, 4364, 2548),
    (2780, -8315, 4820), (4220, -3452, -8389)), 3, 6, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0338 : BasePool := (.node gPool8p11_pool11_part_0336
    gPool8p11_pool11_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0339 : BasePool := (.node gPool8p11_pool11_part_0335
    gPool8p11_pool11_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0340 : BasePool := (.leaf ⟨((-955,
    -8852, -4564), (6460, 2939, -7052), (7580, -3620, 5435)), 3, 6, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0341 : BasePool := (.leaf ⟨((-9205,
    -1880, 3440), (-1880, -5587, -8084), (3440, -8084, 4787)), 3, 6, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0342 : BasePool := (.node gPool8p11_pool11_part_0340
    gPool8p11_pool11_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0343 : BasePool := (.leaf ⟨((-1165, 3280, -9380), (9232,
    3851, 200), (3676, -8632, -3475)), 4, 1, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0344 : BasePool := (.leaf ⟨((-9925, -1100, -620), (508,
    1019, -9940), (1156, -9892, -955)), 4, 1, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0345 : BasePool := (.node gPool8p11_pool11_part_0343
    gPool8p11_pool11_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0346 : BasePool := (.node gPool8p11_pool11_part_0342
    gPool8p11_pool11_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0347 : BasePool := (.node gPool8p11_pool11_part_0339
    gPool8p11_pool11_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0348 : BasePool := (.node gPool8p11_pool11_part_0332
    gPool8p11_pool11_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0349 : BasePool := (.leaf ⟨((661, 9248, -3760), (9440,
    -1805, -2780), (-3248, -3364,
    -8845)), 4, 1, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0350 : BasePool := (.leaf ⟨((7795, -3940, 4880), (-4708,
    -8819, 400), (4144, -2608,
    -8725)), 4, 1, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0351 : BasePool := (.node gPool8p11_pool11_part_0349
    gPool8p11_pool11_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0352 : BasePool := (.leaf ⟨((-1595, 7220, 6740), (2204,
    -6395, 7372), (9628,
    2660, -571)), 4, 2, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0353 : BasePool := (.leaf ⟨((8845, -1120, -4540), (-1856,
    8075, -5608), (4292, 5800,
    6931)), 4, 2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0354 : BasePool := (.node gPool8p11_pool11_part_0352
    gPool8p11_pool11_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0355 : BasePool := (.node gPool8p11_pool11_part_0351
    gPool8p11_pool11_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0356 : BasePool := (.leaf ⟨((-979, 7480, -6572), (-6728,
    -5365, -5104),
    (-7340, 3920, 5555)), 4, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0357 : BasePool := (.leaf ⟨((-4205, -8680, 2660), (-1624,
    -2165, -9632),
    (8932, -4480, -499)), 4, 2, 18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0358 : BasePool := (.node gPool8p11_pool11_part_0356
    gPool8p11_pool11_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0359 : BasePool := (.leaf ⟨((8723, 4360, 2236), (-4840,
    6955, 5320),
    (764, -5720, 8173)), 4, 3, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0360 : BasePool := (.leaf ⟨((8627, -560, -5036), (-4880,
    -3595, -7960), (-1364,
    9320, -3373)), 4, 3, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0361 : BasePool := (.node gPool8p11_pool11_part_0359
    gPool8p11_pool11_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0362 : BasePool := (.node gPool8p11_pool11_part_0358
    gPool8p11_pool11_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0363 : BasePool := (.node gPool8p11_pool11_part_0355
    gPool8p11_pool11_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0364 : BasePool := (.leaf ⟨((-7469, -6508, 1400), (-2900,
    5075, 8120), (-5992, 5656, -5675)), 4, 4, 11, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0365 : BasePool := (.leaf ⟨((8845, 1340, -4480), (-4292,
    6131,
    -6640), (1856, 7792, 5995)), 4, 4, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0366 : BasePool := (.node gPool8p11_pool11_part_0364
    gPool8p11_pool11_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0367 : BasePool := (.leaf ⟨((8627, -5036, -560), (1364,
    3373,
    -9320), (4880, 7960, 3595)), 4, 4, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0368 : BasePool := (.leaf ⟨((-6005, -6520, 4640), (200,
    5677, 8236),
    (-8000, 5036, -3277)), 4, 5, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0369 : BasePool := (.node gPool8p11_pool11_part_0367
    gPool8p11_pool11_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0370 : BasePool := (.node gPool8p11_pool11_part_0366
    gPool8p11_pool11_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0371 : BasePool := (.leaf ⟨((-7795, 2416, 5788), (5680,
    6635,
    4880), (-2660, 7088, -6541)), 4, 5, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0372 : BasePool := (.leaf ⟨((5755, -3700, -7300), (7780,
    5243,
    3476), (2540, -7676, 5893)), 4, 6, 10, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0373 : BasePool := (.node gPool8p11_pool11_part_0371
    gPool8p11_pool11_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0374 : BasePool := (.leaf ⟨((-3335, 6670, -6670), (6670,
    -3335, -6670), (-6670, -6670, -3335)), 2, 0, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0375 : BasePool := (.leaf ⟨((-1305, -2610, 9570), (-7830,
    -5655, -2610), (6090, -7830, -1305)), 0, 0, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0376 : BasePool := (.node gPool8p11_pool11_part_0374
    gPool8p11_pool11_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0377 : BasePool := (.node gPool8p11_pool11_part_0373
    gPool8p11_pool11_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0378 : BasePool := (.node gPool8p11_pool11_part_0370
    gPool8p11_pool11_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0379 : BasePool := (.node gPool8p11_pool11_part_0363
    gPool8p11_pool11_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0380 : BasePool := (.node gPool8p11_pool11_part_0348
    gPool8p11_pool11_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0381 : BasePool := (.node gPool8p11_pool11_part_0317
    gPool8p11_pool11_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0382 : BasePool := (.leaf ⟨((3335, 6670, -6670), (1334,
    -7337, -6670), (-9338, 1334, -3335)), 3, 4, 0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0383 : BasePool := (.leaf ⟨((10005, 0, 0), (0, 9867,
    1656),
    (0, -1656, 9867)), 0, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0384 : BasePool := (.node gPool8p11_pool11_part_0382
    gPool8p11_pool11_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0385 : BasePool := (.leaf ⟨((-3795, -8280, 4140), (-8280,
    1035, -5520), (4140, -5520, -7245)), 0, 0, 0, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0386 : BasePool := (.leaf ⟨((725, -8120, 5800), (3016,
    -5365, -7888), (9512, 2320, 2059)), 4, 3, 22, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0387 : BasePool := (.node gPool8p11_pool11_part_0385
    gPool8p11_pool11_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0388 : BasePool := (.node gPool8p11_pool11_part_0384
    gPool8p11_pool11_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0389 : BasePool := (.leaf ⟨((-9019, -1508, 4060), (-580,
    9715, 2320), (-4292, 1856, -8845)), 4, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0390 : BasePool := (.leaf ⟨((1035, 5520, -8280), (5520,
    -7245, -4140), (-8280, -4140, -3795)), 0, 0, 0, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0391 : BasePool := (.node gPool8p11_pool11_part_0389
    gPool8p11_pool11_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0392 : BasePool := (.leaf ⟨((69, 9108, -4140), (-4140,
    3795,
    8280), (9108, 1656, 3795)), 0, 4, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0393 : BasePool := (.leaf ⟨((1495, 8050, -5750), (9890,
    -1081, 1058), (230, -5842, -8119)), 1, 6, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0394 : BasePool := (.node gPool8p11_pool11_part_0392
    gPool8p11_pool11_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0395 : BasePool := (.node gPool8p11_pool11_part_0391
    gPool8p11_pool11_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0396 : BasePool := (.node gPool8p11_pool11_part_0388
    gPool8p11_pool11_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0397 : BasePool := (.leaf ⟨((-1495, -5750, 8050), (-9430,
    3289, 598), (-2990, -7498, -5911)), 4, 6,
    0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0398 : BasePool := (.leaf ⟨((685, -9880, 1420), (-5720,
    -1555, -8060), (8180, -260, -5755)), 3, 0, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0399 : BasePool := (.node gPool8p11_pool11_part_0397
    gPool8p11_pool11_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0400 : BasePool := (.leaf ⟨((-5165, -7480, 4180), (-7480,
    1555, -6460), (4180, -6460, -6395)), 3, 0, 15,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0401 : BasePool := (.leaf ⟨((4953, 4446, -7470), (-4950,
    -5625, -6630), (-7146, 6978, -585)), 0, 4, 4,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0402 : BasePool := (.node gPool8p11_pool11_part_0400
    gPool8p11_pool11_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0403 : BasePool := (.node gPool8p11_pool11_part_0399
    gPool8p11_pool11_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0404 : BasePool := (.leaf ⟨((-1915, -9220, 3380), (-9820,
    1805, -640), (-20, -3440, -9395)),
    1, 0, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0405 : BasePool := (.leaf ⟨((1555, 9860, -680), (-9860,
    1595, 580), (680, 580, 9965)), 3, 0, 15,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0406 : BasePool := (.node gPool8p11_pool11_part_0404
    gPool8p11_pool11_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0407 : BasePool := (.leaf ⟨((5995, 5120, -6160), (4480,
    4235, 7880), (6640, -7480, 245)), 4, 0, 11,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0408 : BasePool := (.leaf ⟨((-763, -9860, -1516), (-7220,
    1595, -6740), (6884, 580, -7237)), 3, 3, 11,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0409 : BasePool := (.node gPool8p11_pool11_part_0407
    gPool8p11_pool11_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0410 : BasePool := (.node gPool8p11_pool11_part_0406
    gPool8p11_pool11_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0411 : BasePool := (.node gPool8p11_pool11_part_0403
    gPool8p11_pool11_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0412 : BasePool := (.node gPool8p11_pool11_part_0396
    gPool8p11_pool11_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0413 : BasePool := (.leaf ⟨((-5365, -8336, 1352), (-2320,
    2995, 9260),
    (-8120, 4652, -3539)), 3, 5, 21, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0414 : BasePool := (.leaf ⟨((965, 4684, -8788), (5380,
    -7675, -3500),
    (-8380, -4388, -3259)), 3, 5, 23, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0415 : BasePool := (.node gPool8p11_pool11_part_0413
    gPool8p11_pool11_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0416 : BasePool := (.leaf ⟨((-5299, -8468, -560), (7700,
    -5075,
    3880), (-3568, 1624, 9205)), 4, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0417 : BasePool := (.leaf ⟨((5555, 5104, -6572), (3920,
    5365, 7480),
    (7340, -6728, 979)), 4, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0418 : BasePool := (.node gPool8p11_pool11_part_0416
    gPool8p11_pool11_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0419 : BasePool := (.node gPool8p11_pool11_part_0415
    gPool8p11_pool11_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0420 : BasePool := (.leaf ⟨((1035, -8280, 5520), (-8280,
    -3795, -4140), (5520, -4140, -7245)), 0, 0, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0421 : BasePool := (.leaf ⟨((8845, -580, -4640), (-580,
    9715,
    -2320), (4640, 2320, 8555)), 3, 0, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0422 : BasePool := (.node gPool8p11_pool11_part_0420
    gPool8p11_pool11_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0423 : BasePool := (.leaf ⟨((-7015, 2530, 6670), (4094,
    -6233,
    6670), (5842, 7406, 3335)), 4, 1, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0424 : BasePool := (.leaf ⟨((1305, -2610, 9570), (174,
    9657,
    2610),
    (-9918, -174, 1305)), 0, 1, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0425 : BasePool := (.node gPool8p11_pool11_part_0423
    gPool8p11_pool11_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0426 : BasePool := (.node gPool8p11_pool11_part_0422
    gPool8p11_pool11_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0427 : BasePool := (.node gPool8p11_pool11_part_0419
    gPool8p11_pool11_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0428 : BasePool := (.leaf ⟨((-6003, 5520, 5796), (0,
    7245, -6900), (-8004, -4140, -4347)), 0, 2, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0429 : BasePool := (.leaf ⟨((-3245, 3380, 8840), (3380,
    -8315, 4420), (8840, 4420, 1555)), 4, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0430 : BasePool := (.node gPool8p11_pool11_part_0428
    gPool8p11_pool11_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0431 : BasePool := (.leaf ⟨((5607, -8250, -774), (8274,
    5625, -18), (450, -630, 9975)), 0, 2, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0432 : BasePool := (.leaf ⟨((-585, 9870, -1530), (-822,
    -1575,
    -9846), (-9954, -450, 903)), 0, 2, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0433 : BasePool := (.node gPool8p11_pool11_part_0431
    gPool8p11_pool11_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0434 : BasePool := (.node gPool8p11_pool11_part_0430
    gPool8p11_pool11_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0435 : BasePool := (.leaf ⟨((-5655, 2610, -7830),
    (7290, -2871, -6222), (-3870, -9222, -279)), 0, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0436 : BasePool := (.leaf ⟨((-1575, -450, -9870),
    (5250, -8505, -450), (-8370, -5250, 1575)), 0, 0, 7, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0437 : BasePool := (.node gPool8p11_pool11_part_0435
    gPool8p11_pool11_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0438 : BasePool := (.leaf ⟨((-855, -4470,
    8910), (3510, -8505, -3930), (9330, 2790, 2295)), 0, 0, 19, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0439 : BasePool := (.leaf ⟨((1719, 4710, -8658),
    (-9570, -1305, -2610), (-2358, 8730, 4281)), 0, 2, 7, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0440 : BasePool := (.node gPool8p11_pool11_part_0438
    gPool8p11_pool11_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0441 : BasePool := (.node gPool8p11_pool11_part_0437
    gPool8p11_pool11_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0442 : BasePool := (.node gPool8p11_pool11_part_0434
    gPool8p11_pool11_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0443 : BasePool := (.node gPool8p11_pool11_part_0427
    gPool8p11_pool11_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0444 : BasePool := (.node gPool8p11_pool11_part_0412
    gPool8p11_pool11_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0445 : BasePool := (.leaf ⟨((-855, -9330, -3510), (8922,
    855, -4446), (4446, -3510, 8247)), 0, 3, 4, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0446 : BasePool := (.leaf ⟨((-1065, -1422, -9846), (6570,
    7335, -1770), (7470, -6654, 153)), 0, 5, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0447 : BasePool := (.node gPool8p11_pool11_part_0445
    gPool8p11_pool11_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0448 : BasePool := (.leaf ⟨((7065, 6426, -2982), (6930,
    -7143, 1026), (-1470, -2790, -9495)), 0, 5, 23,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0449 : BasePool := (.leaf ⟨((-2765, -3920, -8780), (8848,
    2539, -3920), (3764, -8848, 2765)), 1, 1, 5, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0450 : BasePool := (.node gPool8p11_pool11_part_0448
    gPool8p11_pool11_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0451 : BasePool := (.node gPool8p11_pool11_part_0447
    gPool8p11_pool11_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0452 : BasePool := (.leaf ⟨((-2549, -7832, 5680), (-8600,
    4525, 2380), (-4432, -4276, -7885)), 1,
    1, 7, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0453 : BasePool := (.leaf ⟨((9541, 2900, -812), (-1412,
    1925, -9716), (-2660, 9380, 2245)), 3, 2, 9,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0454 : BasePool := (.node gPool8p11_pool11_part_0452
    gPool8p11_pool11_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0455 : BasePool := (.leaf ⟨((-2773, -7064, 6520), (6136,
    3923, 6860), (-7400, 5900, 3245)), 4, 1, 5,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0456 : BasePool := (.leaf ⟨((5459, 7480, -3788), (-8312,
    4235, -3616), (-1100, 5120, 8525)), 4, 2, 18,
    6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0457 : BasePool := (.node gPool8p11_pool11_part_0455
    gPool8p11_pool11_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0458 : BasePool := (.node gPool8p11_pool11_part_0454
    gPool8p11_pool11_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0459 : BasePool := (.node gPool8p11_pool11_part_0451
    gPool8p11_pool11_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0460 : BasePool := (.leaf ⟨((8939, 1120, -4352), (-352,
    -9485, -3164), (-4480, 2980,
    -8435)), 4, 3, 4, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0461 : BasePool := (.leaf ⟨((-5645, 7748, 2864), (8260,
    5261, 2048), (80, 3520, -9365)), 4,
    5, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0462 : BasePool := (.node gPool8p11_pool11_part_0460
    gPool8p11_pool11_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0463 : BasePool := (.leaf ⟨((1035, 8280, -5520), (8280,
    -3795, -4140), (-5520, -4140, -7245)),
    0, 0, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0464 : BasePool := (.leaf ⟨((-1595, -580, -9860), (6380,
    -7685, -580), (-7540, -6380, 1595)), 3, 0,
    8, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0465 : BasePool := (.node gPool8p11_pool11_part_0463
    gPool8p11_pool11_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0466 : BasePool := (.node gPool8p11_pool11_part_0462
    gPool8p11_pool11_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0467 : BasePool := (.leaf ⟨((8855, -3910, -2530), (1334,
    7337, -6670), (4462, 5566,
    7015)), 1, 1, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0468 : BasePool := (.leaf ⟨((-3335, -5842, -7406),
    (-6670,
    7015, -2530), (6670, 4094,
    -6233)), 3, 5, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0469 : BasePool := (.node gPool8p11_pool11_part_0467
    gPool8p11_pool11_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0470 : BasePool := (.leaf ⟨((-5075, 6380, -5800), (4756,
    7685, 4292), (7192, -580,
    -6931)), 4, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0471 : BasePool := (.leaf ⟨((1495, -230, -9890), (-2990,
    -9545, -230), (-9430, 2990,
    -1495)), 1, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0472 : BasePool := (.node gPool8p11_pool11_part_0470
    gPool8p11_pool11_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0473 : BasePool := (.node gPool8p11_pool11_part_0469
    gPool8p11_pool11_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0474 : BasePool := (.node gPool8p11_pool11_part_0466
    gPool8p11_pool11_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0475 : BasePool := (.node gPool8p11_pool11_part_0459
    gPool8p11_pool11_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0476 : BasePool := (.leaf ⟨((-585, -7470, 6630), (9870,
    585, 1530), (-1530, 6630, 7335)), 0, 0, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0477 : BasePool := (.leaf ⟨((-6345, -5130, 5790), (6090,
    1305,
    7830), (-4770, 8490, 2295)), 0, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0478 : BasePool := (.node gPool8p11_pool11_part_0476
    gPool8p11_pool11_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0479 : BasePool := (.leaf ⟨((4521, 522, 8910), (8478,
    2871,
    -4470), (-2790, 9570, 855)), 0, 4, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0480 : BasePool := (.leaf ⟨((7785, 1770, 6030), (-5130,
    7335, 4470),
    (-3630, -6570, 6615)), 0, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0481 : BasePool := (.node gPool8p11_pool11_part_0479
    gPool8p11_pool11_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0482 : BasePool := (.node gPool8p11_pool11_part_0478
    gPool8p11_pool11_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0483 : BasePool := (.leaf ⟨((-6035, -7480, -2780), (7720,
    -6355, 340), (-2020, -1940, 9605)), 3, 0, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0484 : BasePool := (.leaf ⟨((-965, 9020, 4220), (-8380,
    1555,
    -5240), (-5380, -4040, 7405)), 4, 0, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0485 : BasePool := (.node gPool8p11_pool11_part_0483
    gPool8p11_pool11_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0486 : BasePool := (.leaf ⟨((2631, 1350, -9558), (-2430,
    -9495, -2010), (-9342, 2850, -2169)), 0, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0487 : BasePool := (.leaf ⟨((-9, -7938, -6090), (1638,
    -6009, 7830), (-9870, -990, 1305)), 0, 4, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0488 : BasePool := (.node gPool8p11_pool11_part_0486
    gPool8p11_pool11_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0489 : BasePool := (.node gPool8p11_pool11_part_0485
    gPool8p11_pool11_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0490 : BasePool := (.node gPool8p11_pool11_part_0482
    gPool8p11_pool11_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0491 : BasePool := (.leaf ⟨((2059,
    -2320, -9512), (-9712, -1715, -1684), (-1240, 9580, -2605)), 3, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0492 : BasePool := (.leaf ⟨((595,
    -4168, 9076), (9160, 3851, 1168), (-3980, 8240, 4045)), 3, 5, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0493 : BasePool := (.node gPool8p11_pool11_part_0491
    gPool8p11_pool11_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0494 : BasePool := (.leaf ⟨((4165,
    -2380, 8780), (-1724, 9275, 3332), (-8932, -2900, 3451)), 4, 3, 6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0495 : BasePool := (.leaf ⟨((403, 8996,
    -4360), (-4004, -3853, -8320), (-9160, 2080, 3445)), 4, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0496 : BasePool := (.node gPool8p11_pool11_part_0494
    gPool8p11_pool11_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0497 : BasePool := (.node gPool8p11_pool11_part_0493
    gPool8p11_pool11_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0498 : BasePool := (.leaf ⟨((-2005, -2936, 9352), (-7720,
    6355, 340), (-6040, -7148, -3539)), 4, 5, 22, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0499 : BasePool := (.leaf ⟨((-1495, -6118, 7774), (9430,
    1495, 2990), (-2990, 7774, 5543)), 2, 6, 0, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0500 : BasePool := (.node gPool8p11_pool11_part_0498
    gPool8p11_pool11_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0501 : BasePool := (.leaf ⟨((-6233, -2530, -7406), (4094,
    7015, -5842), (6670, -6670, -3335)), 3, 3, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0502 : BasePool := (.leaf ⟨((-2185, -9062, -3634),
    (-7130,
    4025, -5750), (6670, 1334, -7337)), 3, 6, 0, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0503 : BasePool := (.node gPool8p11_pool11_part_0501
    gPool8p11_pool11_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0504 : BasePool := (.node gPool8p11_pool11_part_0500
    gPool8p11_pool11_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0505 : BasePool := (.node gPool8p11_pool11_part_0497
    gPool8p11_pool11_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0506 : BasePool := (.node gPool8p11_pool11_part_0490
    gPool8p11_pool11_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0507 : BasePool := (.node gPool8p11_pool11_part_0475
    gPool8p11_pool11_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0508 : BasePool := (.node gPool8p11_pool11_part_0444
    gPool8p11_pool11_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0509 : BasePool := (.node gPool8p11_pool11_part_0381
    gPool8p11_pool11_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p11_pool11_part_0510 : BasePool := (.node gPool8p11_pool11_part_0254
    gPool8p11_pool11_part_0509)

/-- Generated certificate root. -/
noncomputable def pool11 : BasePool := gPool8p11_pool11_part_0510

theorem pool11_ok : poolValid 23 29 dirs23 dirs29 pool11 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
