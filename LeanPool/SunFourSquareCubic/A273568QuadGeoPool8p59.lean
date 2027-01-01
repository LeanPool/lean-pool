/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p59 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool59` for the quad geo pool8p59 case. -/
noncomputable abbrev gPool8p59_pool59_part_0000 : BasePool := (.leaf ⟨((1525, 4880, -8600), (-8144,
    5555, 1708), (5608, 6740, 4819)), 3, 2, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0001 : BasePool := (.leaf ⟨((8435, 5380, 80), (1796,
    -2675,
    -9472), (-5072, 8000, -3221)), 3, 2, 23, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0002 : BasePool := (.node gPool8p59_pool59_part_0000
    gPool8p59_pool59_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0003 : BasePool := (.leaf ⟨((-6149, 620, -7868), (7132,
    -3835, -5876), (-3380, -9220, 1915)), 3, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0004 : BasePool := (.leaf ⟨((-6643, -7280, 1724), (5840,
    -3605, 7280), (-4676, 5840, 6643)), 3, 3, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0005 : BasePool := (.node gPool8p59_pool59_part_0003
    gPool8p59_pool59_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0006 : BasePool := (.node gPool8p59_pool59_part_0002
    gPool8p59_pool59_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0007 : BasePool := (.leaf ⟨((-773, -9940, -836),
    (1660, -955, 9820), (-9836, 620, 1723)), 3, 3, 7, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0008 : BasePool := (.leaf ⟨((7685, -4220, 4820), (4756,
    -1285, -8708), (4292, 8980, 1019)), 3, 3, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0009 : BasePool := (.node gPool8p59_pool59_part_0007
    gPool8p59_pool59_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0010 : BasePool := (.leaf ⟨((7405, 4220, -5240), (4,
    -7795, -6272), (-6728, 4640, -5771)), 3, 3, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0011 : BasePool := (.leaf ⟨((-5125, 5380, -6700), (596,
    8005, 5972), (8572, 2660, -4421)), 3, 3, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0012 : BasePool := (.node gPool8p59_pool59_part_0010
    gPool8p59_pool59_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0013 : BasePool := (.node gPool8p59_pool59_part_0009
    gPool8p59_pool59_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0014 : BasePool := (.node gPool8p59_pool59_part_0006
    gPool8p59_pool59_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0015 : BasePool := (.leaf ⟨((-7435,
    6280, -2320), (2696, -365, -9628), (-6128, -7780, -1421)), 3, 3, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0016 : BasePool := (.leaf ⟨((-3725,
    -8380, 4000), (-836, 4595, 8848), (-9248, 2960, -2411)), 3, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0017 : BasePool := (.node gPool8p59_pool59_part_0015
    gPool8p59_pool59_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0018 : BasePool := (.leaf ⟨((1421, 928, -9860), (8320,
    -5515, 680), (-5372, -8296, -1555)), 4, 1, 24, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0019 : BasePool := (.leaf ⟨((5435, 8380, 580), (7444,
    -5125,
    4292), (3892, -1900, -9019)), 4, 2, 15, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0020 : BasePool := (.node gPool8p59_pool59_part_0018
    gPool8p59_pool59_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0021 : BasePool := (.node gPool8p59_pool59_part_0017
    gPool8p59_pool59_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0022 : BasePool := (.leaf ⟨((-1229, -8620, 4928), (-428,
    -4915, -8704), (9920, -1280, 235)), 4, 2, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0023 : BasePool := (.leaf ⟨((4525, 8120, -3700), (-7064,
    725, -7048), (-5452, 5800, 6061)), 4, 3, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0024 : BasePool := (.node gPool8p59_pool59_part_0022
    gPool8p59_pool59_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0025 : BasePool := (.leaf ⟨((1595, -6380, 7540), (2204,
    7675, 6028), (-9628, 700, 2629)), 4, 3, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0026 : BasePool := (.leaf ⟨((-955, -7580, 6460), (7220,
    -4997, -4796), (6860, 4204, 5947)), 4, 5, 2, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0027 : BasePool := (.node gPool8p59_pool59_part_0025
    gPool8p59_pool59_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0028 : BasePool := (.node gPool8p59_pool59_part_0024
    gPool8p59_pool59_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0029 : BasePool := (.node gPool8p59_pool59_part_0021
    gPool8p59_pool59_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0030 : BasePool := (.node gPool8p59_pool59_part_0014
    gPool8p59_pool59_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0031 : BasePool := (.leaf ⟨((5075, 8584, -812), (-3880,
    3115, 8680), (7700, -4088, 4909)),
    4, 6, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0032 : BasePool := (.leaf ⟨((5555, 2464, 7948), (3520,
    -9355, 440), (7540, 2552, -6061)), 4, 6, 20,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0033 : BasePool := (.node gPool8p59_pool59_part_0031
    gPool8p59_pool59_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0034 : BasePool := (.leaf ⟨((965, -3476, -9332), (4220,
    8635, -2780), (9020, -3668, 2299)), 4, 6,
    24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0035 : BasePool := (.leaf ⟨((-9995, 440, 80), (-328,
    -8429,
    5380), (304, 5372, 8435)), 4, 1, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0036 : BasePool := (.node gPool8p59_pool59_part_0034
    gPool8p59_pool59_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0037 : BasePool := (.node gPool8p59_pool59_part_0033
    gPool8p59_pool59_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0038 : BasePool := (.leaf ⟨((5299, 7700, -3568), (8468,
    -5075, 1624), (-560, -3880, -9205)), 4, 2,
    19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0039 : BasePool := (.leaf ⟨((-7675, 3500, -5380), (-6380,
    -5075, 5800), (-700, 7880, 6125)), 1, 0, 21,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0040 : BasePool := (.node gPool8p59_pool59_part_0038
    gPool8p59_pool59_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0041 : BasePool := (.leaf ⟨((4045, -3980, -8240), (6380,
    7685, -580), (6560, -5020, 5645)), 1, 0,
    23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0042 : BasePool := (.leaf ⟨((5965, 1516, 7888), (6380,
    5075,
    -5800), (-4880, 8488, 2059)), 1, 5, 21,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0043 : BasePool := (.node gPool8p59_pool59_part_0041
    gPool8p59_pool59_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0044 : BasePool := (.node gPool8p59_pool59_part_0040
    gPool8p59_pool59_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0045 : BasePool := (.node gPool8p59_pool59_part_0037
    gPool8p59_pool59_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0046 : BasePool := (.leaf ⟨((-8525, -1172, 5104), (-1900,
    9779, -928), (-4880, -1760,
    -8555)), 1, 5, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0047 : BasePool := (.leaf ⟨((8149, -4360, -3832), (232,
    -6355, 7724), (-5800, -6380,
    -5075)), 4, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0048 : BasePool := (.node gPool8p59_pool59_part_0046
    gPool8p59_pool59_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0049 : BasePool := (.leaf ⟨((-8525, 1172, -5104), (1900,
    9779, -928), (4880,
    -1760, -8555)), 4, 5, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0050 : BasePool := (.leaf ⟨((3335, -230, -9430), (6670,
    -7015, 2530), (-6670,
    -7130, -2185)), 3, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0051 : BasePool := (.node gPool8p59_pool59_part_0049
    gPool8p59_pool59_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0052 : BasePool := (.node gPool8p59_pool59_part_0048
    gPool8p59_pool59_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0053 : BasePool := (.leaf ⟨((9715, -2320, 580), (-1856,
    -8845,
    -4292), (1508, 4060, -9019)), 3, 3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0054 : BasePool := (.leaf ⟨((1817, -1610, 9706), (2806,
    9545, 1058),
    (-9430, 2530, 2185)), 4, 2, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0055 : BasePool := (.node gPool8p59_pool59_part_0053
    gPool8p59_pool59_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0056 : BasePool := (.leaf ⟨((3245, 9460, -280), (6860,
    -2555, -6820),
    (-6520, 2020, -7315)), 3, 0, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0057 : BasePool := (.leaf ⟨((4045, 8240, -3980), (-6560,
    5645, 5020),
    (6380, 580, 7685)), 3, 0, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0058 : BasePool := (.node gPool8p59_pool59_part_0056
    gPool8p59_pool59_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0059 : BasePool := (.node gPool8p59_pool59_part_0055
    gPool8p59_pool59_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0060 : BasePool := (.node gPool8p59_pool59_part_0052
    gPool8p59_pool59_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0061 : BasePool := (.node gPool8p59_pool59_part_0045
    gPool8p59_pool59_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0062 : BasePool := (.node gPool8p59_pool59_part_0030
    gPool8p59_pool59_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0063 : BasePool := (.leaf ⟨((-6345,
    7470, 2010), (-4122, -1065, -9054), (-6546, -6570, 3753)), 0, 3, 20, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0064 : BasePool := (.leaf ⟨((-4499,
    280, 8932), (-2632, 9515, -1624), (-8540, -3080, -4205)), 1, 3, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0065 : BasePool := (.node gPool8p59_pool59_part_0063
    gPool8p59_pool59_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0066 : BasePool := (.leaf ⟨((-6085, -5180, 6020), (532,
    7301, 6820), (-7924, 4468, -4165)), 3, 1, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0067 : BasePool := (.leaf ⟨((6355, 1940, 7480), (5972,
    -7379, -3160), (4904, 6472, -5845)), 3, 1, 15, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0068 : BasePool := (.node gPool8p59_pool59_part_0066
    gPool8p59_pool59_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0069 : BasePool := (.node gPool8p59_pool59_part_0065
    gPool8p59_pool59_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0070 : BasePool := (.leaf ⟨((2885, -20, -9580), (-4388,
    8891, -1340), (8516, 4588, 2555)), 3, 1, 22, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0071 : BasePool := (.leaf ⟨((9139, 980, 3952), (-4052,
    1235,
    9064), (400, -9880, 1525)), 3, 2, 16, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0072 : BasePool := (.node gPool8p59_pool59_part_0070
    gPool8p59_pool59_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0073 : BasePool := (.leaf ⟨((7337, -5750, 3634), (1334,
    -4025, -9062), (6670, 7130, -2185)), 4, 3, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0074 : BasePool := (.leaf ⟨((8555, -1760, -4880), (4640,
    6805, 5680), (2320, -7120, 6635)), 4, 0, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0075 : BasePool := (.node gPool8p59_pool59_part_0073
    gPool8p59_pool59_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0076 : BasePool := (.node gPool8p59_pool59_part_0072
    gPool8p59_pool59_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0077 : BasePool := (.node gPool8p59_pool59_part_0069
    gPool8p59_pool59_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0078 : BasePool := (.leaf ⟨((-5555, -3520, -7540),
    (-4880,
    -5965, 6380), (-6740, 7220, 1595)), 4,
    0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0079 : BasePool := (.leaf ⟨((-6955, 4360, 5720), (7160,
    3445, 6080), (680, 8320, -5515)), 3, 0, 16,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0080 : BasePool := (.node gPool8p59_pool59_part_0078
    gPool8p59_pool59_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0081 : BasePool := (.leaf ⟨((-4885, -8480, 2080), (-2080,
    3445, 9160), (-8480, 4040, -3445)), 4, 0,
    12, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0082 : BasePool := (.leaf ⟨((5895, -3090, -7470), (7626,
    5193, 3870), (2682, -7974, 5415)), 0, 1, 12,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0083 : BasePool := (.node gPool8p59_pool59_part_0081
    gPool8p59_pool59_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0084 : BasePool := (.node gPool8p59_pool59_part_0080
    gPool8p59_pool59_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0085 : BasePool := (.leaf ⟨((-9369, -1890, 2958), (3510,
    -5145, 7830), (42, 8370, 5481)), 0,
    2, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0086 : BasePool := (.leaf ⟨((-8845, -3760, 2780), (-4640,
    7795, -4220), (-580, -5020, -8635)), 1, 0,
    8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0087 : BasePool := (.node gPool8p59_pool59_part_0085
    gPool8p59_pool59_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0088 : BasePool := (.leaf ⟨((245, -7880, -6160), (-7480,
    -4235, 5120), (-6640, 4480, -5995)), 3,
    0, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0089 : BasePool := (.leaf ⟨((5075, 3880, -7700), (-5800,
    -5075, -6380), (-6380, 7700, -325)), 4, 0,
    22, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0090 : BasePool := (.node gPool8p59_pool59_part_0088
    gPool8p59_pool59_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0091 : BasePool := (.node gPool8p59_pool59_part_0087
    gPool8p59_pool59_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0092 : BasePool := (.node gPool8p59_pool59_part_0084
    gPool8p59_pool59_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0093 : BasePool := (.node gPool8p59_pool59_part_0077
    gPool8p59_pool59_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0094 : BasePool := (.leaf ⟨((-3255, 5310, 7830), (2214,
    -7623, 6090),
    (9198, 3714, 1305)), 0, 1, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0095 : BasePool := (.leaf ⟨((-3609, -9138, 1890), (3738,
    441, 9270), (-8550,
    4050, 3255)), 0, 4, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0096 : BasePool := (.node gPool8p59_pool59_part_0094
    gPool8p59_pool59_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0097 : BasePool := (.leaf ⟨((-6035, 2020, 7720), (4316,
    -7315, 5288), (6712,
    6520, 3541)), 1, 2, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0098 : BasePool := (.leaf ⟨((-7685, 580, -6380), (-6196,
    -3205, 7172), (-1628, 9460,
    2821)), 1, 2, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0099 : BasePool := (.node gPool8p59_pool59_part_0097
    gPool8p59_pool59_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0100 : BasePool := (.node gPool8p59_pool59_part_0096
    gPool8p59_pool59_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0101 : BasePool := (.leaf ⟨((301, -8468, 5320), (3500,
    5075,
    7880),
    (-9368, 1624, 3115)), 1, 4, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0102 : BasePool := (.leaf ⟨((-1363, 5684, 8120), (1484,
    -7987, 5840), (9800,
    2000, 245)), 1, 4, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0103 : BasePool := (.node gPool8p59_pool59_part_0101
    gPool8p59_pool59_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0104 : BasePool := (.leaf ⟨((3115, 472, 9496), (6520,
    -7379,
    -1772), (6920,
    6740, -2605)), 1, 5, 8, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0105 : BasePool := (.leaf ⟨((-5435, -1652, 8236), (-8380,
    389, -5452), (580, -9860,
    -1595)), 1, 6, 20, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0106 : BasePool := (.node gPool8p59_pool59_part_0104
    gPool8p59_pool59_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0107 : BasePool := (.node gPool8p59_pool59_part_0103
    gPool8p59_pool59_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0108 : BasePool := (.node gPool8p59_pool59_part_0100
    gPool8p59_pool59_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0109 : BasePool := (.leaf ⟨((2995, -1088, 9484), (-9440,
    1141,
    3112), (-1420, -9880, -685)), 1, 6, 21, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0110 : BasePool := (.leaf ⟨((7675, -700, -6380), (428,
    9979,
    -580),
    (6404, 172, 7685)), 3, 1, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0111 : BasePool := (.node gPool8p59_pool59_part_0109
    gPool8p59_pool59_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0112 : BasePool := (.leaf ⟨((-725, 9800, -1880), (232,
    1901,
    9820),
    (9976, 668, -365)), 3, 1, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0113 : BasePool := (.leaf ⟨((4613, 6820, 5684), (8780,
    -2555, -4060), (-1316,
    6860, -7163)), 3, 2, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0114 : BasePool := (.node gPool8p59_pool59_part_0112
    gPool8p59_pool59_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0115 : BasePool := (.node gPool8p59_pool59_part_0111
    gPool8p59_pool59_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0116 : BasePool := (.leaf ⟨((-4997, 7220, -4796), (-7580,
    -955,
    6460), (4204, 6860, 5947)), 3, 2, 23, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0117 : BasePool := (.leaf ⟨((-9877, -1136, 1120), (-1136,
    77, -9940),
    (1120, -9940, -205)), 4, 1, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0118 : BasePool := (.node gPool8p59_pool59_part_0116
    gPool8p59_pool59_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0119 : BasePool := (.leaf ⟨((-2197, 8320, 5104), (-3520,
    -5555,
    7540), (9104, -140, 4147)), 4, 2, 12, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0120 : BasePool := (.leaf ⟨((-7483, 1060, 6556), (-6380,
    1595, -7540),
    (-1844, -9820, -517)), 4, 2, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0121 : BasePool := (.node gPool8p59_pool59_part_0119
    gPool8p59_pool59_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0122 : BasePool := (.node gPool8p59_pool59_part_0118
    gPool8p59_pool59_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0123 : BasePool := (.node gPool8p59_pool59_part_0115
    gPool8p59_pool59_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0124 : BasePool := (.node gPool8p59_pool59_part_0108
    gPool8p59_pool59_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0125 : BasePool := (.node gPool8p59_pool59_part_0093
    gPool8p59_pool59_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0126 : BasePool := (.node gPool8p59_pool59_part_0062
    gPool8p59_pool59_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0127 : BasePool := (.leaf ⟨((-1067, 5240, 8456), (-9640,
    1555, -2180), (-2456, -8380, 4883)), 4, 3, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0128 : BasePool := (.leaf ⟨((1285, 8708, -4756), (8980,
    1019, 4292), (4220, -4820, -7685)), 4, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0129 : BasePool := (.node gPool8p59_pool59_part_0127
    gPool8p59_pool59_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0130 : BasePool := (.leaf ⟨((6835, -6196, 3872), (7220,
    4915, -4880), (1120, 6128, 7829)), 4, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0131 : BasePool := (.leaf ⟨((3245,
    9460, 280), (1100, -83, -9944), (-9400, 3256, -1067)), 4, 5, 8, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0132 : BasePool := (.node gPool8p59_pool59_part_0130
    gPool8p59_pool59_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0133 : BasePool := (.node gPool8p59_pool59_part_0129
    gPool8p59_pool59_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0134 : BasePool := (.leaf ⟨((-3245, 5720, -7540), (2600,
    8203, 5104), (9100, -304, -4147)), 4, 5, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0135 : BasePool := (.leaf ⟨((5755, 260, 8180), (3700,
    8837,
    -2884), (-7300, 4684, 4987)), 4, 5, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0136 : BasePool := (.node gPool8p59_pool59_part_0134
    gPool8p59_pool59_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0137 : BasePool := (.leaf ⟨((-7685, -4756, 4292), (4220,
    1285, 8980), (-4820, 8708, 1019)), 4, 5, 20, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0138 : BasePool := (.leaf ⟨((235, -6976, -7168), (-9920,
    755, -1060), (1280, 7132, -6899)), 4, 5, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0139 : BasePool := (.node gPool8p59_pool59_part_0137
    gPool8p59_pool59_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0140 : BasePool := (.node gPool8p59_pool59_part_0136
    gPool8p59_pool59_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0141 : BasePool := (.node gPool8p59_pool59_part_0133
    gPool8p59_pool59_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0142 : BasePool := (.leaf ⟨((-3835, -7748, -5036),
    (-8980,
    4411, 52), (2180, 4540, -8645)), 4, 6,
    12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0143 : BasePool := (.leaf ⟨((-3205, -9460, -580), (-9260,
    2995, 2320), (-2020, 1280, -9715)), 1, 0, 4,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0144 : BasePool := (.node gPool8p59_pool59_part_0142
    gPool8p59_pool59_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0145 : BasePool := (.leaf ⟨((4455, -8910, 930), (-3630,
    -2745, -8910), (8190, 3630, -4455)), 0, 0, 4,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0146 : BasePool := (.leaf ⟨((5965, 8032, 76), (-3520,
    2699,
    -8968), (-7220, 5320, 4435)), 1, 5, 18, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0147 : BasePool := (.node gPool8p59_pool59_part_0145
    gPool8p59_pool59_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0148 : BasePool := (.node gPool8p59_pool59_part_0144
    gPool8p59_pool59_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0149 : BasePool := (.leaf ⟨((6707, -7424, -20), (6976,
    6293,
    3440), (-2540, -2320, 9395)), 4, 1,
    19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0150 : BasePool := (.leaf ⟨((8005, -4420, -4060), (-5356,
    -8315, -1508), (-2708, 3380, -9019)), 4, 2, 16,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0151 : BasePool := (.node gPool8p59_pool59_part_0149
    gPool8p59_pool59_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0152 : BasePool := (.leaf ⟨((-7545, 5058, 4194), (6570,
    5895, 4710), (-90, 6306, -7767)), 0, 5, 19,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0153 : BasePool := (.leaf ⟨((-7685, 4820, 4220), (-6380,
    -6355, -4360), (580, -6040, 7955)), 4, 0, 15,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0154 : BasePool := (.node gPool8p59_pool59_part_0152
    gPool8p59_pool59_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0155 : BasePool := (.node gPool8p59_pool59_part_0151
    gPool8p59_pool59_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0156 : BasePool := (.node gPool8p59_pool59_part_0148
    gPool8p59_pool59_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0157 : BasePool := (.node gPool8p59_pool59_part_0141
    gPool8p59_pool59_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0158 : BasePool := (.leaf ⟨((-2797, 200, -9604), (440,
    9995,
    80), (9596,
    -400, -2803)), 1, 3, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0159 : BasePool := (.leaf ⟨((-3451, 2900, -8932), (8932,
    -1925, -4076), (-2900,
    -9380, -1925)), 1, 3, 22, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0160 : BasePool := (.node gPool8p59_pool59_part_0158
    gPool8p59_pool59_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0161 : BasePool := (.leaf ⟨((-9331, -1508, -3280), (2020,
    -9715, -1280),
    (-2992, -1856, 9365)), 3, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0162 : BasePool := (.leaf ⟨((-1861, 5452, 8180), (-5020,
    -7685, 3980), (8452,
    -3364, 4165)), 3, 1, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0163 : BasePool := (.node gPool8p59_pool59_part_0161
    gPool8p59_pool59_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0164 : BasePool := (.node gPool8p59_pool59_part_0160
    gPool8p59_pool59_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0165 : BasePool := (.leaf ⟨((4019, 2992, 8660), (-9040,
    -245, 4280),
    (1492, -9544, 2605)), 3, 1, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0166 : BasePool := (.leaf ⟨((-4085, -7720, -4880),
    (-2264,
    6035, -7652),
    (8848, -2020, -4211)), 3, 2, 6, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0167 : BasePool := (.node gPool8p59_pool59_part_0165
    gPool8p59_pool59_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0168 : BasePool := (.leaf ⟨((3973, -2740, 8764), (580,
    9605,
    2740),
    (-9164, -580, 3973)), 3, 2, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0169 : BasePool := (.leaf ⟨((1805, 9820, -640), (-8284,
    1165, -5488),
    (-5312, 1520, 8341)), 3, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0170 : BasePool := (.node gPool8p59_pool59_part_0168
    gPool8p59_pool59_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0171 : BasePool := (.node gPool8p59_pool59_part_0167
    gPool8p59_pool59_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0172 : BasePool := (.node gPool8p59_pool59_part_0164
    gPool8p59_pool59_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0173 : BasePool := (.leaf ⟨((2285, -8120, 5380),
    (8744, -725, -4808), (4292, 5800, 6931)), 4, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0174 : BasePool := (.leaf ⟨((-301, -3500, -9368), (8468,
    -5075, 1624), (-5320, -7880, 3115)), 4, 2, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0175 : BasePool := (.node gPool8p59_pool59_part_0173
    gPool8p59_pool59_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0176 : BasePool := (.leaf ⟨((1595, 580, -9860),
    (-6740, -7237, -1516), (-7220, 6884, -763)), 4, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0177 : BasePool := (.leaf ⟨((-9715, -2204, 928),
    (580, 1595, 9860), (-2320, 9628, -1421)), 4, 5, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0178 : BasePool := (.node gPool8p59_pool59_part_0176
    gPool8p59_pool59_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0179 : BasePool := (.node gPool8p59_pool59_part_0175
    gPool8p59_pool59_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0180 : BasePool := (.leaf ⟨((8555, 1760,
    4880), (-4640, 6805, 5680), (-2320, -7120, 6635)), 1, 0, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0181 : BasePool := (.leaf ⟨((-5365, -3016,
    -7888), (8120, 725, -5800), (2320, -9512, 2059)), 1, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0182 : BasePool := (.node gPool8p59_pool59_part_0180
    gPool8p59_pool59_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0183 : BasePool := (.leaf ⟨((-3465, 6930,
    -6330), (8298, 5415, 1386), (4386, -4770, -7623)), 0, 3, 22, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0184 : BasePool := (.leaf ⟨((5683, 3520, 7444),
    (-1760, 9355, -3080), (-8044, 440, 5933)), 1, 2, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0185 : BasePool := (.node gPool8p59_pool59_part_0183
    gPool8p59_pool59_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0186 : BasePool := (.node gPool8p59_pool59_part_0182
    gPool8p59_pool59_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0187 : BasePool := (.node gPool8p59_pool59_part_0179
    gPool8p59_pool59_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0188 : BasePool := (.node gPool8p59_pool59_part_0172
    gPool8p59_pool59_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0189 : BasePool := (.node gPool8p59_pool59_part_0157
    gPool8p59_pool59_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0190 : BasePool := (.leaf ⟨((8173, 280, 5764), (-1240,
    9845,
    1280), (-5636, -1760, 8077)), 1, 2, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0191 : BasePool := (.leaf ⟨((-7435, 1520, -6520), (-6416,
    1165, 7588), (1912, 9820, 109)), 1, 3, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0192 : BasePool := (.node gPool8p59_pool59_part_0190
    gPool8p59_pool59_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0193 : BasePool := (.leaf ⟨((4211, 7652, 4880), (2020,
    -6035, 7720), (8848, -2264, -4085)), 1, 4, 23, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0194 : BasePool := (.leaf ⟨((7085, -6920, -1420), (1928,
    3829, -9040), (6796, 6128, 4045)), 3, 1, 2, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0195 : BasePool := (.node gPool8p59_pool59_part_0193
    gPool8p59_pool59_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0196 : BasePool := (.node gPool8p59_pool59_part_0192
    gPool8p59_pool59_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0197 : BasePool := (.leaf ⟨((5365, 7280, -4280), (-5104,
    6835, 5228), (6728, -620, 7379)), 3, 2, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0198 : BasePool := (.leaf ⟨((8645, 2980, -4060), (-2324,
    -4795, -8468), (-4468, 8260, -3451)), 3, 3, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0199 : BasePool := (.node gPool8p59_pool59_part_0197
    gPool8p59_pool59_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0200 : BasePool := (.leaf ⟨((-395, -1240, 9920), (1240,
    9845, 1280), (-9920, 1280, -235)), 4, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0201 : BasePool := (.leaf ⟨((4805, -7780, -4060), (-2020,
    -5485, 8120), (-8540, -3080, -4205)), 1, 0, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0202 : BasePool := (.node gPool8p59_pool59_part_0200
    gPool8p59_pool59_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0203 : BasePool := (.node gPool8p59_pool59_part_0199
    gPool8p59_pool59_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0204 : BasePool := (.node gPool8p59_pool59_part_0196
    gPool8p59_pool59_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0205 : BasePool := (.leaf ⟨((9325, -200, -3620), (1880,
    -8275, 5300), (-3100, -5620,
    -7675)), 1, 0, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0206 : BasePool := (.leaf ⟨((8439, -1350, 5202), (-2610,
    -9495, 1770), (4698, -2850,
    -8361)), 0, 2, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0207 : BasePool := (.node gPool8p59_pool59_part_0205
    gPool8p59_pool59_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0208 : BasePool := (.leaf ⟨((855, 1770, -9810), (-9330,
    3609, -162), (3510, 9162,
    1959)), 0, 6, 21, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0209 : BasePool := (.leaf ⟨((-2197, -8320, -5104), (3520,
    -5555, 7540), (-9104, -140,
    4147)), 1, 3, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0210 : BasePool := (.node gPool8p59_pool59_part_0208
    gPool8p59_pool59_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0211 : BasePool := (.node gPool8p59_pool59_part_0207
    gPool8p59_pool59_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0212 : BasePool := (.leaf ⟨((-9877, 1136, -1120), (1136,
    77,
    -9940), (-1120,
    -9940, -205)), 1, 4, 6, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0213 : BasePool := (.leaf ⟨((-3763, 4480, 8116), (8000,
    5995, 400), (-4684, 6640,
    -5837)), 4, 2, 19, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0214 : BasePool := (.node gPool8p59_pool59_part_0212
    gPool8p59_pool59_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0215 : BasePool := (.leaf ⟨((83, 7480, -6644), (-4840,
    5845,
    6520), (8756, 3160,
    3667)), 4, 3, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0216 : BasePool := (.leaf ⟨((-9541, -2660, -1412), (812,
    2245, -9716), (2900, -9380,
    -1925)), 4, 3, 19, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0217 : BasePool := (.node gPool8p59_pool59_part_0215
    gPool8p59_pool59_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0218 : BasePool := (.node gPool8p59_pool59_part_0214
    gPool8p59_pool59_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0219 : BasePool := (.node gPool8p59_pool59_part_0211
    gPool8p59_pool59_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0220 : BasePool := (.node gPool8p59_pool59_part_0204
    gPool8p59_pool59_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0221 : BasePool := (.leaf ⟨((-5435, 1652, -8236), (8380,
    389, -5452), (-580, -9860, -1595)), 4, 6, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0222 : BasePool := (.leaf ⟨((3335, 230, 9430), (-6670,
    -7015,
    2530), (6670, -7130, -2185)), 2, 0, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0223 : BasePool := (.node gPool8p59_pool59_part_0221
    gPool8p59_pool59_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0224 : BasePool := (.leaf ⟨((7245, -6624, -1932), (5520,
    7245, -4140), (4140, 1932, 8901)), 0, 5, 0, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0225 : BasePool := (.leaf ⟨((713, 1334, 9890), (9430,
    -3335,
    -230), (3266, 9338, -1495)), 1, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0226 : BasePool := (.node gPool8p59_pool59_part_0224
    gPool8p59_pool59_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0227 : BasePool := (.node gPool8p59_pool59_part_0223
    gPool8p59_pool59_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0228 : BasePool := (.leaf ⟨((-3335, -5474, -7682),
    (6670, 4393, -6026), (6670, -7130, 2185)), 1, 5, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0229 : BasePool := (.leaf ⟨((8855, 2530, -3910), (4462,
    -7015, 5566), (-1334, -6670, -7337)), 3, 2, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0230 : BasePool := (.node gPool8p59_pool59_part_0228
    gPool8p59_pool59_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0231 : BasePool := (.leaf ⟨((1595, 8236, 5452),
    (-6380, 5075, -5800), (-7540, -2552, 6061)), 4, 6, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0232 : BasePool := (.leaf ⟨((8441, -4738, -2530),
    (4462, 8809, -1610), (2990, 230, 9545)), 1, 4, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0233 : BasePool := (.node gPool8p59_pool59_part_0231
    gPool8p59_pool59_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0234 : BasePool := (.node gPool8p59_pool59_part_0230
    gPool8p59_pool59_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0235 : BasePool := (.node gPool8p59_pool59_part_0227
    gPool8p59_pool59_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0236 : BasePool := (.leaf ⟨((-4085, -5720, -7120),
    (-7720,
    -2005, 6040), (-4880, 7960, -3595)), 2, 0, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0237 : BasePool := (.leaf ⟨((4045, -8980, -1760), (1420,
    -1285, 9820), (-9040, -4220, 755)), 3, 0, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0238 : BasePool := (.node gPool8p59_pool59_part_0236
    gPool8p59_pool59_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0239 : BasePool := (.leaf ⟨((-395, 1240, -9920), (-1240,
    9845, 1280), (9920, 1280, -235)), 1, 0, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0240 : BasePool := (.leaf ⟨((8315, 2780, -4820), (5380,
    -1805, 8240), (1420, -9440, -2995)), 2, 0, 21, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0241 : BasePool := (.node gPool8p59_pool59_part_0239
    gPool8p59_pool59_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0242 : BasePool := (.node gPool8p59_pool59_part_0238
    gPool8p59_pool59_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0243 : BasePool := (.leaf ⟨((4595, -2960, 8380), (-4640,
    -8845, -580), (7580, -3620, -5435)), 4, 0, 3,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0244 : BasePool := (.leaf ⟨((-4165, -3980, -8180),
    (-8780,
    -595, 4760), (-2380, 9160, -3245)), 4, 0, 14,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0245 : BasePool := (.node gPool8p59_pool59_part_0243
    gPool8p59_pool59_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0246 : BasePool := (.leaf ⟨((-5555, 7540, 3520), (6740,
    1595, 7220), (4880, 6380, -5965)), 1, 0, 1,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0247 : BasePool := (.leaf ⟨((3445, 2080, -9160), (8480,
    -4885, 2080), (-4040, -8480, -3445)), 2, 0, 4,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0248 : BasePool := (.node gPool8p59_pool59_part_0246
    gPool8p59_pool59_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0249 : BasePool := (.node gPool8p59_pool59_part_0245
    gPool8p59_pool59_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0250 : BasePool := (.node gPool8p59_pool59_part_0242
    gPool8p59_pool59_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0251 : BasePool := (.node gPool8p59_pool59_part_0235
    gPool8p59_pool59_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0252 : BasePool := (.node gPool8p59_pool59_part_0220
    gPool8p59_pool59_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0253 : BasePool := (.node gPool8p59_pool59_part_0189
    gPool8p59_pool59_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0254 : BasePool := (.node gPool8p59_pool59_part_0126
    gPool8p59_pool59_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0255 : BasePool := (.leaf ⟨((-7085, 1420, 6920),
    (5620, -4805, 6740), (4280, 8660, 2605)), 2, 0, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0256 : BasePool := (.leaf ⟨((-8275, 200, 5620), (1880,
    -9325, 3100), (5300, 3620, 7675)), 2, 0, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0257 : BasePool := (.node gPool8p59_pool59_part_0255
    gPool8p59_pool59_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0258 : BasePool := (.leaf ⟨((-8645, 2180, 4540),
    (-2980, -9485, -1120), (4060, -2320, 8845)), 3, 0, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0259 : BasePool := (.leaf ⟨((4805, 7780, 4060), (2020,
    -5485, 8120), (8540, -3080, -4205)), 4, 0, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0260 : BasePool := (.node gPool8p59_pool59_part_0258
    gPool8p59_pool59_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0261 : BasePool := (.node gPool8p59_pool59_part_0257
    gPool8p59_pool59_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0262 : BasePool := (.leaf ⟨((-5555, -7540,
    -3520), (-6740, 1595, 7220), (-4880, 6380, -5965)), 4, 0, 8, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0263 : BasePool := (.leaf ⟨((-8005, -1100,
    -5900), (5900, -3245, -7400), (-1100, -9400, 3245)), 4, 0, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0264 : BasePool := (.node gPool8p59_pool59_part_0262
    gPool8p59_pool59_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0265 : BasePool := (.leaf ⟨((4617,
    8406, 2850), (7470, -5415, 3870), (4794, 342, -8775)), 0, 1, 5, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0266 : BasePool := (.leaf ⟨((8841, -3762,
    -2790), (4662, 7641, 4470), (450, -5250, 8505)), 0, 1, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0267 : BasePool := (.node gPool8p59_pool59_part_0265
    gPool8p59_pool59_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0268 : BasePool := (.node gPool8p59_pool59_part_0264
    gPool8p59_pool59_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0269 : BasePool := (.node gPool8p59_pool59_part_0261
    gPool8p59_pool59_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0270 : BasePool := (.leaf ⟨((-903, 1530, 9846), (9954,
    585,
    822), (-450, 9870, -1575)), 0, 2, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0271 : BasePool := (.leaf ⟨((1929,
    4950, -8478), (-8910, -2745, -3630), (-4122, 8250, 3879)), 0, 2, 6, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0272 : BasePool := (.node gPool8p59_pool59_part_0270
    gPool8p59_pool59_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0273 : BasePool := (.leaf ⟨((-7113, -2610, -6534),
    (-6966,
    1305, 7062), (-990, 9570, -2745)), 0, 2, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0274 : BasePool := (.leaf ⟨((-8679, 4950, -522), (-990,
    -2745, -9570), (-4878, -8250, 2871)), 0, 2, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0275 : BasePool := (.node gPool8p59_pool59_part_0273
    gPool8p59_pool59_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0276 : BasePool := (.node gPool8p59_pool59_part_0272
    gPool8p59_pool59_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0277 : BasePool := (.leaf ⟨((2985, 3870, 8730), (1098,
    -9225, 3714), (9486, -150, -3177)), 0, 2, 23, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0278 : BasePool := (.leaf ⟨((-7929, 1470, 5922), (-6090,
    -1305, -7830), (-378, -9810, 1929)), 0, 3, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0279 : BasePool := (.node gPool8p59_pool59_part_0277
    gPool8p59_pool59_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0280 : BasePool := (.leaf ⟨((-1065, 4770, -8730), (-9738,
    -2295, -66), (-2034, 8490, 4887)), 0, 3, 19,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0281 : BasePool := (.leaf ⟨((-9, 6090, -7938), (9870,
    1305,
    990), (1638, -7830, -6009)), 0, 3, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0282 : BasePool := (.node gPool8p59_pool59_part_0280
    gPool8p59_pool59_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0283 : BasePool := (.node gPool8p59_pool59_part_0279
    gPool8p59_pool59_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0284 : BasePool := (.node gPool8p59_pool59_part_0276
    gPool8p59_pool59_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0285 : BasePool := (.node gPool8p59_pool59_part_0269
    gPool8p59_pool59_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0286 : BasePool := (.leaf ⟨((-8845, 2780, 3760), (-580,
    -8635, 5020), (4640, 4220,
    7795)), 2, 0, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0287 : BasePool := (.leaf ⟨((8435, -80, -5380), (4480,
    5645,
    6940), (2980, -8260, 4795)),
    3, 0, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0288 : BasePool := (.node gPool8p59_pool59_part_0286
    gPool8p59_pool59_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0289 : BasePool := (.leaf ⟨((-5165, -4180, -7480),
    (-4180,
    -6395, 6460), (-7480, 6460,
    1555)), 4, 0, 16, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0290 : BasePool := (.leaf ⟨((-2605, -2540, -9320),
    (-7340,
    -5755, 3620), (-6280, 7780,
    -365)), 4, 0, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0291 : BasePool := (.node gPool8p59_pool59_part_0289
    gPool8p59_pool59_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0292 : BasePool := (.node gPool8p59_pool59_part_0288
    gPool8p59_pool59_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0293 : BasePool := (.leaf ⟨((-5415, -4770, 6930), (1386,
    7623, 6330),
    (-8298, 4386, -3465)), 0, 1, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0294 : BasePool := (.leaf ⟨((-441, -9270, -3738), (4050,
    3255, -8550),
    (9138, -1890, 3609)), 0, 2, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0295 : BasePool := (.node gPool8p59_pool59_part_0293
    gPool8p59_pool59_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0296 : BasePool := (.leaf ⟨((-1065, -4770, 8730), (9738,
    -2295, -66),
    (2034, 8490, 4887)), 0, 2, 22, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0297 : BasePool := (.leaf ⟨((-8793, -4470, 1674), (2526,
    -7335, -6318),
    (4050, -5130, 7575)), 0, 3, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0298 : BasePool := (.node gPool8p59_pool59_part_0296
    gPool8p59_pool59_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0299 : BasePool := (.node gPool8p59_pool59_part_0295
    gPool8p59_pool59_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0300 : BasePool := (.node gPool8p59_pool59_part_0292
    gPool8p59_pool59_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0301 : BasePool := (.leaf ⟨((7335, -1530, -6630),
    (-5202, -7545, -4014), (-4386, 6390, -6327)), 0, 3, 20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0302 : BasePool := (.leaf ⟨((4455, 2010, 8730),
    (-930, 9801, -1782), (-8910, -18, 4551)), 0, 5, 5, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0303 : BasePool := (.node gPool8p59_pool59_part_0301
    gPool8p59_pool59_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0304 : BasePool := (.leaf ⟨((-4455, -1602, 8814),
    (-8730, 2985, -3870), (-2010, -9414, -2727)), 0, 5, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0305 : BasePool := (.leaf ⟨((2295, 3930, -8910),
    (-5790, 7911, 1998), (7830, 4698, 4089)), 0, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0306 : BasePool := (.node gPool8p59_pool59_part_0304
    gPool8p59_pool59_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0307 : BasePool := (.node gPool8p59_pool59_part_0303
    gPool8p59_pool59_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0308 : BasePool := (.leaf ⟨((-7545,
    -4194, 5058), (-90, 7767, 6306), (-6570, 4710, -5895)), 0, 5, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0309 : BasePool := (.leaf ⟨((-2295, -4770,
    -8490), (2790, -8679, 4122), (-9330, -1422, 3321)), 0, 6, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0310 : BasePool := (.node gPool8p59_pool59_part_0308
    gPool8p59_pool59_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0311 : BasePool := (.leaf ⟨((-5075,
    8620, -200), (2900, 1925, 9380), (8120, 4700, -3475)), 1, 0, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0312 : BasePool := (.leaf ⟨((755, 1060,
    -9920), (-9860, 1595, -580), (1520, 9820, 1165)), 4, 0, 9, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0313 : BasePool := (.node gPool8p59_pool59_part_0311
    gPool8p59_pool59_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0314 : BasePool := (.node gPool8p59_pool59_part_0310
    gPool8p59_pool59_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0315 : BasePool := (.node gPool8p59_pool59_part_0307
    gPool8p59_pool59_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0316 : BasePool := (.node gPool8p59_pool59_part_0300
    gPool8p59_pool59_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0317 : BasePool := (.node gPool8p59_pool59_part_0285
    gPool8p59_pool59_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0318 : BasePool := (.leaf ⟨((-8793, 2526, 4050), (-4470,
    -7335, -5130), (1674, -6318, 7575)), 0, 1,
    3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0319 : BasePool := (.leaf ⟨((8247, 1530, -5454), (-2754,
    -7335, -6222), (-4950, 6630, -5625)), 0, 2, 1,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0320 : BasePool := (.node gPool8p59_pool59_part_0318
    gPool8p59_pool59_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0321 : BasePool := (.leaf ⟨((-2871, 4470, -8478), (9570,
    855, -2790), (-522, -8910, -4521)), 0, 2,
    5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0322 : BasePool := (.leaf ⟨((-873, -1386, -9870), (-1890,
    -9705, 1530), (-9786, 1998, 585)), 0, 4, 21,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0323 : BasePool := (.node gPool8p59_pool59_part_0321
    gPool8p59_pool59_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0324 : BasePool := (.node gPool8p59_pool59_part_0320
    gPool8p59_pool59_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0325 : BasePool := (.leaf ⟨((-1165, -8480, -5180),
    (-3280,
    -4595, 8260), (-9380, 2660,
    -2245)), 4, 0, 22, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0326 : BasePool := (.leaf ⟨((-2871, 9222, 2610), (6978,
    3879, -6030), (-6570, 90,
    -7545)), 0, 1, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0327 : BasePool := (.node gPool8p59_pool59_part_0325
    gPool8p59_pool59_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0328 : BasePool := (.leaf ⟨((-7623, 6330, 1386), (-4386,
    -3465, -8298), (-4770,
    -6930, 5415)), 0, 2, 15, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0329 : BasePool := (.leaf ⟨((2871, -6978, -6570), (-9222,
    -3879, 90), (-2610, 6030,
    -7545)), 0, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0330 : BasePool := (.node gPool8p59_pool59_part_0328
    gPool8p59_pool59_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0331 : BasePool := (.node gPool8p59_pool59_part_0327
    gPool8p59_pool59_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0332 : BasePool := (.node gPool8p59_pool59_part_0324
    gPool8p59_pool59_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0333 : BasePool := (.leaf ⟨((-7675, 5300, 3620), (5852,
    3461,
    7340), (2636, 7748, -5755)), 1, 1, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0334 : BasePool := (.leaf ⟨((4915, -4880, -7220), (-6128,
    -7829, 1120),
    (-6196, 3872, -6835)), 1, 1, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0335 : BasePool := (.node gPool8p59_pool59_part_0333
    gPool8p59_pool59_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0336 : BasePool := (.leaf ⟨((-8909, -812, 4480), (3500,
    5075, 7880),
    (-2912, 8584, -4235)), 1, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0337 : BasePool := (.leaf ⟨((-7379, -5972, 3160), (-1940,
    6355, 7480),
    (-6472, 4904, -5845)), 1, 1, 5, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0338 : BasePool := (.node gPool8p59_pool59_part_0336
    gPool8p59_pool59_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0339 : BasePool := (.node gPool8p59_pool59_part_0335
    gPool8p59_pool59_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0340 : BasePool := (.leaf ⟨((5203, -5096, -6860), (5096,
    -4597, 7280), (-6860, -7280, 205)), 1, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0341 : BasePool := (.leaf ⟨((883, -956, -9920), (-8644,
    4883,
    -1240), (4960, 8680, -395)), 1, 1, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0342 : BasePool := (.node gPool8p59_pool59_part_0340
    gPool8p59_pool59_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0343 : BasePool := (.leaf ⟨((3725, -8380, -4000), (8644,
    1555, 4792), (-3392, -5240, 7819)), 1, 2, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0344 : BasePool := (.leaf ⟨((3917, 8000, 4556), (4960,
    -6005,
    6280), (7756, -200, -6317)), 1, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0345 : BasePool := (.node gPool8p59_pool59_part_0343
    gPool8p59_pool59_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0346 : BasePool := (.node gPool8p59_pool59_part_0342
    gPool8p59_pool59_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0347 : BasePool := (.node gPool8p59_pool59_part_0339
    gPool8p59_pool59_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0348 : BasePool := (.node gPool8p59_pool59_part_0332
    gPool8p59_pool59_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0349 : BasePool := (.leaf ⟨((-3781,
    -3700, 8492), (892, -9275, -3644), (9220, -620, 3835)), 1, 2, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0350 : BasePool := (.leaf ⟨((109, 9820,
    1912), (-7588, -1165, 6416), (6520, -1520, 7435)), 1, 2, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0351 : BasePool := (.node gPool8p59_pool59_part_0349
    gPool8p59_pool59_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0352 : BasePool := (.leaf ⟨((2299,
    -9020, -3668), (9332, 965, 3476), (-2780, -4220, 8635)), 1, 2, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0353 : BasePool := (.leaf ⟨((2363, 2780,
    -9316), (340, -9605, -2780), (-9716, 340, -2363)), 1, 2, 12, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0354 : BasePool := (.node gPool8p59_pool59_part_0352
    gPool8p59_pool59_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0355 : BasePool := (.node gPool8p59_pool59_part_0351
    gPool8p59_pool59_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0356 : BasePool := (.leaf ⟨((-3949, -5800, -7132), (8968,
    -725, -4376), (2020, -8120, 5485)), 1, 2, 20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0357 : BasePool := (.leaf ⟨((-5299, 560, 8468), (-3568,
    -9205, -1624), (7700, -3880, 5075)), 1, 2, 21, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0358 : BasePool := (.node gPool8p59_pool59_part_0356
    gPool8p59_pool59_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0359 : BasePool := (.leaf ⟨((5203, -6860, -5096), (6860,
    -205, 7280), (-5096, -7280, 4597)), 1, 2, 23, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0360 : BasePool := (.leaf ⟨((5837, -7120, -3916), (7120,
    6805, -1760), (3916, -1760, 9037)), 1, 3, 4, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0361 : BasePool := (.node gPool8p59_pool59_part_0359
    gPool8p59_pool59_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0362 : BasePool := (.node gPool8p59_pool59_part_0358
    gPool8p59_pool59_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0363 : BasePool := (.node gPool8p59_pool59_part_0355
    gPool8p59_pool59_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0364 : BasePool := (.leaf ⟨((-7979, 5800, 1672), (1928,
    5075, -8404), (-5720, -6380,
    -5165)), 1, 3, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0365 : BasePool := (.leaf ⟨((-325, 6380, 7700), (484,
    -7685,
    6388), (9988, 580, -59)), 1,
    3, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0366 : BasePool := (.node gPool8p59_pool59_part_0364
    gPool8p59_pool59_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0367 : BasePool := (.leaf ⟨((9365, 80, -3520), (2864,
    5645,
    7748), (2048, -8260, 5261)), 1, 3,
    7, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0368 : BasePool := (.leaf ⟨((-9005, 4180, 1240), (-3476,
    -5165, -7832), (-2632, -7480, 6101)), 1, 3, 12,
    12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0369 : BasePool := (.node gPool8p59_pool59_part_0367
    gPool8p59_pool59_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0370 : BasePool := (.node gPool8p59_pool59_part_0366
    gPool8p59_pool59_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0371 : BasePool := (.leaf ⟨((4403, 4940, -7504), (8780,
    -595, 4760), (1904, -8680, -4597)),
    1, 3, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0372 : BasePool := (.leaf ⟨((-4883, 8680, -956), (1240,
    -395, -9920), (-8644, -4960, -883)), 1, 3,
    19, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0373 : BasePool := (.node gPool8p59_pool59_part_0371
    gPool8p59_pool59_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0374 : BasePool := (.leaf ⟨((1267, 4060, -9056), (8540,
    4205, 3080), (5056, -8120, -2933)), 1, 3,
    20, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0375 : BasePool := (.leaf ⟨((8435, -2980, -4480), (3164,
    9485, -352), (4352, -1120, 8939)), 1, 3, 20,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0376 : BasePool := (.node gPool8p59_pool59_part_0374
    gPool8p59_pool59_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0377 : BasePool := (.node gPool8p59_pool59_part_0373
    gPool8p59_pool59_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0378 : BasePool := (.node gPool8p59_pool59_part_0370
    gPool8p59_pool59_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0379 : BasePool := (.node gPool8p59_pool59_part_0363
    gPool8p59_pool59_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0380 : BasePool := (.node gPool8p59_pool59_part_0348
    gPool8p59_pool59_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0381 : BasePool := (.node gPool8p59_pool59_part_0317
    gPool8p59_pool59_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0382 : BasePool := (.leaf ⟨((9541, 1540, -2588), (-812,
    9595, 2716), (2900, -2380, 9275)), 1, 3, 20, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0383 : BasePool := (.leaf ⟨((3115, 8680, 3880), (-7096,
    -595,
    7028), (6328, -4940, 5971)), 1, 3, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0384 : BasePool := (.node gPool8p59_pool59_part_0382
    gPool8p59_pool59_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0385 : BasePool := (.leaf ⟨((8243, 1280, -5524), (4480,
    -7445,
    4960), (-3476, -6560, -6707)), 1, 3, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0386 : BasePool := (.leaf ⟨((8389, -4220, -3452), (-2548,
    -8635,
    4364), (-4820, -2780, -8315)), 1, 3, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0387 : BasePool := (.node gPool8p59_pool59_part_0385
    gPool8p59_pool59_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0388 : BasePool := (.node gPool8p59_pool59_part_0384
    gPool8p59_pool59_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0389 : BasePool := (.leaf ⟨((8275, -1880, -5300),
    (-4616, 3115, -8312), (3212, 9320, 1709)), 1, 3, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0390 : BasePool := (.leaf ⟨((8075, -5800, -1120), (5608,
    6931, 4540), (-1856, -4292, 8845)), 1, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0391 : BasePool := (.node gPool8p59_pool59_part_0389
    gPool8p59_pool59_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0392 : BasePool := (.leaf ⟨((5845, 4840, 6520), (-5128,
    8429, -1660), (-6296, -2372, 7405)), 1, 4, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0393 : BasePool := (.leaf ⟨((9677, -1036, -2320), (2036,
    8627,
    4640), (1520, -4960, 8555)), 1, 4, 11, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0394 : BasePool := (.node gPool8p59_pool59_part_0392
    gPool8p59_pool59_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0395 : BasePool := (.node gPool8p59_pool59_part_0391
    gPool8p59_pool59_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0396 : BasePool := (.node gPool8p59_pool59_part_0388
    gPool8p59_pool59_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0397 : BasePool := (.leaf ⟨((4795, 6940,
    5380), (2572, -6971, 6700), (8396, -1828, -5125)), 1, 4, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0398 : BasePool := (.leaf ⟨((-2957, -7424,
    -6020), (8576, -4843, 1760), (-4220, -4640, 7795)), 1, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0399 : BasePool := (.node gPool8p59_pool59_part_0397
    gPool8p59_pool59_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0400 : BasePool := (.leaf ⟨((8845, -32,
    -4676), (4640, 1301, 8768), (580, -9920, 1165)), 1, 5, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0401 : BasePool := (.leaf ⟨((245, 5840, 8120),
    (-2000, 7987, -5684), (-9800, -1484, 1363)), 1, 5, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0402 : BasePool := (.node gPool8p59_pool59_part_0400
    gPool8p59_pool59_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0403 : BasePool := (.node gPool8p59_pool59_part_0399
    gPool8p59_pool59_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0404 : BasePool := (.leaf ⟨((-3245,
    -5900, -7400), (6860, 3923, -6136), (6520, -7064, 2773)), 1, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0405 : BasePool := (.leaf ⟨((-9485, -548,
    3136), (2980, 1939, 9352), (-1120, 9800, -1675)), 1, 5, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0406 : BasePool := (.node gPool8p59_pool59_part_0404
    gPool8p59_pool59_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0407 : BasePool := (.leaf ⟨((6035, 2264,
    7652), (7720, -4085, -4880), (2020, 8848, -4211)), 1, 5, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0408 : BasePool := (.leaf ⟨((595, -2312,
    -9716), (-4760, 8491, -2312), (8780, 4760, -595)), 1, 5, 11, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0409 : BasePool := (.node gPool8p59_pool59_part_0407
    gPool8p59_pool59_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0410 : BasePool := (.node gPool8p59_pool59_part_0406
    gPool8p59_pool59_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0411 : BasePool := (.node gPool8p59_pool59_part_0403
    gPool8p59_pool59_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0412 : BasePool := (.node gPool8p59_pool59_part_0396
    gPool8p59_pool59_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0413 : BasePool := (.leaf ⟨((4085, -304, 9128), (-4880,
    -8525, 1900), (7720, -5228, -3629)), 1, 5, 22,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0414 : BasePool := (.leaf ⟨((7675, -5852, -2636), (-5300,
    -3461, -7748), (3620, 7340, -5755)), 1, 5, 23,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0415 : BasePool := (.node gPool8p59_pool59_part_0413
    gPool8p59_pool59_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0416 : BasePool := (.leaf ⟨((-3955, 836, 9152), (-9020,
    1555, -4040), (-1760, -9848, 139)), 1, 6, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0417 : BasePool := (.leaf ⟨((5755, 1420, -8060), (4700,
    7493, 4676), (6700, -6476, 3643)), 1, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0418 : BasePool := (.node gPool8p59_pool59_part_0416
    gPool8p59_pool59_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0419 : BasePool := (.node gPool8p59_pool59_part_0415
    gPool8p59_pool59_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0420 : BasePool := (.leaf ⟨((-1805, -3440, 9220), (-8240,
    5653, 496), (-5380, -7504, -3853)), 1, 6,
    7, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0421 : BasePool := (.leaf ⟨((-2995, -2320, 9260), (-6800,
    -6293, -3776), (6700, -7424, 307)), 1, 6, 11,
    3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0422 : BasePool := (.node gPool8p59_pool59_part_0420
    gPool8p59_pool59_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0423 : BasePool := (.leaf ⟨((-7315, -3868, 5624), (2020,
    -9101, -3632), (6520, -1520, 7435)), 1, 6,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0424 : BasePool := (.leaf ⟨((8275, 3532, -4376), (5300,
    -7501, 3968), (-1880, -5600, -8075)), 1, 6, 19,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0425 : BasePool := (.node gPool8p59_pool59_part_0423
    gPool8p59_pool59_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0426 : BasePool := (.node gPool8p59_pool59_part_0422
    gPool8p59_pool59_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0427 : BasePool := (.node gPool8p59_pool59_part_0419
    gPool8p59_pool59_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0428 : BasePool := (.leaf ⟨((-3115, -2104, 9272), (9320,
    -2605, 2540), (1880, 9428,
    2771)), 1, 6, 23, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0429 : BasePool := (.leaf ⟨((469, -3608, 9320), (200,
    -9325,
    -3620), (9992, 356, -365)),
    2, 1, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0430 : BasePool := (.node gPool8p59_pool59_part_0428
    gPool8p59_pool59_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0431 : BasePool := (.leaf ⟨((1067, 2456, 9640), (8456,
    4883,
    -2180), (-5240, 8380, -1555)),
    2, 1, 5, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0432 : BasePool := (.leaf ⟨((-3853, -7504, 5380), (-496,
    -5653, -8240), (9220, -3440, 1805)), 2, 1,
    12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0433 : BasePool := (.node gPool8p59_pool59_part_0431
    gPool8p59_pool59_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0434 : BasePool := (.node gPool8p59_pool59_part_0430
    gPool8p59_pool59_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0435 : BasePool := (.leaf ⟨((4027, 1036, -9100), (-8764,
    3323, -3500), (2660, 9380,
    2245)), 2, 1, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0436 : BasePool := (.leaf ⟨((7085, -5620, -4280), (-6388,
    -2509, -7280), (3016, 7888,
    -5365)), 2, 1, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0437 : BasePool := (.node gPool8p59_pool59_part_0435
    gPool8p59_pool59_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0438 : BasePool := (.leaf ⟨((6451, -4532, -6160), (-1100,
    -8525, 5120), (-7568,
    -2624, -5995)), 2, 1, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0439 : BasePool := (.leaf ⟨((83, 6644, 7480), (8756,
    -3667,
    3160), (4840, 6520,
    -5845)), 2, 1, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0440 : BasePool := (.node gPool8p59_pool59_part_0438
    gPool8p59_pool59_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0441 : BasePool := (.node gPool8p59_pool59_part_0437
    gPool8p59_pool59_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0442 : BasePool := (.node gPool8p59_pool59_part_0434
    gPool8p59_pool59_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0443 : BasePool := (.node gPool8p59_pool59_part_0427
    gPool8p59_pool59_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0444 : BasePool := (.node gPool8p59_pool59_part_0412
    gPool8p59_pool59_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0445 : BasePool := (.leaf ⟨((1397, -4360, 8896),
    (7480, 6355, 1940), (-6496, 6380, 4147)), 2, 2, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0446 : BasePool := (.leaf ⟨((-9395, -20, 3440), (1516,
    -9005, 4088), (3088, 4360, 8459)), 2, 2, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0447 : BasePool := (.node gPool8p59_pool59_part_0445
    gPool8p59_pool59_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0448 : BasePool := (.leaf ⟨((-2555, 6820, 6860), (6356,
    -4165, 6508), (7292, 6020, -3269)), 2, 2, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0449 : BasePool := (.leaf ⟨((-3667, -3160, -8756),
    (-6520,
    -5845, 4840), (-6644, 7480, 83)), 2, 2, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0450 : BasePool := (.node gPool8p59_pool59_part_0448
    gPool8p59_pool59_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0451 : BasePool := (.node gPool8p59_pool59_part_0447
    gPool8p59_pool59_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0452 : BasePool := (.leaf ⟨((2765, 4820, 8320),
    (-8404, -2995, 4528), (4672, -8240, 3221)), 2, 2, 22, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0453 : BasePool := (.leaf ⟨((-6131, -1760, -7708),
    (-1408, -9355, 3256), (-7780, 3080, 5485)), 2, 2, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0454 : BasePool := (.node gPool8p59_pool59_part_0452
    gPool8p59_pool59_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0455 : BasePool := (.leaf ⟨((-5299, 560,
    -8468), (-3568, -9205, 1624), (-7700, 3880, 5075)), 2, 3, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0456 : BasePool := (.leaf ⟨((1747, 7960, 5804),
    (-9800, 2005, 200), (-1004, -5720, 8147)), 2, 3, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0457 : BasePool := (.node gPool8p59_pool59_part_0455
    gPool8p59_pool59_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0458 : BasePool := (.node gPool8p59_pool59_part_0454
    gPool8p59_pool59_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0459 : BasePool := (.node gPool8p59_pool59_part_0451
    gPool8p59_pool59_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0460 : BasePool := (.leaf ⟨((-6035, 7480, 2780), (3016,
    5365, -7888), (-7388, -3920, -5491)), 2, 3, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0461 : BasePool := (.leaf ⟨((-2677, 6560, -7064), (4480,
    -5645, -6940), (-8536, -5020, -1427)), 2, 3, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0462 : BasePool := (.node gPool8p59_pool59_part_0460
    gPool8p59_pool59_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0463 : BasePool := (.leaf ⟨((965, 4220, -9020), (-3476,
    8635, 3668), (9332, 2780, 2299)), 2, 3, 12, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0464 : BasePool := (.leaf ⟨((8693, -3760, -3224), (2320,
    8845, -4060), (4376, 2780, 8557)), 2, 3, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0465 : BasePool := (.node gPool8p59_pool59_part_0463
    gPool8p59_pool59_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0466 : BasePool := (.node gPool8p59_pool59_part_0462
    gPool8p59_pool59_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0467 : BasePool := (.leaf ⟨((629, 6560, 7528), (8128,
    4045,
    -4204), (-5800, 6380, -5075)), 2, 3, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0468 : BasePool := (.leaf ⟨((1525, -4880, 8600), (8144,
    5555, 1708), (-5608, 6740, 4819)), 2, 3, 20, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0469 : BasePool := (.node gPool8p59_pool59_part_0467
    gPool8p59_pool59_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0470 : BasePool := (.leaf ⟨((4421, 5972, 6700), (2660,
    -8005, 5380), (8572, -596, -5125)), 2, 4, 2, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0471 : BasePool := (.leaf ⟨((-1477, -4564, -8780),
    (-9436,
    3323, -140), (2980, 8260, -4795)), 2, 4, 5, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0472 : BasePool := (.node gPool8p59_pool59_part_0470
    gPool8p59_pool59_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0473 : BasePool := (.node gPool8p59_pool59_part_0469
    gPool8p59_pool59_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0474 : BasePool := (.node gPool8p59_pool59_part_0466
    gPool8p59_pool59_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0475 : BasePool := (.node gPool8p59_pool59_part_0459
    gPool8p59_pool59_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0476 : BasePool := (.leaf ⟨((3733, -6944, -6160), (6944,
    -2317, 6820), (-6160, -6820,
    3955)), 2, 4, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0477 : BasePool := (.leaf ⟨((389, -5452, 8380), (-9860,
    -1595, -580), (1652, -8236,
    -5435)), 2, 4, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0478 : BasePool := (.node gPool8p59_pool59_part_0476
    gPool8p59_pool59_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0479 : BasePool := (.leaf ⟨((1669, -8492, -5020), (-9860,
    -1595, -580), (-308,
    5044, -8635)), 2, 4, 14, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0480 : BasePool := (.leaf ⟨((5459, 3788, 7480), (1100,
    8525,
    -5120), (-8312, 3616,
    4235)), 2, 4, 19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0481 : BasePool := (.node gPool8p59_pool59_part_0479
    gPool8p59_pool59_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0482 : BasePool := (.node gPool8p59_pool59_part_0478
    gPool8p59_pool59_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0483 : BasePool := (.leaf ⟨((-811, 5048, -8600), (-9640,
    -2605, -620),
    (-2552, 8236, 5075)), 2, 4, 19, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0484 : BasePool := (.leaf ⟨((-1555, -9220, -3560), (9020,
    -2797, 3304),
    (-4040, -2696, 8747)), 2, 5, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0485 : BasePool := (.node gPool8p59_pool59_part_0483
    gPool8p59_pool59_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0486 : BasePool := (.leaf ⟨((-2765, 8848, 3764), (3920,
    -2539,
    8848), (8780, 3920, -2765)), 2, 5, 6, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0487 : BasePool := (.leaf ⟨((-3115, 9368, 1624), (-5320,
    -301, -8468),
    (-7880, -3500, 5075)), 2, 5, 7, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0488 : BasePool := (.node gPool8p59_pool59_part_0486
    gPool8p59_pool59_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0489 : BasePool := (.node gPool8p59_pool59_part_0485
    gPool8p59_pool59_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0490 : BasePool := (.node gPool8p59_pool59_part_0482
    gPool8p59_pool59_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0491 : BasePool := (.leaf ⟨((1165, 3676, -9232),
    (-9380, 3475, 200), (3280, 8632, 3851)), 2, 5, 12, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0492 : BasePool := (.leaf ⟨((6125, 824, -7868), (-7880,
    -245, -6160), (-700, 9968, 499)), 2, 5, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0493 : BasePool := (.node gPool8p59_pool59_part_0491
    gPool8p59_pool59_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0494 : BasePool := (.leaf ⟨((4915, -6128, -6196),
    (-4880, -7829, 3872), (-7220, 1120, -6835)), 2, 6, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0495 : BasePool := (.leaf ⟨((-1555, -6460, 7480),
    (-9860, 493, -1624), (680, -7624, -6443)), 2, 6, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0496 : BasePool := (.node gPool8p59_pool59_part_0494
    gPool8p59_pool59_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0497 : BasePool := (.node gPool8p59_pool59_part_0493
    gPool8p59_pool59_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0498 : BasePool := (.leaf ⟨((2605, 2104,
    9428), (9320, -3115, -1880), (2540, 9272, -2771)), 2, 6, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0499 : BasePool := (.leaf ⟨((8525, -2764,
    -4448), (-3380, -9395, -640), (-4000, 2048, -8939)), 2, 6, 12, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0500 : BasePool := (.node gPool8p59_pool59_part_0498
    gPool8p59_pool59_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0501 : BasePool := (.leaf ⟨((-9485,
    352, 3164), (-1120, 8939, -4352), (-2980, -4480, -8435)), 2, 6, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0502 : BasePool := (.leaf ⟨((-725, 3016,
    9512), (9880, 1555, 260), (-1400, 9412, -3091)), 2, 6, 21, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0503 : BasePool := (.node gPool8p59_pool59_part_0501
    gPool8p59_pool59_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0504 : BasePool := (.node gPool8p59_pool59_part_0500
    gPool8p59_pool59_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0505 : BasePool := (.node gPool8p59_pool59_part_0497
    gPool8p59_pool59_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0506 : BasePool := (.node gPool8p59_pool59_part_0490
    gPool8p59_pool59_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0507 : BasePool := (.node gPool8p59_pool59_part_0475
    gPool8p59_pool59_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0508 : BasePool := (.node gPool8p59_pool59_part_0444
    gPool8p59_pool59_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0509 : BasePool := (.node gPool8p59_pool59_part_0381
    gPool8p59_pool59_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p59_pool59_part_0510 : BasePool := (.node gPool8p59_pool59_part_0254
    gPool8p59_pool59_part_0509)

/-- Generated certificate root. -/
noncomputable def pool59 : BasePool := gPool8p59_pool59_part_0510

theorem pool59_ok : poolValid 23 29 dirs23 dirs29 pool59 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
