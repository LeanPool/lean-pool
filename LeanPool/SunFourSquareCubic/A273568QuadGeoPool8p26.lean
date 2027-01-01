/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p26 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool26` for the quad geo pool8p26 case. -/
noncomputable abbrev gPool8p26_pool26_part_0000 : BasePool := (.leaf ⟨((-7379, -472, -6740), (6520,
    -3115, -6920), (-1772, -9496, 2605)), 3, 1, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0001 : BasePool := (.leaf ⟨((8525, 1900, 4880), (1172,
    -9779,
    1760), (5104, -928, -8555)), 3, 1, 11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0002 : BasePool := (.node gPool8p26_pool26_part_0000
    gPool8p26_pool26_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0003 : BasePool := (.leaf ⟨((9325, -3100, -1880), (2332,
    9101, -3440), (2776, 2768, 9205)), 3, 1, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0004 : BasePool := (.leaf ⟨((8555, 2320, 4640), (4336,
    1715,
    -8852), (-2848, 9580, 461)), 3, 2, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0005 : BasePool := (.node gPool8p26_pool26_part_0003
    gPool8p26_pool26_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0006 : BasePool := (.node gPool8p26_pool26_part_0002
    gPool8p26_pool26_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0007 : BasePool := (.leaf ⟨((-7181, -6640, -2108),
    (-2608, -245, 9656), (-6460, 7480, -1555)), 3, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0008 : BasePool := (.leaf ⟨((9325, 3620, -200), (-3364,
    8845, 3248), (1352, -2960, 9461)), 3, 2, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0009 : BasePool := (.node gPool8p26_pool26_part_0007
    gPool8p26_pool26_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0010 : BasePool := (.leaf ⟨((-6955, 4840, -5320),
    (-6712, -1709, 7220), (2584, 8588, 4435)), 3, 4, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0011 : BasePool := (.leaf ⟨((-3605, 5840, -7280),
    (3568, -6349, -6860), (-8624, -5068, 205)), 3, 4, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0012 : BasePool := (.node gPool8p26_pool26_part_0010
    gPool8p26_pool26_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0013 : BasePool := (.node gPool8p26_pool26_part_0009
    gPool8p26_pool26_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0014 : BasePool := (.node gPool8p26_pool26_part_0006
    gPool8p26_pool26_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0015 : BasePool := (.leaf ⟨((1525, -5608, -8144), (-8600,
    -4819, 1708), (-4880, 6740, -5555)), 3, 5, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0016 : BasePool := (.leaf ⟨((7795, 6140, -1280), (1540,
    -3853, -9104), (-6080, 6896, -3947)), 3, 5, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0017 : BasePool := (.node gPool8p26_pool26_part_0015
    gPool8p26_pool26_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0018 : BasePool := (.leaf ⟨((2245, 812, -9716), (-2660,
    -9541, -1412), (-9380, 2900, -1925)), 3, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0019 : BasePool := (.leaf ⟨((-1805, 8240, 5380), (-3440,
    -5653, 7504), (9220, -496, 3853)), 3, 6, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0020 : BasePool := (.node gPool8p26_pool26_part_0018
    gPool8p26_pool26_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0021 : BasePool := (.node gPool8p26_pool26_part_0017
    gPool8p26_pool26_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0022 : BasePool := (.leaf ⟨((4997, 6796, 5380), (-7204,
    -197, 6940), (4820, -7340, 4795)), 4, 1, 4,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0023 : BasePool := (.leaf ⟨((5675, -1400, -8120), (-3752,
    8339, -4060), (7336, 5348, 4205)), 4, 1, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0024 : BasePool := (.node gPool8p26_pool26_part_0022
    gPool8p26_pool26_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0025 : BasePool := (.leaf ⟨((9541, 2900, 812), (2588,
    -9275,
    2716), (1540, -2380, -9595)), 4, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0026 : BasePool := (.leaf ⟨((-3323, 9380, -1036), (3500,
    2245, 9100), (8764, 2660, -4027)), 4, 3, 18, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0027 : BasePool := (.node gPool8p26_pool26_part_0025
    gPool8p26_pool26_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0028 : BasePool := (.node gPool8p26_pool26_part_0024
    gPool8p26_pool26_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0029 : BasePool := (.node gPool8p26_pool26_part_0021
    gPool8p26_pool26_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0030 : BasePool := (.node gPool8p26_pool26_part_0014
    gPool8p26_pool26_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0031 : BasePool := (.leaf ⟨((-7987, 3616, -4820), (6016,
    5237, -6040), (340, -7720,
    -6355)), 4, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0032 : BasePool := (.leaf ⟨((1939, 548, 9800), (-2980,
    -9485, 1120), (9352, -3136, -1675)),
    4, 4, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0033 : BasePool := (.node gPool8p26_pool26_part_0031
    gPool8p26_pool26_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0034 : BasePool := (.leaf ⟨((205, 6860, 7280), (5068,
    -6349,
    5840), (8624, 3568, -3605)), 4,
    4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0035 : BasePool := (.leaf ⟨((-2939, 8852, 3620), (6460,
    -955, 7580), (7052, 4564, -5435)), 4, 4, 11,
    5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0036 : BasePool := (.node gPool8p26_pool26_part_0034
    gPool8p26_pool26_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0037 : BasePool := (.node gPool8p26_pool26_part_0033
    gPool8p26_pool26_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0038 : BasePool := (.leaf ⟨((4973, -164, 8680), (6236,
    7027,
    -3440), (-6040, 7120, 3595)), 4,
    4, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0039 : BasePool := (.leaf ⟨((1285, -8980, 4220), (8708,
    -1019, -4820), (4756, 4292, 7685)), 4, 4, 15,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0040 : BasePool := (.node gPool8p26_pool26_part_0038
    gPool8p26_pool26_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0041 : BasePool := (.leaf ⟨((8429, -2372, 4840), (-1660,
    7405, 6520), (-5128, -6296, 5845)), 4, 4,
    20, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0042 : BasePool := (.leaf ⟨((-7405, -6296, -2372), (6520,
    -5845, -4840), (1660, -5128, 8429)), 4, 6, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0043 : BasePool := (.node gPool8p26_pool26_part_0041
    gPool8p26_pool26_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0044 : BasePool := (.node gPool8p26_pool26_part_0040
    gPool8p26_pool26_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0045 : BasePool := (.node gPool8p26_pool26_part_0037
    gPool8p26_pool26_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0046 : BasePool := (.leaf ⟨((1805, -9440, -2780), (-640,
    -2933, 9544), (-9820,
    -1544, -1133)), 4, 6, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0047 : BasePool := (.leaf ⟨((-3205, -7172, 6196), (-9460,
    2821, -1628), (-580,
    -6380, -7685)), 4, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0048 : BasePool := (.node gPool8p26_pool26_part_0046
    gPool8p26_pool26_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0049 : BasePool := (.leaf ⟨((-2995, 8800, 3700), (1280,
    4213, -8984),
    (-9460, -2216, -2387)), 4, 6, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0050 : BasePool := (.leaf ⟨((8075, -1856, 5608), (-1120,
    8845, 4540),
    (-5800, -4292, 6931)), 4, 6, 18, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0051 : BasePool := (.node gPool8p26_pool26_part_0049
    gPool8p26_pool26_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0052 : BasePool := (.node gPool8p26_pool26_part_0048
    gPool8p26_pool26_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0053 : BasePool := (.leaf ⟨((-7435, -6128, -2696), (2320,
    1421, -9628), (6280, -7780, 365)), 4, 6, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0054 : BasePool := (.leaf ⟨((-1173, -9936, 0), (9936,
    -1173,
    0), (0, 0, 10005)), 0, 4, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0055 : BasePool := (.node gPool8p26_pool26_part_0053
    gPool8p26_pool26_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0056 : BasePool := (.leaf ⟨((1495, -5750, -8050), (-8050,
    4025, -4370),
    (5750, 7130, -4025)), 2, 0, 0, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0057 : BasePool := (.leaf ⟨((-5481, -2958, -7830),
    (-5742,
    -5481, 6090),
    (-6090, 7830, 1305)), 0, 1, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0058 : BasePool := (.node gPool8p26_pool26_part_0056
    gPool8p26_pool26_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0059 : BasePool := (.node gPool8p26_pool26_part_0055
    gPool8p26_pool26_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0060 : BasePool := (.node gPool8p26_pool26_part_0052
    gPool8p26_pool26_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0061 : BasePool := (.node gPool8p26_pool26_part_0045
    gPool8p26_pool26_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0062 : BasePool := (.node gPool8p26_pool26_part_0030
    gPool8p26_pool26_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0063 : BasePool := (.leaf ⟨((-2185,
    -7130, -6670), (2530, -7015, 6670), (-9430, -230, 3335)), 3, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0064 : BasePool := (.leaf ⟨((-7047, -6090,
    -3654), (3654, 1305, -9222), (6090, -7830, 1305)), 0, 3, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0065 : BasePool := (.node gPool8p26_pool26_part_0063
    gPool8p26_pool26_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0066 : BasePool := (.leaf ⟨((4025,
    -5750, 7130), (-8326, -5543, 230), (3818, -6026, -7015)), 3, 1, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0067 : BasePool := (.leaf ⟨((7335, -1530,
    6630), (6630, -585, -7470), (1530, 9870, 585)), 0, 0, 6, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0068 : BasePool := (.node gPool8p26_pool26_part_0066
    gPool8p26_pool26_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0069 : BasePool := (.node gPool8p26_pool26_part_0065
    gPool8p26_pool26_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0070 : BasePool := (.leaf ⟨((-9913,
    -1334, -230), (230, -3335, 9430), (-1334, 9338, 3335)), 4, 1, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0071 : BasePool := (.leaf ⟨((4347, -4140,
    -8004), (6900, 7245, 0), (5796, -5520, 6003)), 0, 2, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0072 : BasePool := (.node gPool8p26_pool26_part_0070
    gPool8p26_pool26_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0073 : BasePool := (.leaf ⟨((-8845, 2320,
    -4060), (4640, 3277, -8236), (-580, -9164, -3973)), 3, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0074 : BasePool := (.leaf ⟨((1817, -9706, 1610),
    (9430, 2185, 2530), (-2806, 1058, 9545)), 1, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0075 : BasePool := (.node gPool8p26_pool26_part_0073
    gPool8p26_pool26_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0076 : BasePool := (.node gPool8p26_pool26_part_0072
    gPool8p26_pool26_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0077 : BasePool := (.node gPool8p26_pool26_part_0069
    gPool8p26_pool26_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0078 : BasePool := (.leaf ⟨((1495, 2990, 9430), (-7774,
    -5543, 2990), (6118, -7774, 1495)), 3, 4, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0079 : BasePool := (.leaf ⟨((6615, -4470, 6030), (1038,
    8505, 5166), (-7434, -2790, 6087)), 0, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0080 : BasePool := (.node gPool8p26_pool26_part_0078
    gPool8p26_pool26_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0081 : BasePool := (.leaf ⟨((1035, -8280, 5520), (9384,
    -1035, -3312), (3312, 5520, 7659)), 0, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0082 : BasePool := (.leaf ⟨((-5365, -6728, 5104), (-8120,
    5771, -928), (-2320, -4640, -8555)), 4, 6, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0083 : BasePool := (.node gPool8p26_pool26_part_0081
    gPool8p26_pool26_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0084 : BasePool := (.node gPool8p26_pool26_part_0080
    gPool8p26_pool26_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0085 : BasePool := (.leaf ⟨((-8005, -5900, 1100), (-1100,
    3245, 9400), (-5900, 7400, -3245)), 3, 0, 12,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0086 : BasePool := (.leaf ⟨((-4551, 8910, 18), (8730,
    4455,
    2010), (1782, 930, -9801)), 0, 3, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0087 : BasePool := (.node gPool8p26_pool26_part_0085
    gPool8p26_pool26_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0088 : BasePool := (.leaf ⟨((-5075, 2900, 8120), (-812,
    -9541, 2900), (8584, 812, 5075)), 4, 1, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0089 : BasePool := (.leaf ⟨((3703, 1610, -9154), (4646,
    -8855, 322), (-8050, -4370, -4025)), 4, 3, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0090 : BasePool := (.node gPool8p26_pool26_part_0088
    gPool8p26_pool26_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0091 : BasePool := (.node gPool8p26_pool26_part_0087
    gPool8p26_pool26_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0092 : BasePool := (.node gPool8p26_pool26_part_0084
    gPool8p26_pool26_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0093 : BasePool := (.node gPool8p26_pool26_part_0077
    gPool8p26_pool26_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0094 : BasePool := (.leaf ⟨((7675, -5300, -3620), (-5620,
    -8275, 200), (-3100, 1880,
    -9325)), 1, 0, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0095 : BasePool := (.leaf ⟨((5755, 1420, -8060), (-8180,
    685, -5720), (-260, 9880, 1555)),
    1, 0, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0096 : BasePool := (.node gPool8p26_pool26_part_0094
    gPool8p26_pool26_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0097 : BasePool := (.leaf ⟨((-1165, -9820, 1520), (-580,
    1595, 9860), (-9920, 1060, -755)),
    1, 0, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0098 : BasePool := (.leaf ⟨((1165, 580, 9920), (-9820,
    1595,
    1060), (-1520, -9860, 755)), 2, 0, 23,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0099 : BasePool := (.node gPool8p26_pool26_part_0097
    gPool8p26_pool26_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0100 : BasePool := (.node gPool8p26_pool26_part_0096
    gPool8p26_pool26_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0101 : BasePool := (.leaf ⟨((-9395, 3440, -20), (640,
    1805,
    9820), (3380, 9220, -1915)), 3,
    0, 2, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0102 : BasePool := (.leaf ⟨((-245, -10000, -200), (-2000,
    245, -9800), (9800, -200, -2005)), 3, 0, 18,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0103 : BasePool := (.node gPool8p26_pool26_part_0101
    gPool8p26_pool26_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0104 : BasePool := (.leaf ⟨((7405, 1880, -6460), (-6520,
    -365, -7580), (-1660, 9820, 955)), 4, 0, 6,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0105 : BasePool := (.leaf ⟨((-5755, 6700, -4700), (-3700,
    2995, 8800), (7300, 6800, 755)), 4, 0, 21, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0106 : BasePool := (.node gPool8p26_pool26_part_0104
    gPool8p26_pool26_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0107 : BasePool := (.node gPool8p26_pool26_part_0103
    gPool8p26_pool26_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0108 : BasePool := (.node gPool8p26_pool26_part_0100
    gPool8p26_pool26_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0109 : BasePool := (.leaf ⟨((1305, -9810, -1470), (3654,
    -903, 9270), (-9222, -1746, 3465)),
    0, 1, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0110 : BasePool := (.leaf ⟨((-6345, 5790, 5130), (-7734,
    -4887, -4050), (162, -6534, 7575)), 0, 1,
    22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0111 : BasePool := (.node gPool8p26_pool26_part_0109
    gPool8p26_pool26_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0112 : BasePool := (.leaf ⟨((3255, 6030, 7290), (-3078,
    -6615, 6846), (8946, -4470, -297)), 0, 2,
    1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0113 : BasePool := (.leaf ⟨((5463, 1890, -8166), (-6534,
    -5145, -5562), (-5250, 8370, -1575)), 0, 2, 1,
    14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0114 : BasePool := (.node gPool8p26_pool26_part_0112
    gPool8p26_pool26_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0115 : BasePool := (.node gPool8p26_pool26_part_0111
    gPool8p26_pool26_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0116 : BasePool := (.leaf ⟨((-5625, 630, -8250), (-7938,
    -3225, 5166), (-2334, 9450, 2313)),
    0, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0117 : BasePool := (.leaf ⟨((-7785, -5130, -3630),
    (-3762,
    -825, 9234), (-5034, 8550, -1287)), 0,
    2, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0118 : BasePool := (.node gPool8p26_pool26_part_0116
    gPool8p26_pool26_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0119 : BasePool := (.leaf ⟨((7977, 5130, -3186), (5886,
    -7785, 2202), (-1350, -3630, -9225)),
    0, 3, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0120 : BasePool := (.leaf ⟨((-6201, 3090, 7218), (4710,
    -5895, 6570), (6282, 7470, 2199)), 0, 3, 6,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0121 : BasePool := (.node gPool8p26_pool26_part_0119
    gPool8p26_pool26_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0122 : BasePool := (.node gPool8p26_pool26_part_0118
    gPool8p26_pool26_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0123 : BasePool := (.node gPool8p26_pool26_part_0115
    gPool8p26_pool26_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0124 : BasePool := (.node gPool8p26_pool26_part_0108
    gPool8p26_pool26_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0125 : BasePool := (.node gPool8p26_pool26_part_0093
    gPool8p26_pool26_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0126 : BasePool := (.node gPool8p26_pool26_part_0062
    gPool8p26_pool26_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0127 : BasePool := (.leaf ⟨((2439, 8898, -3870), (7302,
    -4311, -5310), (-6390, -1530, -7545)), 0, 4, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0128 : BasePool := (.leaf ⟨((5625, 4950, 6630), (5454,
    -8247,
    1530), (6222, 2754, -7335)), 0, 4, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0129 : BasePool := (.node gPool8p26_pool26_part_0127
    gPool8p26_pool26_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0130 : BasePool := (.leaf ⟨((-1305, 3654, -9222), (9810,
    -903, -1746), (-1470, -9270, -3465)), 0, 6, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0131 : BasePool := (.leaf ⟨((-2745, 9570, 990), (-8250,
    -2871, 4878), (4950, 522, 8679)), 0, 6, 21, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0132 : BasePool := (.node gPool8p26_pool26_part_0130
    gPool8p26_pool26_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0133 : BasePool := (.node gPool8p26_pool26_part_0129
    gPool8p26_pool26_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0134 : BasePool := (.leaf ⟨((-4019, -4820, 7792),
    (-8492, -1235, -5144), (3440, -8680, -3595)), 1, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0135 : BasePool := (.leaf ⟨((757, 4624, -8840),
    (-4624, -7693, -4420), (-8840, 4420, 1555)), 1, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0136 : BasePool := (.node gPool8p26_pool26_part_0134
    gPool8p26_pool26_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0137 : BasePool := (.leaf ⟨((-245, -200,
    10000), (-4280, 9043, 76), (-9040, -4276, -307)), 1, 6, 22, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0138 : BasePool := (.leaf ⟨((-1925, 7948,
    -5764), (-4700, 4411, 7652), (8620, 4180, 2885)), 2, 6, 18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0139 : BasePool := (.node gPool8p26_pool26_part_0137
    gPool8p26_pool26_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0140 : BasePool := (.node gPool8p26_pool26_part_0136
    gPool8p26_pool26_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0141 : BasePool := (.node gPool8p26_pool26_part_0133
    gPool8p26_pool26_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0142 : BasePool := (.leaf ⟨((-4909, -7700, 4088), (-812,
    5075, 8584), (-8680, 3880, -3115)), 3, 2, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0143 : BasePool := (.leaf ⟨((1555, 5720, -8060), (-6136,
    6955, 3752), (7748, 4360, 4589)), 3, 2, 9, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0144 : BasePool := (.node gPool8p26_pool26_part_0142
    gPool8p26_pool26_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0145 : BasePool := (.leaf ⟨((-5573, -7036, 4420), (8236,
    -3973, 4060), (-1100, 5900, 8005)), 3, 4, 2, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0146 : BasePool := (.leaf ⟨((5365, -2320, -8120), (3632,
    -8051, 4700), (-7624, -5468, -3475)), 3, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0147 : BasePool := (.node gPool8p26_pool26_part_0145
    gPool8p26_pool26_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0148 : BasePool := (.node gPool8p26_pool26_part_0144
    gPool8p26_pool26_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0149 : BasePool := (.leaf ⟨((595, 4760, -8780), (8680,
    -4597, -1904), (-4940, -7504, -4403)), 3, 6, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0150 : BasePool := (.leaf ⟨((4309, 6488, -6280), (-3080,
    -5485, -7780), (-8488, 5284, -365)), 4, 4, 6, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0151 : BasePool := (.node gPool8p26_pool26_part_0149
    gPool8p26_pool26_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0152 : BasePool := (.leaf ⟨((7379, -872, 6700), (6040,
    -3595, -7120), (3028, 9296, -2125)), 4, 4, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0153 : BasePool := (.leaf ⟨((-8845, -4060, 2320), (4060,
    -4205, 8120), (-2320, 8120, 5365)), 2, 0, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0154 : BasePool := (.node gPool8p26_pool26_part_0152
    gPool8p26_pool26_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0155 : BasePool := (.node gPool8p26_pool26_part_0151
    gPool8p26_pool26_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0156 : BasePool := (.node gPool8p26_pool26_part_0148
    gPool8p26_pool26_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0157 : BasePool := (.node gPool8p26_pool26_part_0141
    gPool8p26_pool26_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0158 : BasePool := (.leaf ⟨((1305, 9570, -2610), (-2610,
    2871, 9222), (9570, -522,
    2871)), 0, 6, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0159 : BasePool := (.leaf ⟨((4205, -8120, -4060), (-1624,
    -5075, 8468), (-8932, -2900,
    -3451)), 3, 2, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0160 : BasePool := (.node gPool8p26_pool26_part_0158
    gPool8p26_pool26_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0161 : BasePool := (.leaf ⟨((3795, -4140, -8280), (-4140,
    -8763, 2484), (-8280,
    2484, -5037)), 0, 6, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0162 : BasePool := (.leaf ⟨((-7659, -5520, -3312),
    (-3312,
    -1035, 9384), (-5520,
    8280, -1035)), 0, 2, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0163 : BasePool := (.node gPool8p26_pool26_part_0161
    gPool8p26_pool26_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0164 : BasePool := (.node gPool8p26_pool26_part_0160
    gPool8p26_pool26_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0165 : BasePool := (.leaf ⟨((-5589, -8280, 552), (552,
    -1035,
    -9936), (8280, -5520, 1035)), 0, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0166 : BasePool := (.leaf ⟨((5911, -598, -8050), (-7498,
    3289,
    -5750), (2990, 9430, 1495)), 4, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0167 : BasePool := (.node gPool8p26_pool26_part_0165
    gPool8p26_pool26_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0168 : BasePool := (.leaf ⟨((5655, 6786, 4698), (-2610,
    6873,
    -6786), (-7830, 2610, 5655)), 0, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0169 : BasePool := (.leaf ⟨((-5911, -7498, -2990), (-598,
    -3289,
    9430), (-8050, 5750, 1495)), 2, 1, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0170 : BasePool := (.node gPool8p26_pool26_part_0168
    gPool8p26_pool26_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0171 : BasePool := (.node gPool8p26_pool26_part_0167
    gPool8p26_pool26_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0172 : BasePool := (.node gPool8p26_pool26_part_0164
    gPool8p26_pool26_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0173 : BasePool := (.leaf ⟨((-7015, -7130,
    230), (-6854, 6647, -2990), (1978, -2254, -9545)), 3, 4, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0174 : BasePool := (.leaf ⟨((-595, -3980,
    -9160), (8780, 4165, -2380), (4760, -8180, 3245)), 3, 0, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0175 : BasePool := (.node gPool8p26_pool26_part_0173
    gPool8p26_pool26_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0176 : BasePool := (.leaf ⟨((1555,
    8840, 4420), (8840, -3245, 3380), (4420, 3380, -8315)), 3, 0, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0177 : BasePool := (.leaf ⟨((7335, -5130,
    -4470), (1770, 7785, -6030), (6570, 3630, 6615)), 0, 0, 12, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0178 : BasePool := (.node gPool8p26_pool26_part_0176
    gPool8p26_pool26_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0179 : BasePool := (.node gPool8p26_pool26_part_0175
    gPool8p26_pool26_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0180 : BasePool := (.leaf ⟨((8775, 3870, 2850), (-3630,
    9225, -1350), (-3150, 150, 9495)), 0, 0, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0181 : BasePool := (.leaf ⟨((-6125, 700, 7880), (5380,
    7675,
    3500), (-5800, 6380, -5075)), 2, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0182 : BasePool := (.node gPool8p26_pool26_part_0180
    gPool8p26_pool26_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0183 : BasePool := (.leaf ⟨((-5845, -40, -8120), (-3160,
    -9205, 2320), (-7480, 3920, 5365)), 2, 0, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0184 : BasePool := (.leaf ⟨((-1525, 400, 9880), (-4880,
    -8725, -400), (8600, -4880, 1525)), 4, 0, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0185 : BasePool := (.node gPool8p26_pool26_part_0183
    gPool8p26_pool26_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0186 : BasePool := (.node gPool8p26_pool26_part_0182
    gPool8p26_pool26_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0187 : BasePool := (.node gPool8p26_pool26_part_0179
    gPool8p26_pool26_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0188 : BasePool := (.node gPool8p26_pool26_part_0172
    gPool8p26_pool26_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0189 : BasePool := (.node gPool8p26_pool26_part_0157
    gPool8p26_pool26_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0190 : BasePool := (.leaf ⟨((5625, 6630, 4950), (6222,
    -7335, 2754), (5454, 1530,
    -8247)), 0, 3, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0191 : BasePool := (.leaf ⟨((-8775, -3630, -3150), (4602,
    -4455, -7686), (1386, -8190,
    5577)), 0, 3, 18, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0192 : BasePool := (.node gPool8p26_pool26_part_0190
    gPool8p26_pool26_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0193 : BasePool := (.leaf ⟨((-903, -9846, 1530), (450,
    -1575, -9870), (9954, -822,
    585)), 0, 4, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0194 : BasePool := (.leaf ⟨((-5193, -1026, -8490),
    (-8550,
    825, 5130), (174, 9918, -1305)),
    0, 4, 15, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0195 : BasePool := (.node gPool8p26_pool26_part_0193
    gPool8p26_pool26_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0196 : BasePool := (.node gPool8p26_pool26_part_0192
    gPool8p26_pool26_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0197 : BasePool := (.leaf ⟨((3255, -6282, -7074), (-8370,
    1575, -5250), (4410,
    7626, -4743)), 0, 6, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0198 : BasePool := (.leaf ⟨((3605, 7280, -5840), (-5840,
    6643, 4676), (7280, 1724,
    6643)), 2, 6, 4, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0199 : BasePool := (.node gPool8p26_pool26_part_0197
    gPool8p26_pool26_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0200 : BasePool := (.leaf ⟨((6355, 2488, 7316), (6040,
    4309,
    -6712), (-4820, 8680,
    1235)), 2, 6, 21, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0201 : BasePool := (.leaf ⟨((-1165, -1520, -9820),
    (-5488,
    8341, -640), (8284, 5312,
    -1805)), 3, 1, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0202 : BasePool := (.node gPool8p26_pool26_part_0200
    gPool8p26_pool26_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0203 : BasePool := (.node gPool8p26_pool26_part_0199
    gPool8p26_pool26_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0204 : BasePool := (.node gPool8p26_pool26_part_0196
    gPool8p26_pool26_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0205 : BasePool := (.leaf ⟨((2363, -9716, -340), (9316,
    2363,
    -2780), (2780, 340, 9605)), 3, 1, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0206 : BasePool := (.leaf ⟨((-1229, 7328, 6700), (1760,
    6805, -7120),
    (-9772, 304, -2125)), 3, 1, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0207 : BasePool := (.node gPool8p26_pool26_part_0205
    gPool8p26_pool26_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0208 : BasePool := (.leaf ⟨((3541, -3688, -8600), (9160,
    3245,
    2380), (1912, -8716, 4525)), 3, 4, 1, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0209 : BasePool := (.leaf ⟨((-6805, -4640, -5680),
    (-4640,
    -3277,
    8236), (-5680, 8236, 77)), 3, 6, 5, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0210 : BasePool := (.node gPool8p26_pool26_part_0208
    gPool8p26_pool26_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0211 : BasePool := (.node gPool8p26_pool26_part_0207
    gPool8p26_pool26_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0212 : BasePool := (.leaf ⟨((8627, 3664, -3500), (-2864,
    9227, 2600), (4180, -1240, 9005)), 4, 4, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0213 : BasePool := (.leaf ⟨((-6035, -7720, -2020), (6712,
    -3541, -6520), (4316, -5288, 7315)), 4, 4, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0214 : BasePool := (.node gPool8p26_pool26_part_0212
    gPool8p26_pool26_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0215 : BasePool := (.leaf ⟨((3605, 2320, 9040),
    (-9040, 3277, 2764), (-2320, -9164, 3277)), 4, 6, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0216 : BasePool := (.leaf ⟨((7245, 1932, 6624), (4140,
    -8901, -1932), (5520, 4140, -7245)), 0, 6, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0217 : BasePool := (.node gPool8p26_pool26_part_0215
    gPool8p26_pool26_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0218 : BasePool := (.node gPool8p26_pool26_part_0214
    gPool8p26_pool26_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0219 : BasePool := (.node gPool8p26_pool26_part_0211
    gPool8p26_pool26_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0220 : BasePool := (.node gPool8p26_pool26_part_0204
    gPool8p26_pool26_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0221 : BasePool := (.leaf ⟨((1495, 2990, -9430), (-7774,
    -5543, -2990), (-6118, 7774, 1495)), 4, 4, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0222 : BasePool := (.leaf ⟨((7337, 3634, 5750), (-6670,
    2185, 7130), (1334, -9062, 4025)), 3, 4, 0, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0223 : BasePool := (.node gPool8p26_pool26_part_0221
    gPool8p26_pool26_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0224 : BasePool := (.leaf ⟨((-873, -9786, -1890), (-9870,
    585, 1530), (-1386, 1998, -9705)), 0, 4, 14, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0225 : BasePool := (.leaf ⟨((8555, 4640, 2320), (-4640,
    8845, -580), (-2320, -580, 9715)), 2, 0, 20, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0226 : BasePool := (.node gPool8p26_pool26_part_0224
    gPool8p26_pool26_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0227 : BasePool := (.node gPool8p26_pool26_part_0223
    gPool8p26_pool26_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0228 : BasePool := (.leaf ⟨((-3255, 7830, 5310), (-7290,
    -5655, 3870), (6030, -2610, 7545)), 0, 0, 2, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0229 : BasePool := (.leaf ⟨((-5895, 2010, 7830), (-6570,
    4455, -6090), (-4710, -8730, -1305)), 0, 0, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0230 : BasePool := (.node gPool8p26_pool26_part_0228
    gPool8p26_pool26_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0231 : BasePool := (.leaf ⟨((-8845, -580, -4640), (-2780,
    8635, 4220), (3760, 5020, -7795)), 2, 0, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0232 : BasePool := (.leaf ⟨((-1715, -4480, 8780), (-2320,
    8845, 4060), (-9580, -1340, -2555)), 4, 0, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0233 : BasePool := (.node gPool8p26_pool26_part_0231
    gPool8p26_pool26_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0234 : BasePool := (.node gPool8p26_pool26_part_0230
    gPool8p26_pool26_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0235 : BasePool := (.node gPool8p26_pool26_part_0227
    gPool8p26_pool26_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0236 : BasePool := (.leaf ⟨((825, 5130, -8550), (9918,
    -1305, 174), (-1026, -8490, -5193)), 0, 2,
    18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0237 : BasePool := (.leaf ⟨((9705, -90, -2430), (594,
    9783,
    2010), (2358, -2094, 9495)), 0, 4, 4, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0238 : BasePool := (.node gPool8p26_pool26_part_0236
    gPool8p26_pool26_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0239 : BasePool := (.leaf ⟨((-3063, 6534, 6930), (6930,
    -3465, 6330), (6534, 6738, -3465)), 0, 4, 15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0240 : BasePool := (.leaf ⟨((-245, -4280, 9040), (-9544,
    -2605, -1492), (2992, -8660, -4019)), 1, 2, 3, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0241 : BasePool := (.node gPool8p26_pool26_part_0239
    gPool8p26_pool26_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0242 : BasePool := (.node gPool8p26_pool26_part_0238
    gPool8p26_pool26_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0243 : BasePool := (.leaf ⟨((-6125, -7880, 700), (-7784,
    5845, -2312), (1412, -1960, -9709)), 1, 2,
    19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0244 : BasePool := (.leaf ⟨((3245, -280, -9460), (1576,
    -9845, 832), (-9332, -1760, -3149)), 1, 3, 22,
    23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0245 : BasePool := (.node gPool8p26_pool26_part_0243
    gPool8p26_pool26_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0246 : BasePool := (.leaf ⟨((-7483, -6556, -1060), (1844,
    -517, -9820), (6380, -7540, 1595)), 1, 4,
    2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0247 : BasePool := (.leaf ⟨((9523, 1936, 2380), (-2864,
    2827, 9160), (1100, -9400, 3245)), 1, 4, 11,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0248 : BasePool := (.node gPool8p26_pool26_part_0246
    gPool8p26_pool26_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0249 : BasePool := (.node gPool8p26_pool26_part_0245
    gPool8p26_pool26_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0250 : BasePool := (.node gPool8p26_pool26_part_0242
    gPool8p26_pool26_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0251 : BasePool := (.node gPool8p26_pool26_part_0235
    gPool8p26_pool26_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0252 : BasePool := (.node gPool8p26_pool26_part_0220
    gPool8p26_pool26_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0253 : BasePool := (.node gPool8p26_pool26_part_0189
    gPool8p26_pool26_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0254 : BasePool := (.node gPool8p26_pool26_part_0126
    gPool8p26_pool26_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0255 : BasePool := (.leaf ⟨((-2605, -6280, 7340),
    (-3560, -6443, -6776), (8980, -4376, -557)), 1, 6, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0256 : BasePool := (.leaf ⟨((-6443, -680, -7624),
    (-7480, -1555, 6460), (-1624, 9860, 493)), 2, 2, 14, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0257 : BasePool := (.node gPool8p26_pool26_part_0255
    gPool8p26_pool26_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0258 : BasePool := (.leaf ⟨((-6523, -580,
    7564), (7540, -1595, 6380), (836, 9860, 1477)), 2, 3, 19, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0259 : BasePool := (.leaf ⟨((9019, 1708, 3980),
    (580, 8635, -5020), (-4292, 4756, 7685)), 2, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0260 : BasePool := (.node gPool8p26_pool26_part_0258
    gPool8p26_pool26_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0261 : BasePool := (.node gPool8p26_pool26_part_0257
    gPool8p26_pool26_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0262 : BasePool := (.leaf ⟨((2539, 8848,
    3920), (-3920, -2765, 8780), (8848, -3764, 2765)), 2, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0263 : BasePool := (.leaf ⟨((-4045, 6128,
    6796), (9040, 3829, 1928), (-1420, 6920, -7085)), 2, 6, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0264 : BasePool := (.node gPool8p26_pool26_part_0262
    gPool8p26_pool26_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0265 : BasePool := (.leaf ⟨((-5965,
    -7220, -3520), (76, -4435, 8968), (-8032, 5320, 2699)), 3, 2, 3, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0266 : BasePool := (.leaf ⟨((5125, -1900,
    8380), (-4292, -9019, 580), (7444, -3892, -5435)), 3, 4, 18, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0267 : BasePool := (.node gPool8p26_pool26_part_0265
    gPool8p26_pool26_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0268 : BasePool := (.node gPool8p26_pool26_part_0264
    gPool8p26_pool26_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0269 : BasePool := (.node gPool8p26_pool26_part_0261
    gPool8p26_pool26_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0270 : BasePool := (.leaf ⟨((-7379, 1772, -6520), (6740,
    2605, -6920), (472, -9496, -3115)), 4, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0271 : BasePool := (.leaf ⟨((5965, -76, -8032), (7220,
    4435,
    5320), (3520, -8968, 2699)), 4, 6, 5, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0272 : BasePool := (.node gPool8p26_pool26_part_0270
    gPool8p26_pool26_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0273 : BasePool := (.leaf ⟨((-1305, 9570, -2610), (6090,
    -1305, -7830), (-7830, -2610, -5655)), 0, 0, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0274 : BasePool := (.leaf ⟨((1305, 3654, -9222), (-6090,
    -7047, -3654), (-7830, 6090, 1305)), 0, 6, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0275 : BasePool := (.node gPool8p26_pool26_part_0273
    gPool8p26_pool26_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0276 : BasePool := (.node gPool8p26_pool26_part_0272
    gPool8p26_pool26_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0277 : BasePool := (.leaf ⟨((-5481, -7830, 2958), (-6090,
    1305, -7830), (5742, -6090, -5481)), 0,
    3, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0278 : BasePool := (.leaf ⟨((-1305, -8730, 4710), (-6090,
    4455, 6570), (-7830, -2010, -5895)), 0, 0, 3,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0279 : BasePool := (.node gPool8p26_pool26_part_0277
    gPool8p26_pool26_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0280 : BasePool := (.leaf ⟨((-9545, 2806, 1058), (-1610,
    -1817, -9706), (-2530, -9430, 2185)), 2, 5,
    0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0281 : BasePool := (.leaf ⟨((4025, 9154, -322), (8050,
    -3703, -4646), (-4370, 1610, -8855)), 3, 6, 0,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0282 : BasePool := (.node gPool8p26_pool26_part_0280
    gPool8p26_pool26_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0283 : BasePool := (.node gPool8p26_pool26_part_0279
    gPool8p26_pool26_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0284 : BasePool := (.node gPool8p26_pool26_part_0276
    gPool8p26_pool26_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0285 : BasePool := (.node gPool8p26_pool26_part_0269
    gPool8p26_pool26_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0286 : BasePool := (.leaf ⟨((855, 9570, -2790), (9810,
    -1305, -1470),
    (-1770, -2610, -9495)), 0, 0, 12, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0287 : BasePool := (.leaf ⟨((-4025, 7130, 5750), (9062,
    2185, 3634), (1334,
    6670, -7337)), 4, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0288 : BasePool := (.node gPool8p26_pool26_part_0286
    gPool8p26_pool26_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0289 : BasePool := (.leaf ⟨((-1165, -1520, -9820), (9920,
    -755, -1060),
    (-580, -9860, 1595)), 3, 0, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0290 : BasePool := (.leaf ⟨((-6873, -6786, 2610), (-6570,
    7335, 1770),
    (-3114, -498, -9495)), 0, 4, 21, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0291 : BasePool := (.node gPool8p26_pool26_part_0289
    gPool8p26_pool26_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0292 : BasePool := (.node gPool8p26_pool26_part_0288
    gPool8p26_pool26_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0293 : BasePool := (.leaf ⟨((-2295, -4770, 8490), (5790,
    6345, 5130), (-7830, 6090, 1305)), 0, 0, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0294 : BasePool := (.leaf ⟨((-8855, -4370, 1610), (-4370,
    6601,
    -6118), (1610, -6118, -7751)), 2, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0295 : BasePool := (.node gPool8p26_pool26_part_0293
    gPool8p26_pool26_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0296 : BasePool := (.leaf ⟨((-2995, 8240, -4820), (9440,
    1805, -2780), (-1420, -5380, -8315)), 2, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0297 : BasePool := (.leaf ⟨((-3595, 7960, 4880), (6040,
    -2005,
    7720), (7120, 5720, -4085)), 3, 0, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0298 : BasePool := (.node gPool8p26_pool26_part_0296
    gPool8p26_pool26_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0299 : BasePool := (.node gPool8p26_pool26_part_0295
    gPool8p26_pool26_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0300 : BasePool := (.node gPool8p26_pool26_part_0292
    gPool8p26_pool26_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0301 : BasePool := (.leaf ⟨((-3475, -8120,
    4700), (200, -5075, -8620), (9380, -2900, 1925)), 3, 0, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0302 : BasePool := (.leaf ⟨((-9005, -4180,
    -1240), (20, -2885, 9580), (-4360, 8620, 2605)), 4, 0, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0303 : BasePool := (.node gPool8p26_pool26_part_0301
    gPool8p26_pool26_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0304 : BasePool := (.leaf ⟨((3595, 9320,
    560), (-8680, 3115, 3880), (3440, -1880, 9205)), 4, 0, 11, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0305 : BasePool := (.leaf ⟨((3245, 6520, -6860),
    (-280, 7315, 6820), (9460, -2020, 2555)), 4, 0, 21, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0306 : BasePool := (.node gPool8p26_pool26_part_0304
    gPool8p26_pool26_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0307 : BasePool := (.node gPool8p26_pool26_part_0303
    gPool8p26_pool26_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0308 : BasePool := (.leaf ⟨((-7143,
    6426, 2790), (-6930, -7065, -1470), (1026, -2982, 9495)), 0, 1, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0309 : BasePool := (.leaf ⟨((4311, 5310,
    -7302), (-1530, -7545, -6390), (-8898, 3870, -2439)), 0, 2, 19, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0310 : BasePool := (.node gPool8p26_pool26_part_0308
    gPool8p26_pool26_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0311 : BasePool := (.leaf ⟨((2439,
    -7302, 6390), (-8898, -4311, -1530), (3870, -5310, -7545)), 0, 4, 14, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0312 : BasePool := (.leaf ⟨((5655,
    -8154, 1278), (-2610, -297, 9654), (-7830, -5790, -2295)), 0, 5, 11, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0313 : BasePool := (.node gPool8p26_pool26_part_0311
    gPool8p26_pool26_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0314 : BasePool := (.node gPool8p26_pool26_part_0310
    gPool8p26_pool26_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0315 : BasePool := (.node gPool8p26_pool26_part_0307
    gPool8p26_pool26_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0316 : BasePool := (.node gPool8p26_pool26_part_0300
    gPool8p26_pool26_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0317 : BasePool := (.node gPool8p26_pool26_part_0285
    gPool8p26_pool26_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0318 : BasePool := (.leaf ⟨((3255, -9270, -1890), (4050,
    -441, 9138), (-8550, -3738, 3609)),
    0, 6, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0319 : BasePool := (.leaf ⟨((-5333, -2600, -8056), (4360,
    -9005, 20), (-7256, -3500, 5933)), 2, 3,
    18, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0320 : BasePool := (.node gPool8p26_pool26_part_0318
    gPool8p26_pool26_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0321 : BasePool := (.leaf ⟨((6955, 1960, 6920), (7160,
    -2797, -6404), (680, 9404, -3347)), 2, 6,
    4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0322 : BasePool := (.leaf ⟨((-755, -9040, -4220), (8912,
    1291, -4360), (4484, -4088, 7955)), 3, 1, 3,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0323 : BasePool := (.node gPool8p26_pool26_part_0321
    gPool8p26_pool26_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0324 : BasePool := (.node gPool8p26_pool26_part_0320
    gPool8p26_pool26_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0325 : BasePool := (.leaf ⟨((4147, 140, -9104), (7540,
    5555,
    3520), (5104, -8320, 2197)), 3,
    2, 7, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0326 : BasePool := (.leaf ⟨((4795, 8780, -140), (-8764,
    4795, 548), (548, -140, 9989)), 3, 2, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0327 : BasePool := (.node gPool8p26_pool26_part_0325
    gPool8p26_pool26_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0328 : BasePool := (.leaf ⟨((5645, 6940, 4480), (4892,
    -7181, 4960), (6656, -608, -7445)), 4, 4, 11, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0329 : BasePool := (.leaf ⟨((1595, -6380, -7540), (-580,
    -7685, 6380), (-9860, -580, -1595)), 3, 0, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0330 : BasePool := (.node gPool8p26_pool26_part_0328
    gPool8p26_pool26_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0331 : BasePool := (.node gPool8p26_pool26_part_0327
    gPool8p26_pool26_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0332 : BasePool := (.node gPool8p26_pool26_part_0324
    gPool8p26_pool26_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0333 : BasePool := (.leaf ⟨((-8763, -2484, -4140),
    (-2484,
    -5037, 8280), (-4140, 8280,
    3795)), 0, 1, 0, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0334 : BasePool := (.leaf ⟨((725, 3016, -9512), (-8120,
    -5365, -2320), (-5800, 7888,
    2059)), 4, 5, 6, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0335 : BasePool := (.node gPool8p26_pool26_part_0333
    gPool8p26_pool26_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0336 : BasePool := (.leaf ⟨((3973, -9164, 580), (8236,
    3277,
    -4640), (4060, 2320,
    8845)), 1, 4, 3, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0337 : BasePool := (.leaf ⟨((-9715, 2320, 580), (-928,
    -1421, -9860), (-2204, -9628, 1595)),
    4, 4, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0338 : BasePool := (.node gPool8p26_pool26_part_0336
    gPool8p26_pool26_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0339 : BasePool := (.node gPool8p26_pool26_part_0335
    gPool8p26_pool26_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0340 : BasePool := (.leaf ⟨((1595, -580, 9860), (2204,
    -9715, -928), (9628, 2320,
    -1421)), 1, 2, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0341 : BasePool := (.leaf ⟨((-2059, -5800, 7888), (-9512,
    -725, -3016), (2320, -8120,
    -5365)), 2, 2, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0342 : BasePool := (.node gPool8p26_pool26_part_0340
    gPool8p26_pool26_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0343 : BasePool := (.leaf ⟨((-1595, 2204, -9628), (580,
    -9715, -2320), (-9860,
    -928, 1421)), 4, 5, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0344 : BasePool := (.leaf ⟨((-1595, -580, 9860), (-9860,
    -493, -1624), (580, -9976,
    -493)), 4, 5, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0345 : BasePool := (.node gPool8p26_pool26_part_0343
    gPool8p26_pool26_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0346 : BasePool := (.node gPool8p26_pool26_part_0342
    gPool8p26_pool26_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0347 : BasePool := (.node gPool8p26_pool26_part_0339
    gPool8p26_pool26_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0348 : BasePool := (.node gPool8p26_pool26_part_0332
    gPool8p26_pool26_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0349 : BasePool := (.leaf ⟨((6293, -7424, 2320), (7424,
    4843, -4640), (2320, 4640, 8555)), 4, 4, 5, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0350 : BasePool := (.leaf ⟨((4025, 4370, 8050), (-322,
    8855,
    -4646), (-9154, 1610, 3703)), 2, 2, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0351 : BasePool := (.node gPool8p26_pool26_part_0349
    gPool8p26_pool26_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0352 : BasePool := (.leaf ⟨((-3335, -9430, 230), (-1334,
    713,
    9890), (-9338, 3266, -1495)), 4, 1, 0, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0353 : BasePool := (.leaf ⟨((-5075, -8468, -1624), (2900,
    -3451,
    8932), (-8120, 4060, 4205)), 2, 5, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0354 : BasePool := (.node gPool8p26_pool26_part_0352
    gPool8p26_pool26_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0355 : BasePool := (.node gPool8p26_pool26_part_0351
    gPool8p26_pool26_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0356 : BasePool := (.leaf ⟨((-3335, 6670, -6670),
    (5842, 7015, 4094), (7406, -2530, -6233)), 2, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0357 : BasePool := (.leaf ⟨((713, -1334, 9890), (-9430,
    -3335, 230), (3266, -9338, -1495)), 3, 4, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0358 : BasePool := (.node gPool8p26_pool26_part_0356
    gPool8p26_pool26_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0359 : BasePool := (.leaf ⟨((8855, 1610, 4370), (4646,
    -3703, -8050), (322, 9154, -4025)), 1, 4, 0, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0360 : BasePool := (.leaf ⟨((-8855, -4462, 1334), (-2530,
    7015,
    6670), (-3910, 5566, -7337)), 4, 5, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0361 : BasePool := (.node gPool8p26_pool26_part_0359
    gPool8p26_pool26_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0362 : BasePool := (.node gPool8p26_pool26_part_0358
    gPool8p26_pool26_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0363 : BasePool := (.node gPool8p26_pool26_part_0355
    gPool8p26_pool26_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0364 : BasePool := (.leaf ⟨((8855, 4370,
    1610), (322, -4025, 9154), (4646, -8050, -3703)), 1, 3, 0, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0365 : BasePool := (.leaf ⟨((7751, -6118, 1610),
    (6118, 6601, -4370), (1610, 4370, 8855)), 1, 4, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0366 : BasePool := (.node gPool8p26_pool26_part_0364
    gPool8p26_pool26_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0367 : BasePool := (.leaf ⟨((1421, -2320, 9628),
    (928, 9715, 2204), (-9860, 580, 1595)), 2, 2, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0368 : BasePool := (.leaf ⟨((-955, 6860, 7220), (9940,
    205,
    1120), (620, 7280, -6835)), 1, 0, 15, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0369 : BasePool := (.node gPool8p26_pool26_part_0367
    gPool8p26_pool26_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0370 : BasePool := (.node gPool8p26_pool26_part_0366
    gPool8p26_pool26_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0371 : BasePool := (.leaf ⟨((-1915, -9220, -3380),
    (-9820, 1805, 640), (20, 3440, -9395)), 2, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0372 : BasePool := (.leaf ⟨((6805, -5680, -4640), (7120,
    6635, 2320), (1760, -4880, 8555)), 3, 0, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0373 : BasePool := (.node gPool8p26_pool26_part_0371
    gPool8p26_pool26_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0374 : BasePool := (.leaf ⟨((-9355, -3080, -1760),
    (-3080, 9515, -280), (1760, 280, -9845)), 4, 0, 1, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0375 : BasePool := (.leaf ⟨((8435, 4480, 2980), (80,
    -5645, 8260), (5380, -6940, -4795)), 4, 0, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0376 : BasePool := (.node gPool8p26_pool26_part_0374
    gPool8p26_pool26_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0377 : BasePool := (.node gPool8p26_pool26_part_0373
    gPool8p26_pool26_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0378 : BasePool := (.node gPool8p26_pool26_part_0370
    gPool8p26_pool26_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0379 : BasePool := (.node gPool8p26_pool26_part_0363
    gPool8p26_pool26_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0380 : BasePool := (.node gPool8p26_pool26_part_0348
    gPool8p26_pool26_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0381 : BasePool := (.node gPool8p26_pool26_part_0317
    gPool8p26_pool26_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0382 : BasePool := (.leaf ⟨((-9303, 990, 3546), (-3654,
    -1305, -9222), (-450, -9870, 1575)), 0, 2, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0383 : BasePool := (.leaf ⟨((-153, 7470, 6654), (9846,
    -1065, 1422), (1770, 6570, -7335)), 0, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0384 : BasePool := (.node gPool8p26_pool26_part_0382
    gPool8p26_pool26_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0385 : BasePool := (.leaf ⟨((-7335, 5358, -4194), (-4470,
    855, 8910), (5130, 8406, 1767)), 0, 6, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0386 : BasePool := (.leaf ⟨((-955, 7580, -6460), (-9820,
    365, 1880), (1660, 6520, 7405)), 1, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0387 : BasePool := (.node gPool8p26_pool26_part_0385
    gPool8p26_pool26_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0388 : BasePool := (.node gPool8p26_pool26_part_0384
    gPool8p26_pool26_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0389 : BasePool := (.leaf ⟨((-7795, 2660, -5680), (1540,
    9595, 2380), (6080, 980, -7885)), 1, 0, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0390 : BasePool := (.leaf ⟨((-7685, -4220, -4820), (-580,
    7955, -6040), (6380, -4360, -6355)), 1, 0, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0391 : BasePool := (.node gPool8p26_pool26_part_0389
    gPool8p26_pool26_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0392 : BasePool := (.leaf ⟨((-8845, 4640, -580), (2960,
    4595, -8380), (-3620, -7580, -5435)), 1, 0, 11, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0393 : BasePool := (.leaf ⟨((-5165, 6380, -5720), (6380,
    -1595, -7540), (-5720, -7540, -3245)), 3, 0, 3, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0394 : BasePool := (.node gPool8p26_pool26_part_0392
    gPool8p26_pool26_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0395 : BasePool := (.node gPool8p26_pool26_part_0391
    gPool8p26_pool26_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0396 : BasePool := (.node gPool8p26_pool26_part_0388
    gPool8p26_pool26_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0397 : BasePool := (.leaf ⟨((-8635, 580, -5020), (-2780,
    -8845, 3760), (-4220, 4640, 7795)),
    3, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0398 : BasePool := (.leaf ⟨((2555, 9580, 1340), (-8780,
    1715, 4480), (4060, -2320, 8845)), 3, 0, 20,
    25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0399 : BasePool := (.node gPool8p26_pool26_part_0397
    gPool8p26_pool26_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0400 : BasePool := (.leaf ⟨((4205, -8120, 4060), (3080,
    5485, 7780), (-8540, -2020, 4805)), 4, 0, 6,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0401 : BasePool := (.leaf ⟨((3595, -8680, 3440), (9320,
    3115, -1880), (560, 3880, 9205)), 4, 0, 19, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0402 : BasePool := (.node gPool8p26_pool26_part_0400
    gPool8p26_pool26_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0403 : BasePool := (.node gPool8p26_pool26_part_0399
    gPool8p26_pool26_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0404 : BasePool := (.leaf ⟨((-2165, -4480, -8680),
    (-4480,
    -7445, 4960), (-8680, 4960, -395)), 4,
    0, 20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0405 : BasePool := (.leaf ⟨((8439, 5202, 1350), (4698,
    -8361, 2850), (2610, -1770, -9495)), 0, 1, 4,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0406 : BasePool := (.node gPool8p26_pool26_part_0404
    gPool8p26_pool26_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0407 : BasePool := (.leaf ⟨((9657, -1674, 2010), (-2610,
    -5655, 7830), (-174, -8082, -5895)), 0, 1,
    6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0408 : BasePool := (.leaf ⟨((-297, 9654, 2610), (-5790,
    -2295, 7830), (8154, -1278, 5655)), 0, 1, 7,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0409 : BasePool := (.node gPool8p26_pool26_part_0407
    gPool8p26_pool26_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0410 : BasePool := (.node gPool8p26_pool26_part_0406
    gPool8p26_pool26_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0411 : BasePool := (.node gPool8p26_pool26_part_0403
    gPool8p26_pool26_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0412 : BasePool := (.node gPool8p26_pool26_part_0396
    gPool8p26_pool26_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0413 : BasePool := (.leaf ⟨((-9369, 2958, 1890), (42,
    5481,
    -8370), (-3510,
    -7830, -5145)), 0, 1, 11, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0414 : BasePool := (.leaf ⟨((4311, -7710, 4698), (-2010,
    -5895, -7830), (8802,
    2430, -4089)), 0, 2, 9, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0415 : BasePool := (.node gPool8p26_pool26_part_0413
    gPool8p26_pool26_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0416 : BasePool := (.leaf ⟨((2169, 2850, -9342), (2010,
    -9495, -2430),
    (-9558, -1350, -2631)), 0, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0417 : BasePool := (.leaf ⟨((7623, 4386, 4770), (-6330,
    3465, 6930), (1386,
    -8298, 5415)), 0, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0418 : BasePool := (.node gPool8p26_pool26_part_0416
    gPool8p26_pool26_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0419 : BasePool := (.node gPool8p26_pool26_part_0415
    gPool8p26_pool26_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0420 : BasePool := (.leaf ⟨((6615, 7194, 2142), (3630,
    -567,
    -9306),
    (-6570, 6930, -2985)), 0, 5, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0421 : BasePool := (.leaf ⟨((-825, 1026, 9918), (-8550,
    -5193, -174), (5130,
    -8490, 1305)), 0, 5, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0422 : BasePool := (.node gPool8p26_pool26_part_0420
    gPool8p26_pool26_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0423 : BasePool := (.leaf ⟨((-585, -7146, -6978), (-7470,
    4953, -4446),
    (6630, 4950, -5625)), 0, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0424 : BasePool := (.leaf ⟨((-2985, 8334, 4662), (-6570,
    -5337, 5334), (6930,
    -1470, 7065)), 0, 5, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0425 : BasePool := (.node gPool8p26_pool26_part_0423
    gPool8p26_pool26_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0426 : BasePool := (.node gPool8p26_pool26_part_0422
    gPool8p26_pool26_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0427 : BasePool := (.node gPool8p26_pool26_part_0419
    gPool8p26_pool26_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0428 : BasePool := (.leaf ⟨((5415, 7578, 3654), (4770,
    -6345, 6090), (6930, -1554, -7047)), 0, 5, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0429 : BasePool := (.leaf ⟨((-3465, 6534, 6738), (6930,
    -3063,
    6534), (6330, 6930, -3465)), 0, 6, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0430 : BasePool := (.node gPool8p26_pool26_part_0428
    gPool8p26_pool26_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0431 : BasePool := (.leaf ⟨((5655, -7830, 2610), (7290,
    3255,
    -6030), (3870, 5310, 7545)), 0, 0, 15, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0432 : BasePool := (.leaf ⟨((2675, -7120, 6500), (8000,
    -2125,
    -5620), (5380, 6700, 5125)), 1, 0, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0433 : BasePool := (.node gPool8p26_pool26_part_0431
    gPool8p26_pool26_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0434 : BasePool := (.node gPool8p26_pool26_part_0430
    gPool8p26_pool26_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0435 : BasePool := (.leaf ⟨((8525, 3380, 4000),
    (1900, 5125, -8380), (-4880, 7900, 3725)), 2, 0, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0436 : BasePool := (.leaf ⟨((1595, 1060, 9820), (-9860,
    755, 1520), (-580, -9920, 1165)), 4, 0, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0437 : BasePool := (.node gPool8p26_pool26_part_0435
    gPool8p26_pool26_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0438 : BasePool := (.leaf ⟨((1555, 9860, 680), (-9860,
    1595, -580), (-680, -580, 9965)), 4, 0, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0439 : BasePool := (.leaf ⟨((-7405, -4220, -5240),
    (-5380,
    -965,
    8380), (-4040, 9020, -1555)), 4, 0, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0440 : BasePool := (.node gPool8p26_pool26_part_0438
    gPool8p26_pool26_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0441 : BasePool := (.node gPool8p26_pool26_part_0437
    gPool8p26_pool26_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0442 : BasePool := (.node gPool8p26_pool26_part_0434
    gPool8p26_pool26_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0443 : BasePool := (.node gPool8p26_pool26_part_0427
    gPool8p26_pool26_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0444 : BasePool := (.node gPool8p26_pool26_part_0412
    gPool8p26_pool26_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0445 : BasePool := (.leaf ⟨((-9205, -3920, 40), (2320,
    -5365, 8120), (-3160, 7480, 5845)), 4, 0, 19, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0446 : BasePool := (.leaf ⟨((3879, -8478, 3630), (4122,
    -1929, -8910), (8250, 4950, 2745)), 0, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0447 : BasePool := (.node gPool8p26_pool26_part_0445
    gPool8p26_pool26_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0448 : BasePool := (.leaf ⟨((8679, 1422, 4770), (-4122,
    -3321, 8490), (2790, -9330, -2295)), 0, 1, 15, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0449 : BasePool := (.leaf ⟨((-1305, 2610, 9570), (6966,
    7113, -990), (-7062, 6534, -2745)), 0, 1, 22, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0450 : BasePool := (.node gPool8p26_pool26_part_0448
    gPool8p26_pool26_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0451 : BasePool := (.node gPool8p26_pool26_part_0447
    gPool8p26_pool26_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0452 : BasePool := (.leaf ⟨((2439, -6030, 7602), (9450,
    3255, -450), (-2202, 7290, 6489)), 0, 2,
    10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0453 : BasePool := (.leaf ⟨((1305, 1470, -9810), (9222,
    3465, 1746), (3654, -9270, -903)), 0, 2, 23,
    30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0454 : BasePool := (.node gPool8p26_pool26_part_0452
    gPool8p26_pool26_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0455 : BasePool := (.leaf ⟨((-4089, -8910, -1998), (7830,
    -2295, -5790), (4698, -3930, 7911)), 0, 3,
    14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0456 : BasePool := (.leaf ⟨((-9225, -3630, -1350),
    (-2442,
    2745, 9306), (-3006, 8910, -3417)), 0, 3, 22,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0457 : BasePool := (.node gPool8p26_pool26_part_0455
    gPool8p26_pool26_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0458 : BasePool := (.node gPool8p26_pool26_part_0454
    gPool8p26_pool26_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0459 : BasePool := (.node gPool8p26_pool26_part_0451
    gPool8p26_pool26_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0460 : BasePool := (.leaf ⟨((1575, -450, -9870), (3546,
    -9303, 990), (-9222, -3654,
    -1305)), 0, 4, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0461 : BasePool := (.leaf ⟨((-5193, 174, -8550), (8490,
    1305, -5130), (1026, -9918, -825)),
    0, 4, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0462 : BasePool := (.node gPool8p26_pool26_part_0460
    gPool8p26_pool26_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0463 : BasePool := (.leaf ⟨((1575, -5250, 8370), (7626,
    -4743, -4410), (6282, 7074, 3255)),
    0, 4, 12, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0464 : BasePool := (.leaf ⟨((-9975, -450, -630), (774,
    -5607, -8250), (18, -8274, 5625)), 0, 4,
    23, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0465 : BasePool := (.node gPool8p26_pool26_part_0463
    gPool8p26_pool26_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0466 : BasePool := (.node gPool8p26_pool26_part_0462
    gPool8p26_pool26_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0467 : BasePool := (.leaf ⟨((-2295, 5790, -7830), (-3930,
    -7911, -4698), (-8910, 1998,
    4089)), 0, 5, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0468 : BasePool := (.leaf ⟨((9975, -234, 738), (-450,
    -9513,
    3066), (630, -3090, -9495)), 0,
    5, 3, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0469 : BasePool := (.node gPool8p26_pool26_part_0467
    gPool8p26_pool26_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0470 : BasePool := (.leaf ⟨((2745, 2442, 9306), (3630,
    -9225, 1350), (8910, 3006, -3417)), 0,
    5, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0471 : BasePool := (.leaf ⟨((5415, 8298, -1386), (6930,
    -3465, 6330), (4770, -4386, -7623)), 0, 5,
    15, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0472 : BasePool := (.node gPool8p26_pool26_part_0470
    gPool8p26_pool26_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0473 : BasePool := (.node gPool8p26_pool26_part_0469
    gPool8p26_pool26_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0474 : BasePool := (.node gPool8p26_pool26_part_0466
    gPool8p26_pool26_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0475 : BasePool := (.node gPool8p26_pool26_part_0459
    gPool8p26_pool26_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0476 : BasePool := (.leaf ⟨((8505, 450, 5250), (-2790,
    8841,
    3762),
    (-4470, -4662, 7641)), 0, 6, 5, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0477 : BasePool := (.leaf ⟨((9495, -2850, 1350), (-1770,
    -8361, -5202),
    (2610, 4698, -8439)), 0, 6, 9, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0478 : BasePool := (.node gPool8p26_pool26_part_0476
    gPool8p26_pool26_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0479 : BasePool := (.leaf ⟨((-7469, 6508, -1400), (2900,
    5075, 8120),
    (5992, 5656, -5675)), 1, 1, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0480 : BasePool := (.leaf ⟨((8845, -1340, 4480), (4292,
    6131, -6640),
    (-1856, 7792, 5995)), 1, 1, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0481 : BasePool := (.node gPool8p26_pool26_part_0479
    gPool8p26_pool26_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0482 : BasePool := (.node gPool8p26_pool26_part_0478
    gPool8p26_pool26_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0483 : BasePool := (.leaf ⟨((8723, -4360, -2236), (4840,
    6955, 5320), (-764, -5720, 8173)), 1, 2, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0484 : BasePool := (.leaf ⟨((8627, 560, 5036), (4880,
    -3595,
    -7960), (1364, 9320, -3373)), 1, 2, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0485 : BasePool := (.node gPool8p26_pool26_part_0483
    gPool8p26_pool26_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0486 : BasePool := (.leaf ⟨((8845, 1120, 4540), (1856,
    8075,
    -5608), (-4292, 5800, 6931)), 1, 3, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0487 : BasePool := (.leaf ⟨((-1595, -7220, -6740),
    (-2204,
    -6395,
    7372), (-9628, 2660, -571)), 1, 3, 3, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0488 : BasePool := (.node gPool8p26_pool26_part_0486
    gPool8p26_pool26_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0489 : BasePool := (.node gPool8p26_pool26_part_0485
    gPool8p26_pool26_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0490 : BasePool := (.node gPool8p26_pool26_part_0482
    gPool8p26_pool26_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0491 : BasePool := (.leaf ⟨((-979, -7480,
    6572), (6728, -5365, -5104), (7340, 3920, 5555)), 1, 3, 15, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0492 : BasePool := (.leaf ⟨((-4205, 8680,
    -2660), (1624, -2165, -9632), (-8932, -4480, -499)), 1, 3, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0493 : BasePool := (.node gPool8p26_pool26_part_0491
    gPool8p26_pool26_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0494 : BasePool := (.leaf ⟨((-1165,
    -3280, 9380), (-9232, 3851, 200), (-3676, -8632, -3475)), 1, 4, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0495 : BasePool := (.leaf ⟨((661, -9248,
    3760), (-9440, -1805, -2780), (3248, -3364, -8845)), 1, 4, 23, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0496 : BasePool := (.node gPool8p26_pool26_part_0494
    gPool8p26_pool26_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0497 : BasePool := (.node gPool8p26_pool26_part_0493
    gPool8p26_pool26_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0498 : BasePool := (.leaf ⟨((-9925, 1100, 620), (-508,
    1019,
    -9940), (-1156, -9892, -955)), 1, 4, 23, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0499 : BasePool := (.leaf ⟨((7795, 3940, -4880), (4708,
    -8819, 400), (-4144, -2608, -8725)), 1, 4, 23, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0500 : BasePool := (.node gPool8p26_pool26_part_0498
    gPool8p26_pool26_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0501 : BasePool := (.leaf ⟨((-6005, 6520, -4640), (-200,
    5677, 8236), (8000, 5036, -3277)), 1, 5, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0502 : BasePool := (.leaf ⟨((-7795, -2416, -5788),
    (-5680,
    6635, 4880), (2660, 7088, -6541)), 1, 5, 15, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0503 : BasePool := (.node gPool8p26_pool26_part_0501
    gPool8p26_pool26_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0504 : BasePool := (.node gPool8p26_pool26_part_0500
    gPool8p26_pool26_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0505 : BasePool := (.node gPool8p26_pool26_part_0497
    gPool8p26_pool26_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0506 : BasePool := (.node gPool8p26_pool26_part_0490
    gPool8p26_pool26_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0507 : BasePool := (.node gPool8p26_pool26_part_0475
    gPool8p26_pool26_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0508 : BasePool := (.node gPool8p26_pool26_part_0444
    gPool8p26_pool26_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0509 : BasePool := (.node gPool8p26_pool26_part_0381
    gPool8p26_pool26_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p26_pool26_part_0510 : BasePool := (.node gPool8p26_pool26_part_0254
    gPool8p26_pool26_part_0509)

/-- Generated certificate root. -/
noncomputable def pool26 : BasePool := gPool8p26_pool26_part_0510

theorem pool26_ok : poolValid 23 29 dirs23 dirs29 pool26 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
