/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p15 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool15` for the quad geo pool8p15 case. -/
noncomputable abbrev gPool8p15_pool15_part_0000 : BasePool := (.leaf ⟨((-3245, -7540, 5720), (9100,
    -4147, -304), (2600, 5104, 8203)), 4, 6, 4, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0001 : BasePool := (.leaf ⟨((-2555, -6820, 6860), (8780,
    -4613,
    -1316), (4060, 5684, 7163)), 4, 6, 6, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0002 : BasePool := (.node gPool8p15_pool15_part_0000
    gPool8p15_pool15_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0003 : BasePool := (.leaf ⟨((955, 9716, -2188), (-9820,
    1285,
    1420), (1660, 2012, 9659)), 4, 6, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0004 : BasePool := (.leaf ⟨((9715, 1508, 1856), (-1180,
    -3731, 9208),
    (2080, -9160, -3445)), 4, 6, 13, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0005 : BasePool := (.node gPool8p15_pool15_part_0003
    gPool8p15_pool15_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0006 : BasePool := (.node gPool8p15_pool15_part_0002
    gPool8p15_pool15_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0007 : BasePool := (.leaf ⟨((5645, 5020, -6560), (-6940,
    -1427, -7064), (-4480, 8536, 2677)), 4, 6, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0008 : BasePool := (.leaf ⟨((9395, -2048, 2764), (-640,
    -8939, -4448), (3380, 4000, -8525)), 4, 6, 19, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0009 : BasePool := (.node gPool8p15_pool15_part_0007
    gPool8p15_pool15_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0010 : BasePool := (.leaf ⟨((9715, -2236, 848),
    (-580, -5645, -8240), (2320, 7952, -5611)), 4, 6, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0011 : BasePool := (.leaf ⟨((1595, 6380, -7540), (580,
    -7685, -6380), (-9860, 580, -1595)), 1, 0, 13, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0012 : BasePool := (.node gPool8p15_pool15_part_0010
    gPool8p15_pool15_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0013 : BasePool := (.node gPool8p15_pool15_part_0009
    gPool8p15_pool15_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0014 : BasePool := (.node gPool8p15_pool15_part_0006
    gPool8p15_pool15_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0015 : BasePool := (.leaf ⟨((7245,
    5520, 4140), (-6624, 7245, 1932), (-1932, -4140, 8901)), 0, 3, 0, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0016 : BasePool := (.leaf ⟨((5655, -2610,
    -7830), (2610, -8439, 4698), (-7830, -4698, -4089)), 0, 5, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0017 : BasePool := (.node gPool8p15_pool15_part_0015
    gPool8p15_pool15_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0018 : BasePool := (.leaf ⟨((-1035,
    8280, -5520), (552, 5589, 8280), (9936, 552, -1035)), 0, 4, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0019 : BasePool := (.leaf ⟨((-4393, 7130,
    5474), (6026, -2185, 7682), (6670, 6670, -3335)), 1, 3, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0020 : BasePool := (.node gPool8p15_pool15_part_0018
    gPool8p15_pool15_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0021 : BasePool := (.node gPool8p15_pool15_part_0017
    gPool8p15_pool15_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0022 : BasePool := (.leaf ⟨((2185, -7130, 6670), (9062,
    4025, 1334), (-3634, 5750, 7337)), 1, 3, 0, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0023 : BasePool := (.leaf ⟨((-4025,
    -3818, 8326), (7130, -7015, 230), (5750, 6026, 5543)), 1, 5, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0024 : BasePool := (.node gPool8p15_pool15_part_0022
    gPool8p15_pool15_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0025 : BasePool := (.leaf ⟨((-1035,
    -9384, 3312), (8280, 1035, 5520), (-5520, 3312, 7659)), 0, 6, 0, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0026 : BasePool := (.leaf ⟨((-5771, -8120,
    928), (-6728, 5365, 5104), (-4640, 2320, -8555)), 1, 3, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0027 : BasePool := (.node gPool8p15_pool15_part_0025
    gPool8p15_pool15_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0028 : BasePool := (.node gPool8p15_pool15_part_0024
    gPool8p15_pool15_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0029 : BasePool := (.node gPool8p15_pool15_part_0021
    gPool8p15_pool15_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0030 : BasePool := (.node gPool8p15_pool15_part_0014
    gPool8p15_pool15_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0031 : BasePool := (.leaf ⟨((-9495, -1770, 2610), (-2790,
    855, -9570), (1470, -9810, -1305)), 0, 0, 6, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0032 : BasePool := (.leaf ⟨((4455, -6090, 6570), (-8730,
    -1305, 4710), (-2010, -7830, -5895)), 0, 0, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0033 : BasePool := (.node gPool8p15_pool15_part_0031
    gPool8p15_pool15_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0034 : BasePool := (.leaf ⟨((8775, 2850, -3870), (-3150,
    9495, -150), (3630, 1350, 9225)), 0, 0, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0035 : BasePool := (.leaf ⟨((-1575, 450, 9870), (-5250,
    -8505, -450), (8370, -5250, 1575)), 0, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0036 : BasePool := (.node gPool8p15_pool15_part_0034
    gPool8p15_pool15_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0037 : BasePool := (.node gPool8p15_pool15_part_0033
    gPool8p15_pool15_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0038 : BasePool := (.leaf ⟨((-3465, 6930, -6330), (-1470,
    -7065, -6930), (-9270, -1470, 3465)), 0, 0, 22,
    28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0039 : BasePool := (.leaf ⟨((2295, -3930, 8910), (2790,
    -8505, -4470), (9330, 3510, -855)), 0, 0, 13, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0040 : BasePool := (.node gPool8p15_pool15_part_0038
    gPool8p15_pool15_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0041 : BasePool := (.leaf ⟨((7545, 6390, -1530), (-6570,
    7305, -1890), (-90, 2430, 9705)), 0, 0, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0042 : BasePool := (.leaf ⟨((-9495, -630, -3090), (-2010,
    -6345, 7470), (-2430, 7710, 5895)), 0, 0, 18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0043 : BasePool := (.node gPool8p15_pool15_part_0041
    gPool8p15_pool15_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0044 : BasePool := (.node gPool8p15_pool15_part_0040
    gPool8p15_pool15_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0045 : BasePool := (.node gPool8p15_pool15_part_0037
    gPool8p15_pool15_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0046 : BasePool := (.leaf ⟨((1555, -5240, 8380), (-4040,
    7405, 5380), (-9020, -4220, -965)),
    1, 0, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0047 : BasePool := (.leaf ⟨((1285, 8980, -4220), (-1420,
    -4045, -9040), (-9820, 1760, 755)), 1, 0,
    14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0048 : BasePool := (.node gPool8p15_pool15_part_0046
    gPool8p15_pool15_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0049 : BasePool := (.leaf ⟨((1555, 8380, -5240), (-9020,
    -965, -4220), (-4040, 5380, 7405)), 1,
    0, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0050 : BasePool := (.leaf ⟨((6035, 7720, -2020), (7480,
    -6355, -1940), (-2780, -340, -9605)), 3, 0, 3,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0051 : BasePool := (.node gPool8p15_pool15_part_0049
    gPool8p15_pool15_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0052 : BasePool := (.node gPool8p15_pool15_part_0048
    gPool8p15_pool15_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0053 : BasePool := (.leaf ⟨((-2245, -2660, 9380), (-8260,
    -4595, -3280), (5180, -8480,
    -1165)), 3, 0, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0054 : BasePool := (.leaf ⟨((7405, -1660, -6520), (6460,
    -955, 7580), (-1880, -9820,
    365)), 4, 0, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0055 : BasePool := (.node gPool8p15_pool15_part_0053
    gPool8p15_pool15_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0056 : BasePool := (.leaf ⟨((-7435, 2320, 6280), (1520,
    -8555, 4960), (6520, 4640,
    6005)), 4, 0, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0057 : BasePool := (.leaf ⟨((393, 9810, 1926), (-7974,
    -855,
    5982), (6030, -1770, 7785)),
    0, 3, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0058 : BasePool := (.node gPool8p15_pool15_part_0056
    gPool8p15_pool15_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0059 : BasePool := (.node gPool8p15_pool15_part_0055
    gPool8p15_pool15_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0060 : BasePool := (.node gPool8p15_pool15_part_0052
    gPool8p15_pool15_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0061 : BasePool := (.node gPool8p15_pool15_part_0045
    gPool8p15_pool15_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0062 : BasePool := (.node gPool8p15_pool15_part_0030
    gPool8p15_pool15_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0063 : BasePool := (.leaf ⟨((5817, 6570, -4806), (-7506,
    6615, -42), (3150, 3630, 8775)), 0, 3, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0064 : BasePool := (.leaf ⟨((1305, -6090, -7830), (3714,
    7623,
    -5310), (9198, -2214, 3255)), 0, 4, 24, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0065 : BasePool := (.node gPool8p15_pool15_part_0063
    gPool8p15_pool15_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0066 : BasePool := (.leaf ⟨((3255, -7830, 5310), (450,
    -5481, -8358), (9450, 2958, -1431)), 0, 5, 24, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0067 : BasePool := (.leaf ⟨((5415, 7974, -2682), (3870,
    -5193,
    -7626), (-7470, 3090, -5895)), 0, 6, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0068 : BasePool := (.node gPool8p15_pool15_part_0066
    gPool8p15_pool15_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0069 : BasePool := (.node gPool8p15_pool15_part_0065
    gPool8p15_pool15_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0070 : BasePool := (.leaf ⟨((855, 2790, -9570),
    (-8910, 4521, 522), (4470, 8478, 2871)), 0, 6, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0071 : BasePool := (.leaf ⟨((5655, 8154, 1278), (2610,
    -297, -9654), (-7830, 5790, -2295)), 0, 6, 16, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0072 : BasePool := (.node gPool8p15_pool15_part_0070
    gPool8p15_pool15_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0073 : BasePool := (.leaf ⟨((-1305, -9570, 2610),
    (-8490, 2439, 4698), (-5130, -1602, -8439)), 0, 6, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0074 : BasePool := (.leaf ⟨((-5655, -7290, 3870),
    (-2610, -2871, -9222), (7830, -6222, -279)), 0, 6, 23, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0075 : BasePool := (.node gPool8p15_pool15_part_0073
    gPool8p15_pool15_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0076 : BasePool := (.node gPool8p15_pool15_part_0072
    gPool8p15_pool15_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0077 : BasePool := (.node gPool8p15_pool15_part_0069
    gPool8p15_pool15_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0078 : BasePool := (.leaf ⟨((-8775, 4794, -342), (2850,
    4617, -8406), (-3870, -7470, -5415)), 0, 6, 24, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0079 : BasePool := (.leaf ⟨((1065, -7470, 6570), (4770,
    -5415, -6930), (8730, 3870, 2985)), 0, 0, 13, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0080 : BasePool := (.node gPool8p15_pool15_part_0078
    gPool8p15_pool15_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0081 : BasePool := (.leaf ⟨((-8635, -5020, -580), (-4220,
    7795, -4640), (2780, -3760, -8845)), 1, 0, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0082 : BasePool := (.leaf ⟨((245, -6160, 7880), (-6640,
    -5995, -4480), (7480, -5120, -4235)), 1, 0, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0083 : BasePool := (.node gPool8p15_pool15_part_0081
    gPool8p15_pool15_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0084 : BasePool := (.node gPool8p15_pool15_part_0080
    gPool8p15_pool15_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0085 : BasePool := (.leaf ⟨((-595, 1460, -9880), (4940,
    8645, 980), (8680, -4820, -1235)), 1, 0,
    16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0086 : BasePool := (.leaf ⟨((3725, -4000, -8380), (-4880,
    -8525, 1900), (-7900, 3380, -5125)), 1, 0, 22,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0087 : BasePool := (.node gPool8p15_pool15_part_0085
    gPool8p15_pool15_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0088 : BasePool := (.leaf ⟨((9365, 1280, -3280), (-1280,
    -7445, -6560), (-3280, 6560, -6805)), 1, 0,
    22, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0089 : BasePool := (.leaf ⟨((-365, 6280, 7780), (9320,
    -2605, 2540), (3620, 7340, -5755)), 1, 0, 23,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0090 : BasePool := (.node gPool8p15_pool15_part_0088
    gPool8p15_pool15_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0091 : BasePool := (.node gPool8p15_pool15_part_0087
    gPool8p15_pool15_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0092 : BasePool := (.node gPool8p15_pool15_part_0084
    gPool8p15_pool15_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0093 : BasePool := (.node gPool8p15_pool15_part_0077
    gPool8p15_pool15_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0094 : BasePool := (.leaf ⟨((9365, 3520, 80), (3520,
    -9355,
    -440), (-80,
    440, -9995)), 3, 0, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0095 : BasePool := (.leaf ⟨((755, -1520, 9860), (9920,
    1165,
    -580), (-1060, 9820,
    1595)), 3, 0, 14, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0096 : BasePool := (.node gPool8p15_pool15_part_0094
    gPool8p15_pool15_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0097 : BasePool := (.leaf ⟨((-6835, -7220, -1120), (620,
    955, -9940), (7280, -6860,
    -205)), 3, 0, 15, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0098 : BasePool := (.leaf ⟨((-955, -7220, 6860), (-620,
    -6835, -7280), (9940, -1120,
    205)), 3, 0, 16, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0099 : BasePool := (.node gPool8p15_pool15_part_0097
    gPool8p15_pool15_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0100 : BasePool := (.node gPool8p15_pool15_part_0096
    gPool8p15_pool15_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0101 : BasePool := (.leaf ⟨((-2125, 7120, -6700), (8000,
    -2675, -5380),
    (-5620, -6500, -5125)), 3, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0102 : BasePool := (.leaf ⟨((-2995, 6700, -6800), (3700,
    -5755, -7300),
    (-8800, -4700, -755)), 4, 0, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0103 : BasePool := (.node gPool8p15_pool15_part_0101
    gPool8p15_pool15_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0104 : BasePool := (.leaf ⟨((585, -6630, 7470), (6978,
    5625,
    4446),
    (-7146, 4950, 4953)), 0, 3, 11, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0105 : BasePool := (.leaf ⟨((-8169, -630, 5742), (-4770,
    6345, -6090),
    (-3258, -7710, -5481)), 0, 3, 23, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0106 : BasePool := (.node gPool8p15_pool15_part_0104
    gPool8p15_pool15_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0107 : BasePool := (.node gPool8p15_pool15_part_0103
    gPool8p15_pool15_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0108 : BasePool := (.node gPool8p15_pool15_part_0100
    gPool8p15_pool15_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0109 : BasePool := (.leaf ⟨((-9783, 1494, 1470),
    (-1890, -3255, -9270), (-906, -9342, 3465)), 0, 4, 2, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0110 : BasePool := (.leaf ⟨((-7113, 6534, -2610),
    (990, -2745, -9570), (-6966, -7062, 1305)), 0, 4, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0111 : BasePool := (.node gPool8p15_pool15_part_0109
    gPool8p15_pool15_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0112 : BasePool := (.leaf ⟨((2745, 990, -9570),
    (6534, 7113, 2610), (7062, -6966, 1305)), 0, 4, 24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0113 : BasePool := (.leaf ⟨((-1305, 2610, -9570), (-5130,
    -8439, -1602), (-8490, 4698, 2439)), 0, 5, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0114 : BasePool := (.node gPool8p15_pool15_part_0112
    gPool8p15_pool15_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0115 : BasePool := (.node gPool8p15_pool15_part_0111
    gPool8p15_pool15_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0116 : BasePool := (.leaf ⟨((-6345, -162,
    7734), (5130, -7575, 4050), (5790, 6534, 4887)), 0, 5, 8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0117 : BasePool := (.leaf ⟨((-7335, 6786, 498),
    (6570, 6873, 3114), (1770, 2610, -9495)), 0, 5, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0118 : BasePool := (.node gPool8p15_pool15_part_0116
    gPool8p15_pool15_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0119 : BasePool := (.leaf ⟨((-9705, 2358, 594),
    (2430, 9495, 2010), (-90, 2094, -9783)), 0, 5, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0120 : BasePool := (.leaf ⟨((-5895, 6570, 4710), (-7470,
    -2199, -6282), (-3090, -7218, 6201)), 0, 5, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0121 : BasePool := (.node gPool8p15_pool15_part_0119
    gPool8p15_pool15_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0122 : BasePool := (.node gPool8p15_pool15_part_0118
    gPool8p15_pool15_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0123 : BasePool := (.node gPool8p15_pool15_part_0115
    gPool8p15_pool15_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0124 : BasePool := (.node gPool8p15_pool15_part_0108
    gPool8p15_pool15_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0125 : BasePool := (.node gPool8p15_pool15_part_0093
    gPool8p15_pool15_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0126 : BasePool := (.node gPool8p15_pool15_part_0062
    gPool8p15_pool15_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0127 : BasePool := (.leaf ⟨((-1575, -3546, 9222), (-450,
    -9303, -3654), (9870, -990, 1305)), 0, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0128 : BasePool := (.leaf ⟨((-6345, -6546, 4122), (2010,
    3753, 9054), (-7470, 6570, -1065)), 0, 5, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0129 : BasePool := (.node gPool8p15_pool15_part_0127
    gPool8p15_pool15_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0130 : BasePool := (.leaf ⟨((8505, -4914, 1902), (-3510,
    -7977, -4914), (3930, 3510, -8505)), 0, 6, 2,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0131 : BasePool := (.leaf ⟨((-7545, 4194, 5058), (90,
    7767,
    -6306), (-6570, -4710, -5895)), 0, 6, 8, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0132 : BasePool := (.node gPool8p15_pool15_part_0130
    gPool8p15_pool15_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0133 : BasePool := (.node gPool8p15_pool15_part_0129
    gPool8p15_pool15_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0134 : BasePool := (.leaf ⟨((-7335, -6318, -2526), (5130,
    -7575, 4050), (-4470, 1674, 8793)), 0, 6,
    8, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0135 : BasePool := (.leaf ⟨((2675, -7120, 6500), (9104,
    4085, 728), (-3172, 5720, 7571)), 1, 3, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0136 : BasePool := (.node gPool8p15_pool15_part_0134
    gPool8p15_pool15_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0137 : BasePool := (.leaf ⟨((5075, -5800, 6380), (3832,
    8149, 4360), (-7724, 232, 6355)), 1, 4, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0138 : BasePool := (.leaf ⟨((-3205, -3940, -8620), (9460,
    -773, -3164), (580, -9164, 3973)), 1, 5, 22, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0139 : BasePool := (.node gPool8p15_pool15_part_0137
    gPool8p15_pool15_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0140 : BasePool := (.node gPool8p15_pool15_part_0136
    gPool8p15_pool15_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0141 : BasePool := (.node gPool8p15_pool15_part_0133
    gPool8p15_pool15_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0142 : BasePool := (.leaf ⟨((-8555, -1520, 4960), (2320,
    -9677, 1036), (4640, 2036, 8627)),
    1, 6, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0143 : BasePool := (.leaf ⟨((5075, 8468, -1624), (-3500,
    301, -9368), (-7880, 5320, 3115)), 1, 6,
    9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0144 : BasePool := (.node gPool8p15_pool15_part_0142
    gPool8p15_pool15_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0145 : BasePool := (.leaf ⟨((-245, -824, -9968), (-7880,
    -6125, 700), (-6160, 7868, -499)), 1, 6,
    14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0146 : BasePool := (.leaf ⟨((-3445, -1504, 9272), (-6080,
    7885, -980), (-7160, -5972, -3629)), 1, 6, 14,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0147 : BasePool := (.node gPool8p15_pool15_part_0145
    gPool8p15_pool15_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0148 : BasePool := (.node gPool8p15_pool15_part_0144
    gPool8p15_pool15_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0149 : BasePool := (.leaf ⟨((-8845, -580, 4640), (-1340,
    -9197, -3704), (4480, -3896,
    8053)), 1, 6, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0150 : BasePool := (.leaf ⟨((-5075, 8488, 1516), (-5800,
    -2059, -7888), (-6380, -4880,
    5965)), 1, 6, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0151 : BasePool := (.node gPool8p15_pool15_part_0149
    gPool8p15_pool15_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0152 : BasePool := (.leaf ⟨((5381, -6020, -5908), (-1708,
    6085, -7756), (8260,
    5180, 2245)), 3, 3, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0153 : BasePool := (.leaf ⟨((395, 8680, -4960), (-9176,
    2285, 3268), (3968, 4420,
    8051)), 3, 3, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0154 : BasePool := (.node gPool8p15_pool15_part_0152
    gPool8p15_pool15_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0155 : BasePool := (.node gPool8p15_pool15_part_0151
    gPool8p15_pool15_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0156 : BasePool := (.node gPool8p15_pool15_part_0148
    gPool8p15_pool15_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0157 : BasePool := (.node gPool8p15_pool15_part_0141
    gPool8p15_pool15_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0158 : BasePool := (.leaf ⟨((-2675, -9472, -1796), (8000,
    -3221, 5072), (-5380, -80, 8435)), 3, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0159 : BasePool := (.leaf ⟨((6355, -7480, -1940), (4360,
    1397,
    8896), (-6380, -6496, 4147)), 3, 5, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0160 : BasePool := (.node gPool8p15_pool15_part_0158
    gPool8p15_pool15_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0161 : BasePool := (.leaf ⟨((-755, 9920, 1060), (8800,
    1163,
    -4616), (-4700, 584, -8813)), 3, 5, 10, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0162 : BasePool := (.leaf ⟨((5515, -8296, 928), (680,
    1555,
    9860),
    (-8320, -5372, 1421)), 3, 6, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0163 : BasePool := (.node gPool8p15_pool15_part_0161
    gPool8p15_pool15_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0164 : BasePool := (.node gPool8p15_pool15_part_0160
    gPool8p15_pool15_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0165 : BasePool := (.leaf ⟨((9355, 1760, -3080), (-3520,
    5683, -7444), (440, 8044, 5933)), 3, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0166 : BasePool := (.leaf ⟨((-685, 9484, -3112), (1420,
    -2995,
    -9440), (-9880, -1088, -1141)), 3, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0167 : BasePool := (.node gPool8p15_pool15_part_0165
    gPool8p15_pool15_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0168 : BasePool := (.leaf ⟨((7445, 4960, -4480), (6560,
    -6707, 3476), (-1280, -5524, -8243)), 3, 6, 9, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0169 : BasePool := (.leaf ⟨((4435, -5320, 7220), (2584,
    -6955, -6712), (8588, 4840, -1709)), 4, 3, 10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0170 : BasePool := (.node gPool8p15_pool15_part_0168
    gPool8p15_pool15_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0171 : BasePool := (.node gPool8p15_pool15_part_0167
    gPool8p15_pool15_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0172 : BasePool := (.node gPool8p15_pool15_part_0164
    gPool8p15_pool15_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0173 : BasePool := (.leaf ⟨((-371,
    -7900, 6128), (8228, -3725, -4304), (5680, 4880, 6635)), 4, 3, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0174 : BasePool := (.leaf ⟨((7435, -6280,
    -2320), (5128, 7571, -4060), (4304, 1828, 8845)), 4, 4, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0175 : BasePool := (.node gPool8p15_pool15_part_0173
    gPool8p15_pool15_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0176 : BasePool := (.leaf ⟨((629, 8128,
    5800), (-6560, -4045, 6380), (7528, -4204, 5075)), 4, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0177 : BasePool := (.leaf ⟨((-3947, -8704,
    2960), (-8896, 2803, -3620), (2320, -4060, -8845)), 4, 4, 13, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0178 : BasePool := (.node gPool8p15_pool15_part_0176
    gPool8p15_pool15_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0179 : BasePool := (.node gPool8p15_pool15_part_0175
    gPool8p15_pool15_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0180 : BasePool := (.leaf ⟨((2197, 9104, -3520), (-5104,
    4147, 7540), (8320, 140, 5555)), 4, 4, 18, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0181 : BasePool := (.leaf ⟨((-1043, 1724, 9800), (6076,
    -7693, 2000), (7880, 6160, -245)), 4, 4, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0182 : BasePool := (.node gPool8p15_pool15_part_0180
    gPool8p15_pool15_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0183 : BasePool := (.leaf ⟨((-755, 1760, -9820), (8800,
    4757, 176), (4700, -8624, -1907)), 4, 5, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0184 : BasePool := (.leaf ⟨((9205,
    -3112, 2384), (3160, 9491, 188), (-2320, 580, 9715)), 4, 5, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0185 : BasePool := (.node gPool8p15_pool15_part_0183
    gPool8p15_pool15_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0186 : BasePool := (.node gPool8p15_pool15_part_0182
    gPool8p15_pool15_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0187 : BasePool := (.node gPool8p15_pool15_part_0179
    gPool8p15_pool15_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0188 : BasePool := (.node gPool8p15_pool15_part_0172
    gPool8p15_pool15_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0189 : BasePool := (.node gPool8p15_pool15_part_0157
    gPool8p15_pool15_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0190 : BasePool := (.leaf ⟨((7685, 6268, 1324), (6380,
    -7301, -2468), (-580, 2740, -9605)), 4, 5,
    13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0191 : BasePool := (.leaf ⟨((8315, -4364, -3452), (2780,
    8635, -4220), (4820, 2548, 8389)), 4, 5, 14,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0192 : BasePool := (.node gPool8p15_pool15_part_0190
    gPool8p15_pool15_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0193 : BasePool := (.leaf ⟨((-755, -7300, 6800), (9860,
    493,
    1624), (-1520, 6824, 7157)), 4, 5, 18,
    11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0194 : BasePool := (.leaf ⟨((-1555, 4420, -8840), (4420,
    -7693, -4624), (-8840, -4624, -757)), 4, 5, 24,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0195 : BasePool := (.node gPool8p15_pool15_part_0193
    gPool8p15_pool15_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0196 : BasePool := (.node gPool8p15_pool15_part_0192
    gPool8p15_pool15_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0197 : BasePool := (.leaf ⟨((9005, -2600, -3500), (4360,
    5333, 7256), (-20, -8056, 5933)),
    4, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0198 : BasePool := (.leaf ⟨((-1305, 2610, -9570), (7830,
    -5655, -2610), (-6090, -7830, -1305)), 0,
    0, 4, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0199 : BasePool := (.node gPool8p15_pool15_part_0197
    gPool8p15_pool15_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0200 : BasePool := (.leaf ⟨((-5655, -7830, 2610), (-2610,
    -1305, -9570), (7830, -6090, -1305)),
    0, 0, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0201 : BasePool := (.leaf ⟨((-7685, -6380, 580), (580,
    -1595, -9860), (6380, -7540, 1595)), 1, 0,
    2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0202 : BasePool := (.node gPool8p15_pool15_part_0200
    gPool8p15_pool15_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0203 : BasePool := (.node gPool8p15_pool15_part_0199
    gPool8p15_pool15_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0204 : BasePool := (.node gPool8p15_pool15_part_0196
    gPool8p15_pool15_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0205 : BasePool := (.leaf ⟨((8845, 580, -4640), (580,
    9715,
    2320), (4640, -2320,
    8555)), 1, 0, 15, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0206 : BasePool := (.leaf ⟨((-3795, 8280, -4140), (8280,
    1035, -5520), (-4140, -5520,
    -7245)), 0, 0, 0, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0207 : BasePool := (.node gPool8p15_pool15_part_0205
    gPool8p15_pool15_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0208 : BasePool := (.leaf ⟨((7245, -5520, 4140), (6624,
    7245, -1932), (-1932,
    4140, 8901)), 0, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0209 : BasePool := (.leaf ⟨((9545, -1610, 2530), (2530,
    8855, -3910), (-1610, 4370,
    8855)), 4, 0, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0210 : BasePool := (.node gPool8p15_pool15_part_0208
    gPool8p15_pool15_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0211 : BasePool := (.node gPool8p15_pool15_part_0207
    gPool8p15_pool15_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0212 : BasePool := (.leaf ⟨((1495, 5750, -8050), (8050,
    4025, 4370), (5750,
    -7130, -4025)), 4, 0, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0213 : BasePool := (.leaf ⟨((-1495, -9890, -230), (-8050,
    1081, 5842), (-5750, 1058,
    -8119)), 4, 6, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0214 : BasePool := (.node gPool8p15_pool15_part_0212
    gPool8p15_pool15_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0215 : BasePool := (.leaf ⟨((-5895, -7830, 2010), (4710,
    -1305, 8730), (-6570,
    6090, 4455)), 0, 0, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0216 : BasePool := (.leaf ⟨((-1495, -230, 9890), (-5750,
    -8119, -1058), (8050, -5842,
    1081)), 3, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0217 : BasePool := (.node gPool8p15_pool15_part_0215
    gPool8p15_pool15_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0218 : BasePool := (.node gPool8p15_pool15_part_0214
    gPool8p15_pool15_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0219 : BasePool := (.node gPool8p15_pool15_part_0211
    gPool8p15_pool15_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0220 : BasePool := (.node gPool8p15_pool15_part_0204
    gPool8p15_pool15_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0221 : BasePool := (.leaf ⟨((725, 9880, -1400), (5800,
    725,
    8120), (8120, -1400, -5675)), 4, 0, 2, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0222 : BasePool := (.leaf ⟨((7545, 6570, 90), (2610,
    -2871,
    -9222),
    (-6030, 6978, -3879)), 0, 6, 18, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0223 : BasePool := (.node gPool8p15_pool15_part_0221
    gPool8p15_pool15_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0224 : BasePool := (.leaf ⟨((3225, 9450, 630), (9450,
    -3255,
    450),
    (630, 450, -9975)), 0, 0, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0225 : BasePool := (.leaf ⟨((7545, -6390, -1530), (6570,
    7305, 1890), (-90,
    -2430, 9705)), 0, 0, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0226 : BasePool := (.node gPool8p15_pool15_part_0224
    gPool8p15_pool15_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0227 : BasePool := (.node gPool8p15_pool15_part_0223
    gPool8p15_pool15_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0228 : BasePool := (.leaf ⟨((-5655, 7290, -3870), (-7830,
    -3255,
    5310), (2610, 6030, 7545)), 0, 0, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0229 : BasePool := (.leaf ⟨((-855, 9330, -3510), (8910,
    2295, 3930),
    (4470, -2790, -8505)), 0, 0, 19, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0230 : BasePool := (.node gPool8p15_pool15_part_0228
    gPool8p15_pool15_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0231 : BasePool := (.leaf ⟨((-5845, -4840, -6520), (1960,
    6955,
    -6920), (7880, -5320, -3115)), 1, 0, 9, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0232 : BasePool := (.leaf ⟨((1805, -2780, 9440), (-5380,
    -8315,
    -1420), (8240, -4820, -2995)), 3, 0, 3, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0233 : BasePool := (.node gPool8p15_pool15_part_0231
    gPool8p15_pool15_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0234 : BasePool := (.node gPool8p15_pool15_part_0230
    gPool8p15_pool15_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0235 : BasePool := (.node gPool8p15_pool15_part_0227
    gPool8p15_pool15_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0236 : BasePool := (.leaf ⟨((-5845, 3160,
    -7480), (-40, 9205, 3920), (8120, 2320, -5365)), 3, 0, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0237 : BasePool := (.leaf ⟨((3879, -3630, 8478),
    (-8250, 2745, 4950), (-4122, -8910, -1929)), 0, 3, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0238 : BasePool := (.node gPool8p15_pool15_part_0236
    gPool8p15_pool15_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0239 : BasePool := (.leaf ⟨((2985, -8730,
    3870), (-1602, -4455, -8814), (9414, 2010, -2727)), 0, 3, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0240 : BasePool := (.leaf ⟨((-3465, 9270,
    -1470), (1746, -903, -9810), (-9222, -3654, -1305)), 0, 4, 2, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0241 : BasePool := (.node gPool8p15_pool15_part_0239
    gPool8p15_pool15_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0242 : BasePool := (.node gPool8p15_pool15_part_0238
    gPool8p15_pool15_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0243 : BasePool := (.leaf ⟨((-3255, -5310, 7830), (-2214,
    -7623, -6090), (9198, -3714, 1305)), 0, 4, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0244 : BasePool := (.leaf ⟨((-1305, 990, 9870), (3654,
    9303,
    -450), (-9222, 3546, -1575)), 0, 4, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0245 : BasePool := (.node gPool8p15_pool15_part_0243
    gPool8p15_pool15_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0246 : BasePool := (.leaf ⟨((5463, 8166, -1890), (5250,
    -1575, 8370), (6534, -5562, -5145)), 0, 4, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0247 : BasePool := (.leaf ⟨((6345, -6090, 4770), (7710,
    5481, -3258), (-630, 5742, 8169)), 0, 6, 6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0248 : BasePool := (.node gPool8p15_pool15_part_0246
    gPool8p15_pool15_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0249 : BasePool := (.node gPool8p15_pool15_part_0245
    gPool8p15_pool15_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0250 : BasePool := (.node gPool8p15_pool15_part_0242
    gPool8p15_pool15_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0251 : BasePool := (.node gPool8p15_pool15_part_0235
    gPool8p15_pool15_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0252 : BasePool := (.node gPool8p15_pool15_part_0220
    gPool8p15_pool15_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0253 : BasePool := (.node gPool8p15_pool15_part_0189
    gPool8p15_pool15_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0254 : BasePool := (.node gPool8p15_pool15_part_0126
    gPool8p15_pool15_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0255 : BasePool := (.leaf ⟨((-825, 9234, -3762), (-8550,
    1287, 5034),
    (5130, 3630, 7785)), 0, 6, 16, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0256 : BasePool := (.leaf ⟨((1575, -5562, 8166), (8370,
    5145, 1890), (-5250,
    6534, 5463)), 0, 6, 18, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0257 : BasePool := (.node gPool8p15_pool15_part_0255
    gPool8p15_pool15_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0258 : BasePool := (.leaf ⟨((8075, 1880, 5600), (2584,
    7405,
    -6212), (-5312,
    6460, 5491)), 1, 3, 7, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0259 : BasePool := (.leaf ⟨((-4883, -2456, 8380), (-8456,
    -1067, -5240), (2180,
    -9640, -1555)), 1, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0260 : BasePool := (.node gPool8p15_pool15_part_0258
    gPool8p15_pool15_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0261 : BasePool := (.node gPool8p15_pool15_part_0257
    gPool8p15_pool15_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0262 : BasePool := (.leaf ⟨((-7795, -5636, -2752),
    (-6020,
    7955,
    760), (1760, 2248, -9589)), 3, 6, 15, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0263 : BasePool := (.leaf ⟨((-6523, 7564, 580), (-836,
    -1477, 9860),
    (7540, 6380, 1595)), 4, 4, 18, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0264 : BasePool := (.node gPool8p15_pool15_part_0262
    gPool8p15_pool15_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0265 : BasePool := (.leaf ⟨((1305, -9222, -3654), (7830,
    -1305, 6090),
    (-6090, -3654, 7047)), 0, 6, 16, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0266 : BasePool := (.leaf ⟨((5075, -2552, 8236), (5800,
    -6061, -5452),
    (6380, 7540, -1595)), 4, 6, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0267 : BasePool := (.node gPool8p15_pool15_part_0265
    gPool8p15_pool15_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0268 : BasePool := (.node gPool8p15_pool15_part_0264
    gPool8p15_pool15_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0269 : BasePool := (.node gPool8p15_pool15_part_0261
    gPool8p15_pool15_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0270 : BasePool := (.leaf ⟨((3289, -5750, 7498),
    (9430, 1495, -2990), (598, 8050, 5911)), 1, 3, 0, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0271 : BasePool := (.leaf ⟨((2005, -5720, 7960), (-7720,
    4085, 4880), (-6040, -7120, -3595)), 1, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0272 : BasePool := (.node gPool8p15_pool15_part_0270
    gPool8p15_pool15_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0273 : BasePool := (.leaf ⟨((-1065, -9738, 2034),
    (-4770, 2295, 8490), (-8730, -66, -4887)), 0, 6, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0274 : BasePool := (.leaf ⟨((1305, 4158, 9006), (-7830,
    -5145, 3510), (6090, -7506, 2583)), 0, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0275 : BasePool := (.node gPool8p15_pool15_part_0273
    gPool8p15_pool15_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0276 : BasePool := (.node gPool8p15_pool15_part_0272
    gPool8p15_pool15_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0277 : BasePool := (.leaf ⟨((-7065, 1470,
    -6930), (-6930, -3465, 6330), (-1470, 9270, 3465)), 0, 0, 14, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0278 : BasePool := (.leaf ⟨((-2295, 8490,
    4770), (-7830, 1305, -6090), (-5790, -5130, 6345)), 0, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0279 : BasePool := (.node gPool8p15_pool15_part_0277
    gPool8p15_pool15_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0280 : BasePool := (.leaf ⟨((6601,
    -6118, 4370), (6118, 7751, 1610), (-4370, 1610, 8855)), 4, 4, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0281 : BasePool := (.leaf ⟨((-7795, -5680,
    2660), (6080, -7885, 980), (1540, 2380, 9595)), 1, 0, 14, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0282 : BasePool := (.node gPool8p15_pool15_part_0280
    gPool8p15_pool15_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0283 : BasePool := (.node gPool8p15_pool15_part_0279
    gPool8p15_pool15_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0284 : BasePool := (.node gPool8p15_pool15_part_0276
    gPool8p15_pool15_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0285 : BasePool := (.node gPool8p15_pool15_part_0269
    gPool8p15_pool15_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0286 : BasePool := (.leaf ⟨((1555, 680, 9860), (-680,
    9965,
    -580), (-9860, -580, 1595)), 4, 0, 16, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0287 : BasePool := (.leaf ⟨((855, -5358, 8406), (4470,
    -7335, -5130), (8910, 4194, 1767)), 0, 5, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0288 : BasePool := (.node gPool8p15_pool15_part_0286
    gPool8p15_pool15_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0289 : BasePool := (.leaf ⟨((-1575, 822, 9846), (-9870,
    -585, -1530), (450, -9954, 903)), 0, 5, 15, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0290 : BasePool := (.leaf ⟨((-7305,
    -1890, 6570), (-6570, 4599, -5982), (-1890, -8682, -4599)), 0, 6, 7, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0291 : BasePool := (.node gPool8p15_pool15_part_0289
    gPool8p15_pool15_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0292 : BasePool := (.node gPool8p15_pool15_part_0288
    gPool8p15_pool15_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0293 : BasePool := (.leaf ⟨((1907, 4700, 8624), (-9820,
    755,
    1760), (176, -8800, 4757)), 1, 3, 10, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0294 : BasePool := (.leaf ⟨((6125, 7880, -700), (824,
    245,
    9968), (7868, -6160, -499)), 1, 3, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0295 : BasePool := (.node gPool8p15_pool15_part_0293
    gPool8p15_pool15_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0296 : BasePool := (.leaf ⟨((3277, -5036, -8000), (8236,
    5677, -200), (4640, -6520, 6005)), 1, 4, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0297 : BasePool := (.leaf ⟨((8005, 5380, -2660), (5900,
    -7867, 1844), (-1100, -3044, -9467)), 1, 5, 22, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0298 : BasePool := (.node gPool8p15_pool15_part_0296
    gPool8p15_pool15_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0299 : BasePool := (.node gPool8p15_pool15_part_0295
    gPool8p15_pool15_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0300 : BasePool := (.node gPool8p15_pool15_part_0292
    gPool8p15_pool15_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0301 : BasePool := (.leaf ⟨((5645, -6656, 4892), (-4480,
    -7445, -4960), (6940, 608, -7181)), 3, 5,
    6, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0302 : BasePool := (.leaf ⟨((-9395, -3088, 1516), (-3440,
    8459, -4088), (-20, -4360, -9005)), 3, 5, 9,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0303 : BasePool := (.node gPool8p15_pool15_part_0301
    gPool8p15_pool15_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0304 : BasePool := (.leaf ⟨((-725, 7064, 7048), (-8120,
    -4525, 3700), (5800, -5452, 6061)), 3, 6, 3,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0305 : BasePool := (.leaf ⟨((-3115, 8584, 4088), (3880,
    5075, -7700), (-8680, -812, -4909)), 3, 6, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0306 : BasePool := (.node gPool8p15_pool15_part_0304
    gPool8p15_pool15_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0307 : BasePool := (.node gPool8p15_pool15_part_0303
    gPool8p15_pool15_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0308 : BasePool := (.leaf ⟨((3335, -9338, 1334), (6670,
    3335, 6670), (-6670, -1334, 7337)), 3, 6,
    0, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0309 : BasePool := (.leaf ⟨((1305, -9222, 3654), (7830,
    -1305, -6090), (6090, 3654, 7047)), 0, 5, 10, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0310 : BasePool := (.node gPool8p15_pool15_part_0308
    gPool8p15_pool15_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0311 : BasePool := (.leaf ⟨((-4205, 4060, -8120), (-4060,
    -8845, -2320), (-8120, 2320, 5365)), 1, 0, 24,
    0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0312 : BasePool := (.leaf ⟨((725, 9976, -232), (-8120,
    725,
    5800), (5800, -232, 8149)), 3, 5, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0313 : BasePool := (.node gPool8p15_pool15_part_0311
    gPool8p15_pool15_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0314 : BasePool := (.node gPool8p15_pool15_part_0310
    gPool8p15_pool15_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0315 : BasePool := (.node gPool8p15_pool15_part_0307
    gPool8p15_pool15_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0316 : BasePool := (.node gPool8p15_pool15_part_0300
    gPool8p15_pool15_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0317 : BasePool := (.node gPool8p15_pool15_part_0285
    gPool8p15_pool15_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0318 : BasePool := (.leaf ⟨((-5543, -5750, -6026),
    (-8326,
    4025, 3818), (230,
    7130, -7015)), 1, 3, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0319 : BasePool := (.leaf ⟨((-4025, -1334, -9062), (5750,
    7337, -3634), (7130,
    -6670, -2185)), 1, 5, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0320 : BasePool := (.node gPool8p15_pool15_part_0318
    gPool8p15_pool15_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0321 : BasePool := (.leaf ⟨((1305, 2610, 9570), (9570,
    -2871, -522), (2610,
    9222, -2871)), 0, 6, 19, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0322 : BasePool := (.leaf ⟨((5075, 2552, -8236), (-5800,
    -6061, -5452), (-6380,
    7540, -1595)), 1, 6, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0323 : BasePool := (.node gPool8p15_pool15_part_0321
    gPool8p15_pool15_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0324 : BasePool := (.node gPool8p15_pool15_part_0320
    gPool8p15_pool15_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0325 : BasePool := (.leaf ⟨((-8555, -2320, 4640), (2320,
    6293, 7424),
    (-4640, 7424, -4843)), 4, 5, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0326 : BasePool := (.leaf ⟨((3703, -9154, 1610), (8050,
    4025, 4370), (-4646,
    -322, 8855)), 4, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0327 : BasePool := (.node gPool8p15_pool15_part_0325
    gPool8p15_pool15_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0328 : BasePool := (.leaf ⟨((4025, 9154, 322), (8050,
    -3703,
    4646), (4370,
    -1610, -8855)), 4, 5, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0329 : BasePool := (.leaf ⟨((2185, 1702, -9614), (9430,
    2185, 2530), (2530, -9614,
    -1127)), 1, 5, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0330 : BasePool := (.node gPool8p15_pool15_part_0328
    gPool8p15_pool15_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0331 : BasePool := (.node gPool8p15_pool15_part_0327
    gPool8p15_pool15_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0332 : BasePool := (.node gPool8p15_pool15_part_0324
    gPool8p15_pool15_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0333 : BasePool := (.leaf ⟨((3595, -560, -9320), (-3440,
    9205,
    -1880), (8680, 3880, 3115)), 1, 0, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0334 : BasePool := (.leaf ⟨((-1035, 9384, -3312), (-8280,
    1035,
    5520), (5520, 3312, 7659)), 0, 6, 0, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0335 : BasePool := (.node gPool8p15_pool15_part_0333
    gPool8p15_pool15_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0336 : BasePool := (.leaf ⟨((-3255, -5310, 7830), (-6030,
    7545,
    2610), (-7290, -3870, -5655)), 0, 0, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0337 : BasePool := (.leaf ⟨((-965, -8380, 5380), (-9020,
    -1555,
    -4040), (4220, -5240, -7405)), 3, 0, 18, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0338 : BasePool := (.node gPool8p15_pool15_part_0336
    gPool8p15_pool15_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0339 : BasePool := (.node gPool8p15_pool15_part_0335
    gPool8p15_pool15_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0340 : BasePool := (.leaf ⟨((-4887, -5790, -6534),
    (7734, -6345, -162), (-4050, -5130, 7575)), 0, 3, 14, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0341 : BasePool := (.leaf ⟨((4887, 4050, 7734),
    (-6534, 7575, 162), (-5790, -5130, 6345)), 0, 3, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0342 : BasePool := (.node gPool8p15_pool15_part_0340
    gPool8p15_pool15_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0343 : BasePool := (.leaf ⟨((-279, 3870, 9222),
    (7830, -5655, 2610), (6222, 7290, -2871)), 0, 3, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0344 : BasePool := (.leaf ⟨((-1305, 8490, -5130), (9570,
    2439, 1602), (2610, -4698, -8439)), 0, 5, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0345 : BasePool := (.node gPool8p15_pool15_part_0343
    gPool8p15_pool15_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0346 : BasePool := (.node gPool8p15_pool15_part_0342
    gPool8p15_pool15_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0347 : BasePool := (.node gPool8p15_pool15_part_0339
    gPool8p15_pool15_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0348 : BasePool := (.node gPool8p15_pool15_part_0332
    gPool8p15_pool15_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0349 : BasePool := (.leaf ⟨((1477, -836, -9860), (7564,
    6523, 580), (6380, -7540, 1595)), 1, 4, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0350 : BasePool := (.leaf ⟨((8555,
    1760, 4880), (-4640, -1613, 8716), (2320, -9716, -563)), 1, 5, 9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0351 : BasePool := (.node gPool8p15_pool15_part_0349
    gPool8p15_pool15_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0352 : BasePool := (.leaf ⟨((-4435, -8588, -2584),
    (-7220,
    1709, 6712), (-5320, 4840, -6955)), 3, 5, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0353 : BasePool := (.leaf ⟨((9139, 980, -3952), (-4052,
    1235, -9064), (-400, 9880, 1525)), 4, 3, 10, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0354 : BasePool := (.node gPool8p15_pool15_part_0352
    gPool8p15_pool15_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0355 : BasePool := (.node gPool8p15_pool15_part_0351
    gPool8p15_pool15_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0356 : BasePool := (.leaf ⟨((3661, -8848, 2900), (5840,
    -245, -8120), (7252, 4664, 5075)), 4, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0357 : BasePool := (.leaf ⟨((6355, -232, 7724), (4360,
    -8149, -3832), (6380, 5800, -5075)), 4, 5, 2, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0358 : BasePool := (.node gPool8p15_pool15_part_0356
    gPool8p15_pool15_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0359 : BasePool := (.leaf ⟨((-5075, -3832, 7724), (5800,
    -8149, -232), (6380, 4360, 6355)), 4, 5, 11, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0360 : BasePool := (.leaf ⟨((-1675, 7168, -6776), (5600,
    6349, 5332), (8120, -2900, -5075)), 4, 5, 22, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0361 : BasePool := (.node gPool8p15_pool15_part_0359
    gPool8p15_pool15_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0362 : BasePool := (.node gPool8p15_pool15_part_0358
    gPool8p15_pool15_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0363 : BasePool := (.node gPool8p15_pool15_part_0355
    gPool8p15_pool15_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0364 : BasePool := (.leaf ⟨((-1305, 4710, -8730), (-7830,
    -5895, -2010), (-6090, 6570, 4455)), 0,
    0, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0365 : BasePool := (.leaf ⟨((5625, -4446, -6978), (4950,
    -4953, 7146), (-6630, -7470, -585)), 0, 5,
    24, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0366 : BasePool := (.node gPool8p15_pool15_part_0364
    gPool8p15_pool15_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0367 : BasePool := (.leaf ⟨((6395, 7220, 2660), (-6460,
    6917, -3244), (-4180, 356, 9083)), 1, 5,
    4, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0368 : BasePool := (.leaf ⟨((-5075, 2552, -8236), (8600,
    811, -5048), (-620, -9640, -2605)), 4, 6, 7,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0369 : BasePool := (.node gPool8p15_pool15_part_0367
    gPool8p15_pool15_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0370 : BasePool := (.node gPool8p15_pool15_part_0366
    gPool8p15_pool15_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0371 : BasePool := (.leaf ⟨((-2185, -6670, 7130), (-9430,
    3335, 230), (-2530, -6670,
    -7015)), 1, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0372 : BasePool := (.leaf ⟨((2871, -2610, 9222), (9570,
    1305, -2610), (-522, 9570, 2871)),
    0, 3, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0373 : BasePool := (.node gPool8p15_pool15_part_0371
    gPool8p15_pool15_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0374 : BasePool := (.leaf ⟨((1305, 9570, -2610), (-9918,
    1305, -174), (174, 2610, 9657)),
    0, 2, 18, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0375 : BasePool := (.leaf ⟨((-4205, -4060, 8120), (4060,
    -8845, -2320), (8120, 2320, 5365)), 4, 0,
    17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0376 : BasePool := (.node gPool8p15_pool15_part_0374
    gPool8p15_pool15_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0377 : BasePool := (.node gPool8p15_pool15_part_0373
    gPool8p15_pool15_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0378 : BasePool := (.node gPool8p15_pool15_part_0370
    gPool8p15_pool15_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0379 : BasePool := (.node gPool8p15_pool15_part_0363
    gPool8p15_pool15_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0380 : BasePool := (.node gPool8p15_pool15_part_0348
    gPool8p15_pool15_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0381 : BasePool := (.node gPool8p15_pool15_part_0317
    gPool8p15_pool15_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0382 : BasePool := (.leaf ⟨((5481, 5742, 6090), (2958,
    5481, -7830), (-7830, 6090, 1305)), 0, 4, 14, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0383 : BasePool := (.leaf ⟨((3335, 6670, 6670), (-230,
    -7015,
    7130), (9430, -2530, -2185)), 4, 0, 0, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0384 : BasePool := (.node gPool8p15_pool15_part_0382
    gPool8p15_pool15_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0385 : BasePool := (.leaf ⟨((5075, -2552, -8236), (5800,
    -6061, 5452), (-6380, -7540, -1595)), 3, 5, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0386 : BasePool := (.leaf ⟨((-5075, -8584, -812), (-8120,
    5075, -2900), (2900, -812, -9541)), 3, 5, 23, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0387 : BasePool := (.node gPool8p15_pool15_part_0385
    gPool8p15_pool15_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0388 : BasePool := (.node gPool8p15_pool15_part_0384
    gPool8p15_pool15_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0389 : BasePool := (.leaf ⟨((7685, -4292,
    -4756), (580, -6931, 7192), (-6380, -5800, -5075)), 3, 5, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0390 : BasePool := (.leaf ⟨((-493, -9860,
    -1624), (-580, -1595, 9860), (-9976, 580, -493)), 3, 2, 17, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0391 : BasePool := (.node gPool8p15_pool15_part_0389
    gPool8p15_pool15_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0392 : BasePool := (.leaf ⟨((1363, 8120,
    -5684), (8120, -4205, -4060), (-5684, -4060, -7163)), 3, 3, 11, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0393 : BasePool := (.leaf ⟨((-3277, -9164,
    2320), (-8236, 3973, 4060), (-4640, -580, -8845)), 4, 4, 24, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0394 : BasePool := (.node gPool8p15_pool15_part_0392
    gPool8p15_pool15_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0395 : BasePool := (.node gPool8p15_pool15_part_0391
    gPool8p15_pool15_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0396 : BasePool := (.node gPool8p15_pool15_part_0388
    gPool8p15_pool15_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0397 : BasePool := (.leaf ⟨((1305, -6090, 7830), (-7830,
    -5481, -2958), (6090, -5742, -5481)), 0, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0398 : BasePool := (.leaf ⟨((1305, -9570, -2610), (9810,
    855, 1770), (-1470, -2790, 9495)), 0, 0, 1, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0399 : BasePool := (.node gPool8p15_pool15_part_0397
    gPool8p15_pool15_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0400 : BasePool := (.leaf ⟨((3795, 1656, -9108), (-8280,
    -3795, -4140), (-4140, 9108, -69)), 0, 6, 0, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0401 : BasePool := (.leaf ⟨((4025, -9154, -322), (-8050,
    -3703, 4646), (-4370, -1610, -8855)), 1, 5, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0402 : BasePool := (.node gPool8p15_pool15_part_0400
    gPool8p15_pool15_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0403 : BasePool := (.node gPool8p15_pool15_part_0399
    gPool8p15_pool15_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0404 : BasePool := (.leaf ⟨((2185, -2530, 9430), (1058,
    -9545, -2806), (9706, 1610, -1817)), 3, 2, 0, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0405 : BasePool := (.leaf ⟨((-2185, 3634, -9062), (-6670,
    -7337, -1334), (-7130, 5750, 4025)), 4, 6, 0, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0406 : BasePool := (.node gPool8p15_pool15_part_0404
    gPool8p15_pool15_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0407 : BasePool := (.leaf ⟨((-6233, -6670, -4094), (7406,
    -3335, -5842), (2530, -6670, 7015)), 3, 2, 0,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0408 : BasePool := (.leaf ⟨((825, -5130, -8550), (-5130,
    -7575, 4050), (-8550, 4050, -3255)), 0, 0, 1,
    27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0409 : BasePool := (.node gPool8p15_pool15_part_0407
    gPool8p15_pool15_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0410 : BasePool := (.node gPool8p15_pool15_part_0406
    gPool8p15_pool15_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0411 : BasePool := (.node gPool8p15_pool15_part_0403
    gPool8p15_pool15_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0412 : BasePool := (.node gPool8p15_pool15_part_0396
    gPool8p15_pool15_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0413 : BasePool := (.leaf ⟨((-3255, -1890, 9270), (-8370,
    5145, -1890),
    (-4410, -8370, -3255)), 0, 0, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0414 : BasePool := (.leaf ⟨((-6615, 4470, -6030), (6570,
    7335, -1770),
    (3630, -5130, -7785)), 0, 0, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0415 : BasePool := (.node gPool8p15_pool15_part_0413
    gPool8p15_pool15_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0416 : BasePool := (.leaf ⟨((7685, 3980, -5020), (-6380,
    4045,
    -6560), (-580, 8240, 5645)), 1, 0, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0417 : BasePool := (.leaf ⟨((2995, 2320, -9260), (1280,
    -9715, -2020),
    (-9460, -580, -3205)), 1, 0, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0418 : BasePool := (.node gPool8p15_pool15_part_0416
    gPool8p15_pool15_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0419 : BasePool := (.node gPool8p15_pool15_part_0415
    gPool8p15_pool15_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0420 : BasePool := (.leaf ⟨((-5125, 6500, -5620), (5380,
    -2675, -8000), (-6700, -7120, -2125)), 1, 0, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0421 : BasePool := (.leaf ⟨((4795, -8260, 2980), (6940,
    5645, 4480), (-5380, -80, 8435)), 3, 0, 6, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0422 : BasePool := (.node gPool8p15_pool15_part_0420
    gPool8p15_pool15_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0423 : BasePool := (.leaf ⟨((-3255, 5310, -7830), (6030,
    7545, 2610), (7290, -3870, -5655)), 0, 0, 6, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0424 : BasePool := (.leaf ⟨((3225, -630, -9450), (-630,
    -9975,
    450), (-9450, 450, -3255)), 0, 0, 14, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0425 : BasePool := (.node gPool8p15_pool15_part_0423
    gPool8p15_pool15_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0426 : BasePool := (.node gPool8p15_pool15_part_0422
    gPool8p15_pool15_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0427 : BasePool := (.node gPool8p15_pool15_part_0419
    gPool8p15_pool15_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0428 : BasePool := (.leaf ⟨((-5625, 6630,
    -4950), (630, -5625, -8250), (-8250, -4950, 2745)), 0, 0, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0429 : BasePool := (.leaf ⟨((-1305, -4710,
    8730), (7830, -5895, -2010), (6090, 6570, 4455)), 0, 0, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0430 : BasePool := (.node gPool8p15_pool15_part_0428
    gPool8p15_pool15_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0431 : BasePool := (.leaf ⟨((-5145,
    -3510, 7830), (-7830, 5655, -2610), (-3510, -7470, -5655)), 0, 0, 22, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0432 : BasePool := (.leaf ⟨((825,
    -5130, 8550), (-5130, -7575, -4050), (8550, -4050, -3255)), 0, 0, 23, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0433 : BasePool := (.node gPool8p15_pool15_part_0431
    gPool8p15_pool15_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0434 : BasePool := (.node gPool8p15_pool15_part_0430
    gPool8p15_pool15_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0435 : BasePool := (.leaf ⟨((-3605, -5840, -7280),
    (-9040,
    245, 4280), (-2320, 8120, -5365)), 1, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0436 : BasePool := (.leaf ⟨((685, 9880, 1420), (5720,
    -1555,
    8060), (8180, 260, -5755)), 1, 0, 19, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0437 : BasePool := (.node gPool8p15_pool15_part_0435
    gPool8p15_pool15_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0438 : BasePool := (.leaf ⟨((9485, 2980, -1120), (-2180,
    8645, 4540), (2320, -4060, 8845)), 3, 0, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0439 : BasePool := (.leaf ⟨((2285, 4420, -8680), (-5380,
    8005, 2660), (8120, 4060, 4205)), 3, 0, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0440 : BasePool := (.node gPool8p15_pool15_part_0438
    gPool8p15_pool15_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0441 : BasePool := (.node gPool8p15_pool15_part_0437
    gPool8p15_pool15_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0442 : BasePool := (.node gPool8p15_pool15_part_0434
    gPool8p15_pool15_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0443 : BasePool := (.node gPool8p15_pool15_part_0427
    gPool8p15_pool15_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0444 : BasePool := (.node gPool8p15_pool15_part_0412
    gPool8p15_pool15_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0445 : BasePool := (.leaf ⟨((-3595, 7120, 6040), (-4880,
    4085, -7720), (-7960, -5720,
    2005)), 4, 0, 1, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0446 : BasePool := (.leaf ⟨((-855, 9570, -2790), (-7302,
    1305, 6714), (6786, 2610, 6873)),
    0, 2, 9, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0447 : BasePool := (.node gPool8p15_pool15_part_0445
    gPool8p15_pool15_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0448 : BasePool := (.leaf ⟨((-441, 4050, -9138), (-9270,
    3255, 1890), (3738, 8550, 3609)),
    0, 2, 9, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0449 : BasePool := (.leaf ⟨((-1305, -9870, -990), (9222,
    -1575, 3546), (-3654, -450, 9303)), 0, 2,
    9, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0450 : BasePool := (.node gPool8p15_pool15_part_0448
    gPool8p15_pool15_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0451 : BasePool := (.node gPool8p15_pool15_part_0447
    gPool8p15_pool15_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0452 : BasePool := (.leaf ⟨((8679, 4770, 1422), (2790,
    -2295, -9330), (-4122, 8490,
    -3321)), 0, 2, 11, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0453 : BasePool := (.leaf ⟨((-5577, 8190, -1386), (-7686,
    -4455, 4602), (3150, 3630,
    8775)), 0, 2, 11, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0454 : BasePool := (.node gPool8p15_pool15_part_0452
    gPool8p15_pool15_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0455 : BasePool := (.leaf ⟨((5415, -3870, 7470), (342,
    -8775, -4794), (8406, 2850,
    -4617)), 0, 2, 11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0456 : BasePool := (.leaf ⟨((2439, 150, 9702), (3090,
    -9495,
    -630), (9198, 3150, -2361)),
    0, 2, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0457 : BasePool := (.node gPool8p15_pool15_part_0455
    gPool8p15_pool15_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0458 : BasePool := (.node gPool8p15_pool15_part_0454
    gPool8p15_pool15_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0459 : BasePool := (.node gPool8p15_pool15_part_0451
    gPool8p15_pool15_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0460 : BasePool := (.leaf ⟨((-5415, -6930, -4770), (8298,
    -3465, -4386),
    (1386, -6330, 7623)), 0, 2, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0461 : BasePool := (.leaf ⟨((-5337, 6570, -5334), (-8334,
    -2985, 4662),
    (1470, 6930, 7065)), 0, 3, 1, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0462 : BasePool := (.node gPool8p15_pool15_part_0460
    gPool8p15_pool15_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0463 : BasePool := (.leaf ⟨((1305, 1470, 9810), (9222,
    3465,
    -1746),
    (-3654, 9270, -903)), 0, 3, 1, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0464 : BasePool := (.leaf ⟨((7545, -3870, -5310), (-3258,
    -9225, 2094),
    (-5706, 150, -8217)), 0, 3, 3, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0465 : BasePool := (.node gPool8p15_pool15_part_0463
    gPool8p15_pool15_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0466 : BasePool := (.node gPool8p15_pool15_part_0462
    gPool8p15_pool15_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0467 : BasePool := (.leaf ⟨((9639, -1530, -2202), (-1890,
    -9705, -1530), (-1902, 1890, -9639)), 0, 3, 3, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0468 : BasePool := (.leaf ⟨((-9495, -3066, -738), (-3090,
    9513, 234), (630, 450, -9975)), 0, 5, 11, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0469 : BasePool := (.node gPool8p15_pool15_part_0467
    gPool8p15_pool15_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0470 : BasePool := (.leaf ⟨((2295, 8910, 3930), (7830,
    -4089, 4698), (5790, 1998, -7911)), 0, 5, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0471 : BasePool := (.leaf ⟨((-8775, -42, -4806), (-3630,
    6615,
    6570), (3150, 7506, -5817)), 0, 5, 18, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0472 : BasePool := (.node gPool8p15_pool15_part_0470
    gPool8p15_pool15_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0473 : BasePool := (.node gPool8p15_pool15_part_0469
    gPool8p15_pool15_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0474 : BasePool := (.node gPool8p15_pool15_part_0466
    gPool8p15_pool15_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0475 : BasePool := (.node gPool8p15_pool15_part_0459
    gPool8p15_pool15_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0476 : BasePool := (.leaf ⟨((595,
    8680, -4940), (9880, -1235, -980), (-1460, -4820, -8645)), 1, 0, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0477 : BasePool := (.leaf ⟨((3245,
    -2600, -9100), (-2600, 9005, -3500), (9100, 3500, 2245)), 3, 0, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0478 : BasePool := (.node gPool8p15_pool15_part_0476
    gPool8p15_pool15_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0479 : BasePool := (.leaf ⟨((-3245, 5900, -7400), (-1100,
    -8005, -5900), (-9400, -1100, 3245)), 3, 0, 21, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0480 : BasePool := (.leaf ⟨((2995, -2320, 9260), (-1280,
    -9715, -2020), (9460, -580, -3205)), 4, 0, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0481 : BasePool := (.node gPool8p15_pool15_part_0479
    gPool8p15_pool15_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0482 : BasePool := (.node gPool8p15_pool15_part_0478
    gPool8p15_pool15_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0483 : BasePool := (.leaf ⟨((1555, -6460, -7480), (-6460,
    -6395, 4180), (-7480, 4180, -5165)), 4, 0, 18,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0484 : BasePool := (.leaf ⟨((3879, -90, 9222), (6030,
    -7545,
    -2610), (6978, 6570, -2871)), 0, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0485 : BasePool := (.node gPool8p15_pool15_part_0483
    gPool8p15_pool15_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0486 : BasePool := (.leaf ⟨((1575, 9870, -450), (-822,
    585,
    9954), (9846, -1530, 903)), 0, 2, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0487 : BasePool := (.leaf ⟨((-903, 450, -9954), (-9846,
    -1575, 822), (-1530, 9870, 585)), 0, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0488 : BasePool := (.node gPool8p15_pool15_part_0486
    gPool8p15_pool15_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0489 : BasePool := (.node gPool8p15_pool15_part_0485
    gPool8p15_pool15_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0490 : BasePool := (.node gPool8p15_pool15_part_0482
    gPool8p15_pool15_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0491 : BasePool := (.leaf ⟨((-5481, 8370, 42), (-7830,
    -5145, 3510), (2958, 1890, 9369)), 0, 2, 7,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0492 : BasePool := (.leaf ⟨((-7335, 1770, 6570), (498,
    -9495, 3114), (6786, 2610, 6873)), 0, 2, 9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0493 : BasePool := (.node gPool8p15_pool15_part_0491
    gPool8p15_pool15_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0494 : BasePool := (.leaf ⟨((2439, -6390, 7302), (-3870,
    -7545, -5310), (8898, -1530, -4311)), 0, 2, 11,
    24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0495 : BasePool := (.leaf ⟨((-9801, 2010, -18), (-930,
    -4455, 8910), (1782, 8730, 4551)), 0, 2, 17, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0496 : BasePool := (.node gPool8p15_pool15_part_0494
    gPool8p15_pool15_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0497 : BasePool := (.node gPool8p15_pool15_part_0493
    gPool8p15_pool15_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0498 : BasePool := (.leaf ⟨((2439, 8490, -4698), (9570,
    -1305, 2610), (1602, -5130, -8439)), 0, 2,
    24, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0499 : BasePool := (.leaf ⟨((231, -6570, 7542), (8190,
    4455,
    3630), (-5742, 6090, 5481)), 0, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0500 : BasePool := (.node gPool8p15_pool15_part_0498
    gPool8p15_pool15_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0501 : BasePool := (.leaf ⟨((-1305, 8730, -4710), (-9918,
    -1065, 774), (174, 4770, 8793)), 0, 3, 6, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0502 : BasePool := (.leaf ⟨((9657, 2010, 1674), (-174,
    -5895, 8082), (2610, -7830, -5655)), 0, 3, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0503 : BasePool := (.node gPool8p15_pool15_part_0501
    gPool8p15_pool15_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0504 : BasePool := (.node gPool8p15_pool15_part_0500
    gPool8p15_pool15_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0505 : BasePool := (.node gPool8p15_pool15_part_0497
    gPool8p15_pool15_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0506 : BasePool := (.node gPool8p15_pool15_part_0490
    gPool8p15_pool15_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0507 : BasePool := (.node gPool8p15_pool15_part_0475
    gPool8p15_pool15_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0508 : BasePool := (.node gPool8p15_pool15_part_0444
    gPool8p15_pool15_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0509 : BasePool := (.node gPool8p15_pool15_part_0381
    gPool8p15_pool15_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p15_pool15_part_0510 : BasePool := (.node gPool8p15_pool15_part_0254
    gPool8p15_pool15_part_0509)

/-- Generated certificate root. -/
noncomputable def pool15 : BasePool := gPool8p15_pool15_part_0510

theorem pool15_ok : poolValid 23 29 dirs23 dirs29 pool15 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
