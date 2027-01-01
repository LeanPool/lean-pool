/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable8

/-! # Quad Geo Pool8p95 -/

@[expose] public section

namespace Sun273568.Quad.Geo8
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool95` for the quad geo pool8p95 case. -/
noncomputable abbrev gPool8p95_pool95Part0000 : BasePool := (.leaf ⟨((-499, 2660, 9632), (-8932,
    4205, -1624), (-4480, -8680, 2165)), 1, 3, 14, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0001 : BasePool := (.leaf ⟨((-2871, -4878, 8250), (-522,
    8679, 4950), (-9570, 990, -2745)), 0, 1, 15, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0002 : BasePool := (.node gPool8p95_pool95Part0000
    gPool8p95_pool95Part0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0003 : BasePool := (.leaf ⟨((3853, -8996, 2080),
    (-4004, 403, 9160), (-8320, -4360, -3445)), 1, 1, 21, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0004 : BasePool := (.leaf ⟨((-4617, -7470, -4794),
    (-8406, 5415, -342), (2850, 3870, -8775)), 0, 3, 17, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0005 : BasePool := (.node gPool8p95_pool95Part0003
    gPool8p95_pool95Part0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0006 : BasePool := (.node gPool8p95_pool95Part0002
    gPool8p95_pool95Part0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0007 : BasePool := (.leaf ⟨((-1555,
    -9640, 2180), (-9512, 2059, 2320), (-2684, -1712, -9485)), 1, 1, 8, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0008 : BasePool := (.leaf ⟨((7405, 6724,
    232), (-5380, 6125, -5800), (-4040, 4168, 8149)), 1, 5, 18, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0009 : BasePool := (.node gPool8p95_pool95Part0007
    gPool8p95_pool95Part0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0010 : BasePool := (.leaf ⟨((-4235, 3616,
    -8312), (5120, 8525, 1100), (7480, -3788, -5459)), 1, 5, 20, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0011 : BasePool := (.leaf ⟨((7987, -5684,
    2000), (1484, -1363, -9800), (5840, 8120, -245)), 2, 1, 9, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0012 : BasePool := (.node gPool8p95_pool95Part0010
    gPool8p95_pool95Part0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0013 : BasePool := (.node gPool8p95_pool95Part0009
    gPool8p95_pool95Part0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0014 : BasePool := (.node gPool8p95_pool95Part0006
    gPool8p95_pool95Part0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0015 : BasePool := (.leaf ⟨((5515, -6080, 5720), (4448,
    -3661, -8180), (7064, 7052, 685)), 2, 1, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0016 : BasePool := (.leaf ⟨((-5075, 3880, 7700), (1624,
    9205, -3568), (-8468, -560, -5299)), 2, 2, 5, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0017 : BasePool := (.node gPool8p95_pool95Part0015
    gPool8p95_pool95Part0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0018 : BasePool := (.leaf ⟨((1907, 4700, -8624), (-9820,
    755, -1760), (-176, 8800, 4757)), 2, 2, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0019 : BasePool := (.leaf ⟨((-5075, 6508, -5656), (-2900,
    -7469, -5992), (-8120, -1400, 5675)), 2, 5, 17, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0020 : BasePool := (.node gPool8p95_pool95Part0018
    gPool8p95_pool95Part0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0021 : BasePool := (.node gPool8p95_pool95Part0017
    gPool8p95_pool95Part0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0022 : BasePool := (.leaf ⟨((-7483, 4156, -5180), (5644,
    -133, -8260), (-3500, -9100, -2245)), 4, 1, 4,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0023 : BasePool := (.leaf ⟨((-1267, -5156, -8480), (7844,
    4717, -4040), (6080, -7160, 3445)), 4, 1, 5, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0024 : BasePool := (.node gPool8p95_pool95Part0022
    gPool8p95_pool95Part0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0025 : BasePool := (.leaf ⟨((-8467, -4220, 3256), (5180,
    -7955, 3160), (1256, 4360, 8917)), 4, 3, 16, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0026 : BasePool := (.leaf ⟨((-6667, -7400, -944), (4760,
    -3245, -8180), (5744, -5900, 5683)), 4, 3, 19, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0027 : BasePool := (.node gPool8p95_pool95Part0025
    gPool8p95_pool95Part0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0028 : BasePool := (.node gPool8p95_pool95Part0024
    gPool8p95_pool95Part0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0029 : BasePool := (.node gPool8p95_pool95Part0021
    gPool8p95_pool95Part0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0030 : BasePool := (.node gPool8p95_pool95Part0014
    gPool8p95_pool95Part0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0031 : BasePool := (.leaf ⟨((-4045, 8980, -1760), (6380,
    4147, 6496), (6560, 1504,
    -7403)), 4, 5, 9, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0032 : BasePool := (.leaf ⟨((1287, -5034, 8550), (-3630,
    7785, 5130), (-9234, -3762,
    -825)), 0, 1, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0033 : BasePool := (.node gPool8p95_pool95Part0031
    gPool8p95_pool95Part0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0034 : BasePool := (.leaf ⟨((-2995, 9260, -2320), (6700,
    307, -7424), (-6800,
    -3776, -6293)), 1, 5, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0035 : BasePool := (.leaf ⟨((9901, -1420, -232), (332,
    685,
    9976), (-1400, -9880,
    725)), 4, 2, 15, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0036 : BasePool := (.node gPool8p95_pool95Part0034
    gPool8p95_pool95Part0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0037 : BasePool := (.node gPool8p95_pool95Part0033
    gPool8p95_pool95Part0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0038 : BasePool := (.leaf ⟨((5515, 4448, 7064), (-6080,
    -3661, 7052), (5720,
    -8180, 685)), 4, 5, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0039 : BasePool := (.leaf ⟨((2555, -4060, 8780), (-8468,
    3451, 4060), (-4676, -8468,
    -2555)), 1, 1, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0040 : BasePool := (.node gPool8p95_pool95Part0038
    gPool8p95_pool95Part0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0041 : BasePool := (.leaf ⟨((8053, -4640, 3704), (-4480,
    -8845, -1340), (3896,
    -580, -9197)), 2, 2, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0042 : BasePool := (.leaf ⟨((-2555, 4060, -8780), (-6860,
    -7163, -1316), (-6820,
    5684, 4613)), 1, 6, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0043 : BasePool := (.node gPool8p95_pool95Part0041
    gPool8p95_pool95Part0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0044 : BasePool := (.node gPool8p95_pool95Part0040
    gPool8p95_pool95Part0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0045 : BasePool := (.node gPool8p95_pool95Part0037
    gPool8p95_pool95Part0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0046 : BasePool := (.leaf ⟨((8555, 4880, -1760), (2320,
    -563,
    9716), (4640, -8716, -1613)), 2, 5, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0047 : BasePool := (.leaf ⟨((-2555, -2020, -9460),
    (-9580,
    -827,
    2764), (-1340, 9764, -1723)), 4, 5, 4, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0048 : BasePool := (.node gPool8p95_pool95Part0046
    gPool8p95_pool95Part0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0049 : BasePool := (.leaf ⟨((-7911, -4698, 3930), (1998,
    4089, 8910), (-5790, 7830, -2295)), 0, 1, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0050 : BasePool := (.leaf ⟨((8505, 4470, 2790), (1038,
    -6615,
    7434), (5166, -6030, -6087)), 0, 2, 24, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0051 : BasePool := (.node gPool8p95_pool95Part0049
    gPool8p95_pool95Part0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0052 : BasePool := (.node gPool8p95_pool95Part0048
    gPool8p95_pool95Part0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0053 : BasePool := (.leaf ⟨((2363, -9316, 2780),
    (9716, 2363, -340), (-340, 2780, 9605)), 1, 1, 13, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0054 : BasePool := (.leaf ⟨((-3595, 4880, -7960), (560,
    8627, 5036), (9320, 1364, -3373)), 1, 5, 6, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0055 : BasePool := (.node gPool8p95_pool95Part0053
    gPool8p95_pool95Part0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0056 : BasePool := (.leaf ⟨((2555, 1340, -9580), (9460,
    1723, 2764), (2020, -9764, -827)), 1, 5, 24, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0057 : BasePool := (.leaf ⟨((2125, -9632, 1676), (8000,
    2699,
    5368), (-5620, 200, 8275)), 2, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0058 : BasePool := (.node gPool8p95_pool95Part0056
    gPool8p95_pool95Part0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0059 : BasePool := (.node gPool8p95_pool95Part0055
    gPool8p95_pool95Part0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0060 : BasePool := (.node gPool8p95_pool95Part0052
    gPool8p95_pool95Part0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0061 : BasePool := (.node gPool8p95_pool95Part0045
    gPool8p95_pool95Part0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0062 : BasePool := (.node gPool8p95_pool95Part0030
    gPool8p95_pool95Part0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0063 : BasePool := (.leaf ⟨((-2765, 8404, -4672), (-4820,
    2995, 8240), (8320, 4528, 3221)), 2, 6, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0064 : BasePool := (.leaf ⟨((9205, -3160, 2320), (-3112,
    -9491, -580), (2384, -188, -9715)), 3, 1, 12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0065 : BasePool := (.node gPool8p95_pool95Part0063
    gPool8p95_pool95Part0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0066 : BasePool := (.leaf ⟨((493, 9860, 1624), (-7300,
    -755,
    6800), (6824, -1520, 7157)), 3, 2, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0067 : BasePool := (.leaf ⟨((365, 8488, 5284), (-6280,
    4309,
    -6488), (-7780, -3080, 5485)), 4, 5, 8, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0068 : BasePool := (.node gPool8p95_pool95Part0066
    gPool8p95_pool95Part0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0069 : BasePool := (.node gPool8p95_pool95Part0065
    gPool8p95_pool95Part0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0070 : BasePool := (.leaf ⟨((-3445, 9376, 568), (-8320,
    -2765, -4820), (-4360, -2132, 8749)), 4, 5, 24, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0071 : BasePool := (.leaf ⟨((3605, -7280, -5840), (5840,
    6643, -4676), (7280, -1724, 6643)), 4, 5, 19, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0072 : BasePool := (.node gPool8p95_pool95Part0070
    gPool8p95_pool95Part0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0073 : BasePool := (.leaf ⟨((-1397, 7480, -6496), (-4360,
    -6355, -6380), (-8896, 1940, 4147)), 2, 2, 17,
    1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0074 : BasePool := (.leaf ⟨((-2885, 8620, -4180), (9580,
    2605, -1240), (20, -4360, -9005)), 2, 0, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0075 : BasePool := (.node gPool8p95_pool95Part0073
    gPool8p95_pool95Part0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0076 : BasePool := (.node gPool8p95_pool95Part0072
    gPool8p95_pool95Part0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0077 : BasePool := (.node gPool8p95_pool95Part0069
    gPool8p95_pool95Part0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0078 : BasePool := (.leaf ⟨((6587, -5884, 4700), (-1684,
    -7237, -6700), (7340, 3620,
    -5755)), 1, 1, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0079 : BasePool := (.leaf ⟨((5701, -6860, -4532), (5468,
    -955, 8324), (-6140, -7220,
    3205)), 1, 2, 5, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0080 : BasePool := (.node gPool8p95_pool95Part0078
    gPool8p95_pool95Part0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0081 : BasePool := (.leaf ⟨((3563, 6800, 6416), (9040,
    -755,
    -4220), (-2384, 7300,
    -6413)), 1, 3, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0082 : BasePool := (.leaf ⟨((3853, -9104, 1540), (-6896,
    -3947, -6080), (6140, 1280,
    -7795)), 1, 4, 1, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0083 : BasePool := (.node gPool8p95_pool95Part0081
    gPool8p95_pool95Part0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0084 : BasePool := (.node gPool8p95_pool95Part0080
    gPool8p95_pool95Part0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0085 : BasePool := (.leaf ⟨((-3115, -8680, -3880),
    (-4088,
    4909, -7700),
    (8584, -812, -5075)), 1, 4, 21, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0086 : BasePool := (.leaf ⟨((-3259, -8788, 3500), (-8380,
    965, -5380), (4388,
    -4684, -7675)), 1, 4, 24, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0087 : BasePool := (.node gPool8p95_pool95Part0085
    gPool8p95_pool95Part0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0088 : BasePool := (.leaf ⟨((9715, -2204, 928), (-2020,
    -5485, 8120),
    (-1280, -8072, -5771)), 1, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0089 : BasePool := (.leaf ⟨((-5075, 7192, 4756), (200,
    -5419, 8408), (8620,
    4360, 2605)), 1, 5, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0090 : BasePool := (.node gPool8p95_pool95Part0088
    gPool8p95_pool95Part0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0091 : BasePool := (.node gPool8p95_pool95Part0087
    gPool8p95_pool95Part0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0092 : BasePool := (.node gPool8p95_pool95Part0084
    gPool8p95_pool95Part0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0093 : BasePool := (.node gPool8p95_pool95Part0077
    gPool8p95_pool95Part0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0094 : BasePool := (.leaf ⟨((6955, -6920, 1960),
    (-680, -3347, -9404), (7160, 6404, -2797)), 1, 6, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0095 : BasePool := (.leaf ⟨((3595, -2072, -9104),
    (-7960, -5779, -1828), (-4880, 7900, -3725)), 1, 6, 24, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0096 : BasePool := (.node gPool8p95_pool95Part0094
    gPool8p95_pool95Part0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0097 : BasePool := (.leaf ⟨((-6835, 7220,
    1120), (-5452, -6061, 5800), (4864, 3352, 8075)), 2, 1, 14, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0098 : BasePool := (.leaf ⟨((9677, -2464, -620),
    (-64, -2677, 9640), (-2540, -9320, -2605)), 2, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0099 : BasePool := (.node gPool8p95_pool95Part0097
    gPool8p95_pool95Part0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0100 : BasePool := (.node gPool8p95_pool95Part0096
    gPool8p95_pool95Part0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0101 : BasePool := (.leaf ⟨((-5485,
    -7780, -3080), (5284, -365, -8488), (6488, -6280, 4309)), 2, 2, 15, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0102 : BasePool := (.leaf ⟨((3731,
    -8680, 3292), (8792, 2165, -4256), (2980, 4480, 8435)), 2, 3, 14, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0103 : BasePool := (.node gPool8p95_pool95Part0101
    gPool8p95_pool95Part0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0104 : BasePool := (.leaf ⟨((-6989, 5452, 4640), (6860,
    3245, 6520), (2048, 7736, -6005)), 2, 4, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0105 : BasePool := (.leaf ⟨((1715,
    8780, 4480), (3892, -4781, 7880), (9056, 392, -4235)), 2, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0106 : BasePool := (.node gPool8p95_pool95Part0104
    gPool8p95_pool95Part0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0107 : BasePool := (.node gPool8p95_pool95Part0103
    gPool8p95_pool95Part0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0108 : BasePool := (.node gPool8p95_pool95Part0100
    gPool8p95_pool95Part0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0109 : BasePool := (.leaf ⟨((-493, -9976, 580), (5624,
    -757,
    -8240), (8260, -80, 5645)), 2, 4, 11, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0110 : BasePool := (.leaf ⟨((187, -9716, -2380), (9884,
    -187, 1540), (-1540, -2380, 9595)), 2, 4, 12, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0111 : BasePool := (.node gPool8p95_pool95Part0109
    gPool8p95_pool95Part0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0112 : BasePool := (.leaf ⟨((-1163, -4616, -8800), (-584,
    -8813, 4700), (-9920, 1060, 755)), 2, 4, 24, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0113 : BasePool := (.leaf ⟨((-1525, 1256, 9808), (9880,
    595,
    1460), (-400, 9908, -1331)), 2, 5, 4, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0114 : BasePool := (.node gPool8p95_pool95Part0112
    gPool8p95_pool95Part0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0115 : BasePool := (.node gPool8p95_pool95Part0111
    gPool8p95_pool95Part0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0116 : BasePool := (.leaf ⟨((-1805, 5380, 8240), (9220,
    3853, -496), (-3440, 7504, -5653)), 2, 5, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0117 : BasePool := (.leaf ⟨((-7405, 6296, -2372), (-6520,
    -5845, 4840), (1660, 5128, 8429)), 2, 5, 21, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0118 : BasePool := (.node gPool8p95_pool95Part0116
    gPool8p95_pool95Part0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0119 : BasePool := (.leaf ⟨((-9605, 2764, 452), (2780,
    9605,
    340), (-340, 452, -9989)), 2, 5, 24, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0120 : BasePool := (.leaf ⟨((9461, -1352, -2960), (-200,
    -9325, 3620), (-3248, -3364, -8845)), 4, 1, 18,
    9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0121 : BasePool := (.node gPool8p95_pool95Part0119
    gPool8p95_pool95Part0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0122 : BasePool := (.node gPool8p95_pool95Part0118
    gPool8p95_pool95Part0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0123 : BasePool := (.node gPool8p95_pool95Part0115
    gPool8p95_pool95Part0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0124 : BasePool := (.node gPool8p95_pool95Part0108
    gPool8p95_pool95Part0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0125 : BasePool := (.node gPool8p95_pool95Part0093
    gPool8p95_pool95Part0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0126 : BasePool := (.node gPool8p95_pool95Part0062
    gPool8p95_pool95Part0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0127 : BasePool := (.leaf ⟨((1421, -9860, 928), (8572,
    755,
    -5104), (4960, 1520, 8555)), 4, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0128 : BasePool := (.leaf ⟨((-2989, -7220, -6248), (4148,
    4915, -7664),
    (8600, -4880, 1525)), 4, 3, 5, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0129 : BasePool := (.node gPool8p95_pool95Part0127
    gPool8p95_pool95Part0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0130 : BasePool := (.leaf ⟨((-755, 4484, 8912), (-4220,
    7955, -4360),
    (-9040, -4088, 1291)), 4, 5, 21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0131 : BasePool := (.leaf ⟨((-2605, 8408, -4756), (-4360,
    -5419, -7192),
    (-8620, 200, 5075)), 1, 5, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0132 : BasePool := (.node gPool8p95_pool95Part0130
    gPool8p95_pool95Part0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0133 : BasePool := (.node gPool8p95_pool95Part0129
    gPool8p95_pool95Part0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0134 : BasePool := (.leaf ⟨((-3269, 6508, 6860), (-6020,
    4165,
    -6820), (-7292, -6356, 2555)), 2, 1, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0135 : BasePool := (.leaf ⟨((7885, -980, 6080), (-3116,
    7885, 5312),
    (-5312, -6080, 5909)), 2, 2, 18, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0136 : BasePool := (.node gPool8p95_pool95Part0134
    gPool8p95_pool95Part0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0137 : BasePool := (.leaf ⟨((725, 5800, -8120), (-7048,
    6061,
    3700), (7064, 5452, 4525)), 4, 1, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0138 : BasePool := (.leaf ⟨((3347, -9404, -680), (-6404,
    -2797, 7160),
    (-6920, -1960, -6955)), 4, 1, 6, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0139 : BasePool := (.node gPool8p95_pool95Part0137
    gPool8p95_pool95Part0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0140 : BasePool := (.node gPool8p95_pool95Part0136
    gPool8p95_pool95Part0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0141 : BasePool := (.node gPool8p95_pool95Part0133
    gPool8p95_pool95Part0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0142 : BasePool := (.leaf ⟨((3445, -8480, 4040),
    (8576, 4595, 2332), (-3832, 2660, 8851)), 2, 3, 21, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0143 : BasePool := (.leaf ⟨((-6005, 6520, 4640), (-7736,
    -3245, -5452), (-2048, -6860, 6989)), 2, 3, 20, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0144 : BasePool := (.node gPool8p95_pool95Part0142
    gPool8p95_pool95Part0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0145 : BasePool := (.leaf ⟨((3725, -4880, 7900),
    (-4304, 6635, 6128), (-8228, -5680, 371)), 4, 2, 13, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0146 : BasePool := (.leaf ⟨((5125, -5380, -6700),
    (-8396, -4795, -2572), (-1828, 6940, -6971)), 4, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0147 : BasePool := (.node gPool8p95_pool95Part0145
    gPool8p95_pool95Part0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0148 : BasePool := (.node gPool8p95_pool95Part0144
    gPool8p95_pool95Part0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0149 : BasePool := (.leaf ⟨((2125,
    7120, -6700), (-304, -6805, -7328), (-9772, 1760, -1229)), 2, 3, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0150 : BasePool := (.leaf ⟨((7163,
    6860, 1316), (-4060, 2555, 8780), (5684, -6820, 4613)), 1, 3, 10, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0151 : BasePool := (.node gPool8p95_pool95Part0149
    gPool8p95_pool95Part0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0152 : BasePool := (.leaf ⟨((1267,
    -7844, -6080), (5156, -4717, 7160), (-8480, -4040, 3445)), 1, 1, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0153 : BasePool := (.leaf ⟨((2005, 6040,
    7720), (9352, -3539, 340), (2936, 7148, -6355)), 1, 1, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0154 : BasePool := (.node gPool8p95_pool95Part0152
    gPool8p95_pool95Part0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0155 : BasePool := (.node gPool8p95_pool95Part0151
    gPool8p95_pool95Part0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0156 : BasePool := (.node gPool8p95_pool95Part0148
    gPool8p95_pool95Part0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0157 : BasePool := (.node gPool8p95_pool95Part0141
    gPool8p95_pool95Part0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0158 : BasePool := (.leaf ⟨((2675, -496, -9628), (7120,
    -6635, 2320), (-6500, -7472, -1421)), 1, 5, 1, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0159 : BasePool := (.leaf ⟨((-685, 332, -9976), (-1420,
    -9901, -232), (-9880, 1400, 725)), 1, 6, 19, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0160 : BasePool := (.node gPool8p95_pool95Part0158
    gPool8p95_pool95Part0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0161 : BasePool := (.leaf ⟨((-1595, 1732, 9724), (-7540,
    6149, -2332), (-6380, -7700, 325)), 1, 6, 19, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0162 : BasePool := (.leaf ⟨((7795, -1540, 6080), (2948,
    -7661, -5720), (5536, 6248, -5515)), 4, 1, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0163 : BasePool := (.node gPool8p95_pool95Part0161
    gPool8p95_pool95Part0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0164 : BasePool := (.node gPool8p95_pool95Part0160
    gPool8p95_pool95Part0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0165 : BasePool := (.leaf ⟨((8075, -4376, -3968), (1880,
    8275, -5300), (5600, 3532, 7501)), 4, 5,
    7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0166 : BasePool := (.leaf ⟨((8005, 5900, 1100), (-4060,
    3973, 8236), (4420, -7036, 5573)), 4, 6, 14,
    26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0167 : BasePool := (.node gPool8p95_pool95Part0165
    gPool8p95_pool95Part0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0168 : BasePool := (.leaf ⟨((6157, -7424, -2660), (-2176,
    -4843, 8480), (-7580, -4640, -4595)), 1,
    1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0169 : BasePool := (.leaf ⟨((6917, -6460, 3244), (7220,
    6395, -2660), (-356, 4180, 9083)), 2, 3, 9,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0170 : BasePool := (.node gPool8p95_pool95Part0168
    gPool8p95_pool95Part0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0171 : BasePool := (.node gPool8p95_pool95Part0167
    gPool8p95_pool95Part0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0172 : BasePool := (.node gPool8p95_pool95Part0164
    gPool8p95_pool95Part0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0173 : BasePool := (.leaf ⟨((1067, -9400, -3256), (280,
    -3245, 9460), (-9944, -1100,
    -83)), 1, 3, 9, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0174 : BasePool := (.leaf ⟨((-4499, -8540, 2632), (-8932,
    4205, -1624), (280, -3080,
    -9515)), 1, 3, 14, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0175 : BasePool := (.node gPool8p95_pool95Part0173
    gPool8p95_pool95Part0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0176 : BasePool := (.leaf ⟨((8075, 4376, 3968), (-1880,
    8275, -5300), (-5600,
    3532, 7501)), 1, 5, 2, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0177 : BasePool := (.leaf ⟨((-2803, 3620, 8896), (-4060,
    -8845, 2320), (8704, -2960,
    3947)), 2, 2, 2, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0178 : BasePool := (.node gPool8p95_pool95Part0176
    gPool8p95_pool95Part0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0179 : BasePool := (.node gPool8p95_pool95Part0175
    gPool8p95_pool95Part0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0180 : BasePool := (.leaf ⟨((365, 7580, 6520), (7396,
    -4595,
    4928), (6728,
    4640, -5771)), 2, 2, 15, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0181 : BasePool := (.leaf ⟨((-9205, 1880, -3440), (2776,
    9325, -2332), (2768,
    -3100, -9101)), 2, 2, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0182 : BasePool := (.node gPool8p95_pool95Part0180
    gPool8p95_pool95Part0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0183 : BasePool := (.leaf ⟨((2419, -3620, 9008), (9692,
    365,
    -2456), (560,
    9320, 3595)), 2, 3, 18, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0184 : BasePool := (.leaf ⟨((8045, 5852, -1064), (2660,
    -1939, 9448), (5320, -7880,
    -3115)), 2, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0185 : BasePool := (.node gPool8p95_pool95Part0183
    gPool8p95_pool95Part0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0186 : BasePool := (.node gPool8p95_pool95Part0182
    gPool8p95_pool95Part0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0187 : BasePool := (.node gPool8p95_pool95Part0179
    gPool8p95_pool95Part0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0188 : BasePool := (.node gPool8p95_pool95Part0172
    gPool8p95_pool95Part0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0189 : BasePool := (.node gPool8p95_pool95Part0157
    gPool8p95_pool95Part0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0190 : BasePool := (.leaf ⟨((-6853, -7004, 2020),
    (-1004, 3653, 9260), (-7220, 6140, -3205)), 4, 1, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0191 : BasePool := (.leaf ⟨((1427, 5020, 8536), (6940,
    5645, -4480), (-7064, 6560, -2677)), 4, 2, 20, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0192 : BasePool := (.node gPool8p95_pool95Part0190
    gPool8p95_pool95Part0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0193 : BasePool := (.leaf ⟨((1575, -9870, -450),
    (-9222, -1305, -3654), (3546, 990, -9303)), 0, 3, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0194 : BasePool := (.leaf ⟨((3205, -9260, 2020), (5212,
    -59, -8540), (7916, 3788, 4805)), 1, 1, 11, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0195 : BasePool := (.node gPool8p95_pool95Part0193
    gPool8p95_pool95Part0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0196 : BasePool := (.node gPool8p95_pool95Part0192
    gPool8p95_pool95Part0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0197 : BasePool := (.leaf ⟨((2939, 7052, -6460),
    (-3620, -5435, -7580), (-8852, 4564, 955)), 1, 1, 15, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0198 : BasePool := (.leaf ⟨((-7445, -6560, -1280),
    (2912, -1459, -9460), (6016, -7412, 2995)), 1, 1, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0199 : BasePool := (.node gPool8p95_pool95Part0197
    gPool8p95_pool95Part0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0200 : BasePool := (.leaf ⟨((-5333, 8056,
    -2600), (-7256, -5933, -3500), (-4360, 20, 9005)), 1, 1, 19, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0201 : BasePool := (.leaf ⟨((-1067, -8456,
    -5240), (-2456, -4883, 8380), (-9640, 2180, -1555)), 1, 1, 21, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0202 : BasePool := (.node gPool8p95_pool95Part0200
    gPool8p95_pool95Part0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0203 : BasePool := (.node gPool8p95_pool95Part0199
    gPool8p95_pool95Part0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0204 : BasePool := (.node gPool8p95_pool95Part0196
    gPool8p95_pool95Part0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0205 : BasePool := (.leaf ⟨((469, -3608, -9320), (200,
    -9325, 3620), (-9992, -356, -365)), 1, 1, 23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0206 : BasePool := (.leaf ⟨((-6061, -7948, 440), (-7540,
    5555, -3520), (2552, -2464, -9355)), 1, 1, 24, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0207 : BasePool := (.node gPool8p95_pool95Part0205
    gPool8p95_pool95Part0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0208 : BasePool := (.leaf ⟨((6733, -6740, -3056), (7340,
    5555, 3920), (-944, -4880, 8683)), 1, 2, 11, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0209 : BasePool := (.leaf ⟨((-2285, -9596, 1672), (-5380,
    2675, 8000), (-8120, 928, -5771)), 1, 5, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0210 : BasePool := (.node gPool8p95_pool95Part0208
    gPool8p95_pool95Part0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0211 : BasePool := (.node gPool8p95_pool95Part0207
    gPool8p95_pool95Part0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0212 : BasePool := (.leaf ⟨((-755, -4484, -8912), (4220,
    7955, -4360), (9040, -4088, 1291)), 1, 5, 20,
    20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0213 : BasePool := (.leaf ⟨((-3667, 6644, 6520), (-8756,
    -83, -4840), (-3160, -7480, 5845)), 2, 1, 4, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0214 : BasePool := (.node gPool8p95_pool95Part0212
    gPool8p95_pool95Part0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0215 : BasePool := (.leaf ⟨((7829, -928, 6160), (-2080,
    -9715, 1180), (5872, -2204, -7795)), 2, 1, 21, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0216 : BasePool := (.leaf ⟨((493, 8260, 5624), (-580,
    5645,
    -8240), (-9976, 80, 757)), 2, 2, 4, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0217 : BasePool := (.node gPool8p95_pool95Part0215
    gPool8p95_pool95Part0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0218 : BasePool := (.node gPool8p95_pool95Part0214
    gPool8p95_pool95Part0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0219 : BasePool := (.node gPool8p95_pool95Part0211
    gPool8p95_pool95Part0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0220 : BasePool := (.node gPool8p95_pool95Part0204
    gPool8p95_pool95Part0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0221 : BasePool := (.leaf ⟨((755, -9040, -4220), (-6800,
    -3563, 6416), (-7300, 2384,
    -6413)), 2, 5, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0222 : BasePool := (.leaf ⟨((1915, -9404, 2828), (20,
    2885,
    9580), (-9820, -1828, 571)), 2,
    5, 14, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0223 : BasePool := (.node gPool8p95_pool95Part0221
    gPool8p95_pool95Part0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0224 : BasePool := (.leaf ⟨((-8845, -3760, -2780), (2320,
    -8693, 4376), (-4060, 3224, 8557)),
    2, 5, 18, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0225 : BasePool := (.leaf ⟨((6835, 6448, -3436), (-7280,
    5611, -3952), (-620, 5200, 8525)), 2, 5,
    19, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0226 : BasePool := (.node gPool8p95_pool95Part0224
    gPool8p95_pool95Part0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0227 : BasePool := (.node gPool8p95_pool95Part0223
    gPool8p95_pool95Part0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0228 : BasePool := (.leaf ⟨((4165, 8092, -4156), (-2380,
    5381, 8092), (8780, -2380,
    4165)), 2, 6, 4, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0229 : BasePool := (.leaf ⟨((-3595, 4880, 7960), (560,
    8627,
    -5036), (-9320, -1364,
    -3373)), 2, 6, 20, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0230 : BasePool := (.node gPool8p95_pool95Part0228
    gPool8p95_pool95Part0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0231 : BasePool := (.leaf ⟨((595, -4940, -8680), (8780,
    4403, -1904), (4760,
    -7504, 4597)), 2, 6, 20, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0232 : BasePool := (.leaf ⟨((755, 4220, 9040), (7300,
    -6413,
    2384), (6800, 6416,
    -3563)), 2, 6, 24, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0233 : BasePool := (.node gPool8p95_pool95Part0231
    gPool8p95_pool95Part0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0234 : BasePool := (.node gPool8p95_pool95Part0230
    gPool8p95_pool95Part0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0235 : BasePool := (.node gPool8p95_pool95Part0227
    gPool8p95_pool95Part0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0236 : BasePool := (.leaf ⟨((-5243, -7780, 3476), (3700,
    -5755,
    -7300), (7676, -2540, 5893)), 4, 2, 3, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0237 : BasePool := (.leaf ⟨((-1331, 5120, 8492), (8992,
    4235, -1144),
    (-4180, 7480, -5165)), 4, 2, 7, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0238 : BasePool := (.node gPool8p95_pool95Part0236
    gPool8p95_pool95Part0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0239 : BasePool := (.leaf ⟨((4595, 3280, 8260), (7216,
    -6805, -1312),
    (5188, 6560, -5491)), 4, 2, 15, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0240 : BasePool := (.leaf ⟨((5675, -8120, -1400), (-5656,
    -5075, 6508),
    (-5992, -2900, -7469)), 4, 3, 11, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0241 : BasePool := (.node gPool8p95_pool95Part0239
    gPool8p95_pool95Part0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0242 : BasePool := (.node gPool8p95_pool95Part0238
    gPool8p95_pool95Part0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0243 : BasePool := (.leaf ⟨((9349, 3500, 668), (-3268,
    7675, 5524), (1420, -5380, 8315)), 4, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0244 : BasePool := (.leaf ⟨((-3245, 7736, -5452), (-6520,
    -6005,
    -4640), (-6860, 2048, 6989)), 4, 5, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0245 : BasePool := (.node gPool8p95_pool95Part0243
    gPool8p95_pool95Part0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0246 : BasePool := (.leaf ⟨((2675, -9104, 3172), (-7120,
    -4085, -5720), (6500, -728, -7571)), 4, 6, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0247 : BasePool := (.leaf ⟨((6355, 5972, 4904), (1940,
    -7379,
    6472), (7480, -3160, -5845)), 4, 6, 12, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0248 : BasePool := (.node gPool8p95_pool95Part0246
    gPool8p95_pool95Part0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0249 : BasePool := (.node gPool8p95_pool95Part0245
    gPool8p95_pool95Part0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0250 : BasePool := (.node gPool8p95_pool95Part0242
    gPool8p95_pool95Part0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0251 : BasePool := (.node gPool8p95_pool95Part0235
    gPool8p95_pool95Part0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0252 : BasePool := (.node gPool8p95_pool95Part0220
    gPool8p95_pool95Part0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0253 : BasePool := (.node gPool8p95_pool95Part0189
    gPool8p95_pool95Part0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0254 : BasePool := (.node gPool8p95_pool95Part0126
    gPool8p95_pool95Part0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0255 : BasePool := (.leaf ⟨((2675, 9628, 496), (6500,
    -1421,
    -7472), (-7120, 2320, -6635)), 4, 6, 19, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0256 : BasePool := (.leaf ⟨((4435, -7220, 5320), (8588,
    1709, -4840), (2584, 6712, 6955)), 1, 1, 15, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0257 : BasePool := (.node gPool8p95_pool95Part0255
    gPool8p95_pool95Part0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0258 : BasePool := (.leaf ⟨((6131, -6640, 4292), (7792,
    5995, -1856), (-1340, 4480, 8845)), 1, 3, 7, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0259 : BasePool := (.leaf ⟨((7685, 4220, 4820), (-4756,
    -1285, 8708), (4292, -8980, 1019)), 1, 3, 10, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0260 : BasePool := (.node gPool8p95_pool95Part0258
    gPool8p95_pool95Part0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0261 : BasePool := (.node gPool8p95_pool95Part0257
    gPool8p95_pool95Part0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0262 : BasePool := (.leaf ⟨((3445, 8320, 4360), (2080,
    3853,
    -8996), (-9160, 4004, -403)), 1, 5, 8, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0263 : BasePool := (.leaf ⟨((1805, -5312, 8284), (-640,
    8341, 5488), (-9820, -1520, 1165)), 4, 5, 4, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0264 : BasePool := (.node gPool8p95_pool95Part0262
    gPool8p95_pool95Part0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0265 : BasePool := (.leaf ⟨((8525, -2192, 4756), (-5200,
    -4619, 7192), (620, -8600, -5075)), 4, 6, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0266 : BasePool := (.leaf ⟨((9541, -812, -2900), (-1540,
    -9595, -2380), (-2588, 2716, -9275)), 1, 1, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0267 : BasePool := (.node gPool8p95_pool95Part0265
    gPool8p95_pool95Part0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0268 : BasePool := (.node gPool8p95_pool95Part0264
    gPool8p95_pool95Part0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0269 : BasePool := (.node gPool8p95_pool95Part0261
    gPool8p95_pool95Part0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0270 : BasePool := (.leaf ⟨((-8845, -1828, 4304), (4060,
    -7571, 5128), (2320, 6280, 7435)), 1, 6,
    18, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0271 : BasePool := (.leaf ⟨((-2059, -9712, -1240), (2320,
    -1715, 9580), (-9512, 1684, 2605)), 1, 1, 14,
    29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0272 : BasePool := (.node gPool8p95_pool95Part0270
    gPool8p95_pool95Part0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0273 : BasePool := (.leaf ⟨((-3245, 9100, 2600), (-7540,
    -4147, 5104), (5720, -304, 8203)), 2, 5,
    11, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0274 : BasePool := (.leaf ⟨((-59, -580, -9988), (6388,
    7685,
    -484), (7700, -6380, 325)), 4, 3, 15, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0275 : BasePool := (.node gPool8p95_pool95Part0273
    gPool8p95_pool95Part0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0276 : BasePool := (.node gPool8p95_pool95Part0272
    gPool8p95_pool95Part0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0277 : BasePool := (.leaf ⟨((-1363, 1960, -9716), (8120,
    5845, 40), (5684, -7880, -2387)), 4, 3,
    24, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0278 : BasePool := (.leaf ⟨((1165, 8768, 4676), (-9920,
    1301, 32), (-580, -4640, 8845)), 4, 6, 23, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0279 : BasePool := (.node gPool8p95_pool95Part0277
    gPool8p95_pool95Part0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0280 : BasePool := (.leaf ⟨((2387, -5684, -7880), (-9716,
    -1363, -1960), (40, 8120, -5845)), 4, 1, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0281 : BasePool := (.leaf ⟨((-6805, -6752, -2864),
    (-4640,
    6989, -5452), (5680, -2380, -7885)), 4, 6, 9, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0282 : BasePool := (.node gPool8p95_pool95Part0280
    gPool8p95_pool95Part0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0283 : BasePool := (.node gPool8p95_pool95Part0279
    gPool8p95_pool95Part0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0284 : BasePool := (.node gPool8p95_pool95Part0276
    gPool8p95_pool95Part0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0285 : BasePool := (.node gPool8p95_pool95Part0269
    gPool8p95_pool95Part0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0286 : BasePool := (.leaf ⟨((-755, -6800, 7300), (1520,
    7157, 6824), (-9860, 1624,
    493)), 1, 6, 5, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0287 : BasePool := (.leaf ⟨((-3461, -7748, -5300),
    (-7340,
    5755, -3620), (5852, 2636,
    -7675)), 1, 1, 20, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0288 : BasePool := (.node gPool8p95_pool95Part0286
    gPool8p95_pool95Part0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0289 : BasePool := (.leaf ⟨((5515, -7064, -4448), (-5720,
    685, -8180), (6080,
    7052, -3661)), 1, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0290 : BasePool := (.leaf ⟨((-4805, -8540, -2020),
    (-3788,
    -59, 9260), (-7916,
    5212, -3205)), 2, 1, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0291 : BasePool := (.node gPool8p95_pool95Part0289
    gPool8p95_pool95Part0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0292 : BasePool := (.node gPool8p95_pool95Part0288
    gPool8p95_pool95Part0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0293 : BasePool := (.leaf ⟨((-1747, -9580, 2296), (8660,
    -2605,
    -4280), (4696, 1240, 8747)), 2, 3, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0294 : BasePool := (.leaf ⟨((7675, -700, 6380), (428,
    9979,
    580),
    (-6404, -172, 7685)), 4, 1, 23, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0295 : BasePool := (.node gPool8p95_pool95Part0293
    gPool8p95_pool95Part0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0296 : BasePool := (.leaf ⟨((-955, -8324, -5468), (7220,
    3205,
    -6140), (6860, -4532, 5701)), 4, 6, 16, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0297 : BasePool := (.leaf ⟨((1723, -9460, -2764), (-1340,
    2555,
    -9580), (9764, 2020, -827)), 4, 3, 8, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0298 : BasePool := (.node gPool8p95_pool95Part0296
    gPool8p95_pool95Part0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0299 : BasePool := (.node gPool8p95_pool95Part0295
    gPool8p95_pool95Part0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0300 : BasePool := (.node gPool8p95_pool95Part0292
    gPool8p95_pool95Part0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0301 : BasePool := (.leaf ⟨((-2261, -6248,
    7480), (7480, -6035, -2780), (6248, 4964, 6035)), 1, 1, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0302 : BasePool := (.leaf ⟨((-557, -4376, 8980),
    (6776, 6443, 3560), (-7340, 6280, 2605)), 1, 1, 18, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0303 : BasePool := (.node gPool8p95_pool95Part0301
    gPool8p95_pool95Part0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0304 : BasePool := (.leaf ⟨((9205, 3880, -560),
    (-1624, 5075, 8468), (3568, -7700, 5299)), 1, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0305 : BasePool := (.leaf ⟨((307, 6700, -7424), (9260,
    -2995, -2320), (-3776, -6800, -6293)), 1, 2, 4, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0306 : BasePool := (.node gPool8p95_pool95Part0304
    gPool8p95_pool95Part0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0307 : BasePool := (.node gPool8p95_pool95Part0303
    gPool8p95_pool95Part0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0308 : BasePool := (.leaf ⟨((9715, 580,
    2320), (-956, -7955, 5992), (2192, -6040, -7669)), 1, 2, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0309 : BasePool := (.leaf ⟨((403, -4004, 9160),
    (-8996, 3853, 2080), (-4360, -8320, -3445)), 1, 4, 10, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0310 : BasePool := (.node gPool8p95_pool95Part0308
    gPool8p95_pool95Part0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0311 : BasePool := (.leaf ⟨((-499, 9632,
    2660), (-4480, 2165, -8680), (-8932, -1624, 4205)), 1, 4, 10, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0312 : BasePool := (.leaf ⟨((9797, -196,
    -2020), (-596, -9797, -1940), (-1940, 2020, -9605)), 1, 4, 14, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0313 : BasePool := (.node gPool8p95_pool95Part0311
    gPool8p95_pool95Part0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0314 : BasePool := (.node gPool8p95_pool95Part0310
    gPool8p95_pool95Part0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0315 : BasePool := (.node gPool8p95_pool95Part0307
    gPool8p95_pool95Part0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0316 : BasePool := (.node gPool8p95_pool95Part0300
    gPool8p95_pool95Part0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0317 : BasePool := (.node gPool8p95_pool95Part0285
    gPool8p95_pool95Part0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0318 : BasePool := (.leaf ⟨((7099, 2068, -6740), (3100,
    7675, 5620), (6332, -6076, 4805)), 1, 4,
    20, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0319 : BasePool := (.leaf ⟨((1925, -8932, 4076), (-2900,
    3451, 8932), (-9380, -2900, -1925)), 1, 6, 9,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0320 : BasePool := (.node gPool8p95_pool95Part0318
    gPool8p95_pool95Part0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0321 : BasePool := (.leaf ⟨((-8149, -232, 5800), (4040,
    -7405, 5380), (4168, 6724, 6125)), 2, 1, 17,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0322 : BasePool := (.leaf ⟨((9677, 2036, -1520), (1036,
    -8627, -4960), (-2320, 4640, -8555)), 2, 1, 22,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0323 : BasePool := (.node gPool8p95_pool95Part0321
    gPool8p95_pool95Part0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0324 : BasePool := (.node gPool8p95_pool95Part0320
    gPool8p95_pool95Part0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0325 : BasePool := (.leaf ⟨((1067, -9400, 3256), (280,
    -3245, -9460), (9944, 1100, -83)), 2,
    2, 15, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0326 : BasePool := (.leaf ⟨((-7181, -4892, -4960),
    (-6940,
    5645, 4480), (608, 6656, -7445)), 2, 4, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0327 : BasePool := (.node gPool8p95_pool95Part0325
    gPool8p95_pool95Part0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0328 : BasePool := (.leaf ⟨((-3541, -6712, 6520), (7720,
    -6035, -2020), (5288, 4316, 7315)), 2, 4,
    11, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0329 : BasePool := (.leaf ⟨((955, 9820, -1660), (-620,
    1723,
    9836), (9940, -836, 773)), 2, 6, 4, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0330 : BasePool := (.node gPool8p95_pool95Part0328
    gPool8p95_pool95Part0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0331 : BasePool := (.node gPool8p95_pool95Part0327
    gPool8p95_pool95Part0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0332 : BasePool := (.node gPool8p95_pool95Part0324
    gPool8p95_pool95Part0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0333 : BasePool := (.leaf ⟨((5845, -7016, 4088), (-8120,
    -5075, 2900), (40, -5012, -8659)),
    2, 6, 18, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0334 : BasePool := (.leaf ⟨((4805, -3508, 8044), (4060,
    9019, 1508), (-7780, 2540, 5755)), 2, 6,
    20, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0335 : BasePool := (.node gPool8p95_pool95Part0333
    gPool8p95_pool95Part0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0336 : BasePool := (.leaf ⟨((3245, -8840, 3380), (-8008,
    -4469, -4000), (5044, -1408, -8525)),
    3, 1, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0337 : BasePool := (.leaf ⟨((-8891, -4588, -20), (-1340,
    2555, 9580), (-4388, 8516, -2885)), 3, 1,
    18, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0338 : BasePool := (.node gPool8p95_pool95Part0336
    gPool8p95_pool95Part0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0339 : BasePool := (.node gPool8p95_pool95Part0335
    gPool8p95_pool95Part0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0340 : BasePool := (.leaf ⟨((1861, -8452, 5020), (8180,
    4165, 3980), (-5452, 3364,
    7685)), 3, 1, 21, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0341 : BasePool := (.leaf ⟨((-6125, 7880, 700), (7784,
    5845,
    2312), (1412, 1960, -9709)),
    3, 2, 4, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0342 : BasePool := (.node gPool8p95_pool95Part0340
    gPool8p95_pool95Part0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0343 : BasePool := (.leaf ⟨((5611, -5200, 6448), (3952,
    8525, 3436), (-7280, 620, 6835)),
    3, 2, 19, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0344 : BasePool := (.leaf ⟨((-7181, -6940, -608), (-4892,
    5645, -6656), (4960, -4480, -7445)), 3,
    2, 23, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0345 : BasePool := (.node gPool8p95_pool95Part0343
    gPool8p95_pool95Part0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0346 : BasePool := (.node gPool8p95_pool95Part0342
    gPool8p95_pool95Part0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0347 : BasePool := (.node gPool8p95_pool95Part0339
    gPool8p95_pool95Part0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0348 : BasePool := (.node gPool8p95_pool95Part0332
    gPool8p95_pool95Part0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0349 : BasePool := (.leaf ⟨((1595, 7540, 6380), (1732,
    6149,
    -7700),
    (-9724, 2332, -325)), 3, 4, 15, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0350 : BasePool := (.leaf ⟨((-8525, -4000, -3380),
    (-4448,
    8939, 640),
    (2764, 2048, -9395)), 3, 4, 20, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0351 : BasePool := (.node gPool8p95_pool95Part0349
    gPool8p95_pool95Part0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0352 : BasePool := (.leaf ⟨((8435, 4480, 2980), (-4352,
    8939,
    -1120), (-3164, -352, 9485)), 4, 1, 7, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0353 : BasePool := (.leaf ⟨((-499, -9632, -2660), (4480,
    2165,
    -8680), (8932, -1624, 4205)), 4, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0354 : BasePool := (.node gPool8p95_pool95Part0352
    gPool8p95_pool95Part0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0355 : BasePool := (.node gPool8p95_pool95Part0351
    gPool8p95_pool95Part0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0356 : BasePool := (.leaf ⟨((-7315, 6820, 280),
    (-6428, -7021, 3080), (2296, 2072, 9515)), 4, 4, 9, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0357 : BasePool := (.leaf ⟨((-2555, -9460, -2020),
    (-9572, 2171, 1940), (-1396, 2428, -9605)), 4, 4, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0358 : BasePool := (.node gPool8p95_pool95Part0356
    gPool8p95_pool95Part0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0359 : BasePool := (.leaf ⟨((6355, 7316,
    -2488), (-4820, 1235, -8680), (-6040, 6712, 4309)), 4, 6, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0360 : BasePool := (.leaf ⟨((5893, -3476,
    7300), (-7676, -5243, 3700), (2540, -7780, -5755)), 1, 1, 11, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0361 : BasePool := (.node gPool8p95_pool95Part0359
    gPool8p95_pool95Part0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0362 : BasePool := (.node gPool8p95_pool95Part0358
    gPool8p95_pool95Part0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0363 : BasePool := (.node gPool8p95_pool95Part0355
    gPool8p95_pool95Part0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0364 : BasePool := (.leaf ⟨((4595, -2332, 8576), (-2660,
    8851, 3832), (-8480, -4040, 3445)), 1, 6, 9, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0365 : BasePool := (.leaf ⟨((3643, -4676, 8060), (-6476,
    -7493, -1420), (6700, -4700, -5755)), 2, 1, 14, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0366 : BasePool := (.node gPool8p95_pool95Part0364
    gPool8p95_pool95Part0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0367 : BasePool := (.leaf ⟨((-245, -200, -10000), (-7480,
    -6637, 316), (-6640, 7484, 13)), 2, 6, 4, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0368 : BasePool := (.leaf ⟨((7315, -280, -6820), (-5528,
    5621, -6160), (4004, 8272, 3955)), 4, 1, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0369 : BasePool := (.node gPool8p95_pool95Part0367
    gPool8p95_pool95Part0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0370 : BasePool := (.node gPool8p95_pool95Part0366
    gPool8p95_pool95Part0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0371 : BasePool := (.leaf ⟨((-1915, -9820, -20), (-2828,
    571, -9580), (9404, -1828, -2885)), 2, 1, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0372 : BasePool := (.leaf ⟨((8837, -4684, 260), (2884,
    4987,
    -8180), (3700, 7300, 5755)), 1, 1, 17, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0373 : BasePool := (.node gPool8p95_pool95Part0371
    gPool8p95_pool95Part0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0374 : BasePool := (.leaf ⟨((2605, 5932, 7624), (-7340,
    6349, -2432), (-6280, -4960, 6005)), 1, 6, 18,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0375 : BasePool := (.leaf ⟨((7661, 6248, 1540), (5720,
    -5515, -6080), (-2948, 5536, -7795)), 2, 1, 16,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0376 : BasePool := (.node gPool8p95_pool95Part0374
    gPool8p95_pool95Part0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0377 : BasePool := (.node gPool8p95_pool95Part0373
    gPool8p95_pool95Part0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0378 : BasePool := (.node gPool8p95_pool95Part0370
    gPool8p95_pool95Part0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0379 : BasePool := (.node gPool8p95_pool95Part0363
    gPool8p95_pool95Part0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0380 : BasePool := (.node gPool8p95_pool95Part0348
    gPool8p95_pool95Part0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0381 : BasePool := (.node gPool8p95_pool95Part0317
    gPool8p95_pool95Part0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0382 : BasePool := (.leaf ⟨((-9491, -188, 3160), (-580,
    -9715, -2320), (3112, -2384, 9205)), 1, 1, 15, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0383 : BasePool := (.leaf ⟨((4019, 8492, -3440), (-4820,
    -1235, -8680), (-7792, 5144, 3595)), 2, 1, 2, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0384 : BasePool := (.node gPool8p95_pool95Part0382
    gPool8p95_pool95Part0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0385 : BasePool := (.leaf ⟨((187, 2380, 9716), (1540,
    9595, -2380), (-9884, 1540, -187)), 2, 2, 16, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0386 : BasePool := (.leaf ⟨((469, -9320, -3608), (9992,
    365,
    356), (-200, -3620, 9325)), 1, 2, 5, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0387 : BasePool := (.node gPool8p95_pool95Part0385
    gPool8p95_pool95Part0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0388 : BasePool := (.node gPool8p95_pool95Part0384
    gPool8p95_pool95Part0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0389 : BasePool := (.leaf ⟨((-5491, 6560, -5188),
    (1312, 6805, 7216), (8260, 3280, -4595)), 1, 2, 7, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0390 : BasePool := (.leaf ⟨((-5333, -2600, 8056), (4360,
    -9005, -20), (7256, 3500, 5933)), 1, 2, 8, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0391 : BasePool := (.node gPool8p95_pool95Part0389
    gPool8p95_pool95Part0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0392 : BasePool := (.leaf ⟨((-5075, -1928, 8404), (-5800,
    7979, -1672), (-6380, -5720, -5165)), 1, 6, 12, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0393 : BasePool := (.leaf ⟨((-245, 5840, -8120), (-8848,
    3661, 2900), (4664, 7252, 5075)), 3, 1, 21, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0394 : BasePool := (.node gPool8p95_pool95Part0392
    gPool8p95_pool95Part0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0395 : BasePool := (.node gPool8p95_pool95Part0391
    gPool8p95_pool95Part0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0396 : BasePool := (.node gPool8p95_pool95Part0388
    gPool8p95_pool95Part0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0397 : BasePool := (.leaf ⟨((-5611, 2320,
    7952), (848, 9715, -2236), (-8240, -580, -5645)), 3, 2, 7, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0398 : BasePool := (.leaf ⟨((7661, 1540, 6248),
    (2948, 7795, -5536), (-5720, 6080, 5515)), 3, 2, 9, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0399 : BasePool := (.node gPool8p95_pool95Part0397
    gPool8p95_pool95Part0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0400 : BasePool := (.leaf ⟨((-3947, 6080,
    -6896), (1280, 7795, 6140), (9104, 1540, -3853)), 3, 2, 20, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0401 : BasePool := (.leaf ⟨((-2803, 400, 9596),
    (80, -9995, 440), (9604, 200, 2797)), 3, 2, 24, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0402 : BasePool := (.node gPool8p95_pool95Part0400
    gPool8p95_pool95Part0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0403 : BasePool := (.node gPool8p95_pool95Part0399
    gPool8p95_pool95Part0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0404 : BasePool := (.leaf ⟨((8309, -1760,
    5288), (4288, -4045, -8084), (3560, 8980, -2605)), 3, 3, 4, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0405 : BasePool := (.leaf ⟨((-493, 7624, -6460),
    (-1624, -6443, -7480), (-9860, 680, 1555)), 3, 4, 8, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0406 : BasePool := (.node gPool8p95_pool95Part0404
    gPool8p95_pool95Part0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0407 : BasePool := (.leaf ⟨((755, -4220,
    -9040), (-7300, -6413, 2384), (-6800, 6416, -3563)), 3, 6, 17, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0408 : BasePool := (.leaf ⟨((2125, -304,
    9772), (-7120, 6805, 1760), (-6700, -7328, 1229)), 3, 6, 19, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0409 : BasePool := (.node gPool8p95_pool95Part0407
    gPool8p95_pool95Part0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0410 : BasePool := (.node gPool8p95_pool95Part0406
    gPool8p95_pool95Part0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0411 : BasePool := (.node gPool8p95_pool95Part0403
    gPool8p95_pool95Part0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0412 : BasePool := (.node gPool8p95_pool95Part0396
    gPool8p95_pool95Part0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0413 : BasePool := (.leaf ⟨((-2285, -568, 9724), (-8680,
    4651, -1768), (-4420, -8840, -1555)), 3, 6, 19,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0414 : BasePool := (.leaf ⟨((-6989, 3248, 6380), (400,
    -8725, 4880), (7148, 3664, 5965)), 4, 1, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0415 : BasePool := (.node gPool8p95_pool95Part0413
    gPool8p95_pool95Part0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0416 : BasePool := (.leaf ⟨((-1331, 8492, 5120), (-4180,
    -5165, 7480), (8992, -1144, 4235)), 4, 1, 21, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0417 : BasePool := (.leaf ⟨((-6469, -5300, -5492), (892,
    -7675, 6356), (-7580, 3620, 5435)), 4, 2, 3, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0418 : BasePool := (.node gPool8p95_pool95Part0416
    gPool8p95_pool95Part0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0419 : BasePool := (.node gPool8p95_pool95Part0415
    gPool8p95_pool95Part0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0420 : BasePool := (.leaf ⟨((8467, 5180, 1256), (-4220,
    7955, -4360), (-3256, 3160, 8917)), 4, 2,
    21, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0421 : BasePool := (.leaf ⟨((-6635, 4880, -5680), (-4304,
    3725, 8228), (6128, 7900, -371)), 4, 2, 23,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0422 : BasePool := (.node gPool8p95_pool95Part0420
    gPool8p95_pool95Part0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0423 : BasePool := (.leaf ⟨((2957, -4220, -8576), (6020,
    7795, -1760), (7424, -4640, 4843)), 4, 3,
    23, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0424 : BasePool := (.leaf ⟨((9659, -2012, 1660), (1420,
    -1285, -9820), (2188, 9716, -955)), 4, 4, 9,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0425 : BasePool := (.node gPool8p95_pool95Part0423
    gPool8p95_pool95Part0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0426 : BasePool := (.node gPool8p95_pool95Part0422
    gPool8p95_pool95Part0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0427 : BasePool := (.node gPool8p95_pool95Part0419
    gPool8p95_pool95Part0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0428 : BasePool := (.leaf ⟨((-2165, 4480, 8680), (-4256,
    -8435, 3292), (8792, -2980,
    3731)), 1, 2, 21, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0429 : BasePool := (.leaf ⟨((3853, -1540, -9104), (-6140,
    -7795, -1280), (-6896, 6080,
    -3947)), 3, 3, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0430 : BasePool := (.node gPool8p95_pool95Part0428
    gPool8p95_pool95Part0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0431 : BasePool := (.leaf ⟨((-59, 580, 9988), (-6388,
    7685,
    -484), (-7700, -6380,
    325)), 1, 2, 14, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0432 : BasePool := (.leaf ⟨((8845, 4480, -1340), (-2320,
    1715, -9580), (-4060, 8780, 2555)),
    1, 0, 14, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0433 : BasePool := (.node gPool8p95_pool95Part0431
    gPool8p95_pool95Part0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0434 : BasePool := (.node gPool8p95_pool95Part0430
    gPool8p95_pool95Part0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0435 : BasePool := (.leaf ⟨((-5611, -2320, 7952), (-848,
    9715, 2236), (-8240, 580,
    -5645)), 1, 2, 24, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0436 : BasePool := (.leaf ⟨((1915, 3380, 9220), (7868,
    -6149, 620), (5876, 7132, -3835)),
    3, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0437 : BasePool := (.node gPool8p95_pool95Part0435
    gPool8p95_pool95Part0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0438 : BasePool := (.leaf ⟨((3643, -6700, -6476), (8060,
    5755, -1420), (4676, -4700,
    7493)), 3, 2, 14, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0439 : BasePool := (.leaf ⟨((1723, -836, 9820), (-9836,
    -773, 1660), (620, -9940, -955)),
    1, 1, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0440 : BasePool := (.node gPool8p95_pool95Part0438
    gPool8p95_pool95Part0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0441 : BasePool := (.node gPool8p95_pool95Part0437
    gPool8p95_pool95Part0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0442 : BasePool := (.node gPool8p95_pool95Part0434
    gPool8p95_pool95Part0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0443 : BasePool := (.node gPool8p95_pool95Part0427
    gPool8p95_pool95Part0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0444 : BasePool := (.node gPool8p95_pool95Part0412
    gPool8p95_pool95Part0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0445 : BasePool := (.leaf ⟨((-5771, 1672, -8000), (-8120,
    -2285, 5380), (-928, 9596, 2675)), 1, 1, 23, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0446 : BasePool := (.leaf ⟨((-43, -9160, -4024), (9880,
    595,
    -1460), (1576, -3980, 9043)), 1, 2, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0447 : BasePool := (.node gPool8p95_pool95Part0445
    gPool8p95_pool95Part0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0448 : BasePool := (.leaf ⟨((-1453, -1396, 9800), (-6196,
    7853, 200), (-7720, -6040, -2005)), 1, 4, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0449 : BasePool := (.leaf ⟨((2675, -9628, -496), (-6500,
    -1421, -7472), (7120, 2320, -6635)), 1, 6, 22, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0450 : BasePool := (.node gPool8p95_pool95Part0448
    gPool8p95_pool95Part0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0451 : BasePool := (.node gPool8p95_pool95Part0447
    gPool8p95_pool95Part0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0452 : BasePool := (.leaf ⟨((9715, 2372, 304),
    (-580, 3571, -9328), (-2320, 9040, 3605)), 3, 6, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0453 : BasePool := (.leaf ⟨((-6873, 2610, 6786), (6714,
    -1305, 7302), (2790, 9570, -855)), 0, 2, 17, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0454 : BasePool := (.node gPool8p95_pool95Part0452
    gPool8p95_pool95Part0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0455 : BasePool := (.leaf ⟨((-4085, 7720, -4880), (2264,
    6035, 7652), (8848, 2020, -4211)), 1, 2, 21, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0456 : BasePool := (.leaf ⟨((8635, -5020, 580), (308,
    1669,
    9860), (-5044, -8492, 1595)), 3, 1, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0457 : BasePool := (.node gPool8p95_pool95Part0455
    gPool8p95_pool95Part0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0458 : BasePool := (.node gPool8p95_pool95Part0454
    gPool8p95_pool95Part0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0459 : BasePool := (.node gPool8p95_pool95Part0451
    gPool8p95_pool95Part0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0460 : BasePool := (.leaf ⟨((7335, 5130,
    -4470), (-6318, 7575, -1674), (2526, 4050, 8793)), 0, 2, 15, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0461 : BasePool := (.leaf ⟨((-4205, -3080,
    -8540), (1624, -9515, 2632), (-8932, -280, 4499)), 1, 2, 12, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0462 : BasePool := (.node gPool8p95_pool95Part0460
    gPool8p95_pool95Part0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0463 : BasePool := (.leaf ⟨((3445,
    4360, 8320), (-9160, -403, 4004), (2080, -8996, 3853)), 1, 6, 19, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0464 : BasePool := (.leaf ⟨((-3725, 836,
    -9248), (8380, 4595, -2960), (4000, -8848, -2411)), 3, 6, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0465 : BasePool := (.node gPool8p95_pool95Part0463
    gPool8p95_pool95Part0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0466 : BasePool := (.node gPool8p95_pool95Part0462
    gPool8p95_pool95Part0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0467 : BasePool := (.leaf ⟨((7445, 2912, -6016), (-6560,
    1459, -7412), (-1280, 9460, 2995)), 1, 6, 4, 26⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0468 : BasePool := (.leaf ⟨((-5145, -5562, 6534), (-8370,
    1575, -5250), (1890, -8166, -5463)), 0, 5, 21, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0469 : BasePool := (.node gPool8p95_pool95Part0467
    gPool8p95_pool95Part0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0470 : BasePool := (.leaf ⟨((-3653, -6140, -7004), (9260,
    -3205, -2020), (-1004, -7220, 6853)), 1, 2, 6, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0471 : BasePool := (.leaf ⟨((-9485, 2320, -2180), (3056,
    8555, -4192), (892, -4640, -8819)), 1, 2, 23, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0472 : BasePool := (.node gPool8p95_pool95Part0470
    gPool8p95_pool95Part0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0473 : BasePool := (.node gPool8p95_pool95Part0469
    gPool8p95_pool95Part0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0474 : BasePool := (.node gPool8p95_pool95Part0466
    gPool8p95_pool95Part0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0475 : BasePool := (.node gPool8p95_pool95Part0459
    gPool8p95_pool95Part0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0476 : BasePool := (.leaf ⟨((4085, -7120, 5720), (-9104,
    -2675, 3172), (-728, -6500,
    -7571)), 1, 3, 11, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0477 : BasePool := (.leaf ⟨((-9901, 140, -1432), (-1268,
    -5555, 8224), (-680, 8320,
    5515)), 1, 3, 11, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0478 : BasePool := (.node gPool8p95_pool95Part0476
    gPool8p95_pool95Part0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0479 : BasePool := (.leaf ⟨((-1235, 8680, -4820), (6712,
    4309, 6040), (7316,
    -2488, -6355)), 1, 4, 22, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0480 : BasePool := (.leaf ⟨((493, 1624, 9860), (6824,
    7157,
    -1520), (-7300, 6800,
    -755)), 2, 1, 6, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0481 : BasePool := (.node gPool8p95_pool95Part0479
    gPool8p95_pool95Part0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0482 : BasePool := (.node gPool8p95_pool95Part0478
    gPool8p95_pool95Part0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0483 : BasePool := (.leaf ⟨((883, -956, 9920), (-8644,
    4883,
    1240), (-4960,
    -8680, -395)), 2, 1, 16, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0484 : BasePool := (.leaf ⟨((5261, 5180, -6752), (8252,
    -1165, 5536), (2080, -8480,
    -4885)), 2, 2, 2, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0485 : BasePool := (.node gPool8p95_pool95Part0483
    gPool8p95_pool95Part0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0486 : BasePool := (.leaf ⟨((8467, -5180, 1256), (4220,
    7955, 4360), (-3256,
    -3160, 8917)), 2, 2, 6, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0487 : BasePool := (.leaf ⟨((-7819, 5240, -3392), (-4792,
    -1555, 8644), (4000, 8380,
    3725)), 2, 2, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0488 : BasePool := (.node gPool8p95_pool95Part0486
    gPool8p95_pool95Part0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0489 : BasePool := (.node gPool8p95_pool95Part0485
    gPool8p95_pool95Part0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0490 : BasePool := (.node gPool8p95_pool95Part0482
    gPool8p95_pool95Part0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0491 : BasePool := (.leaf ⟨((-6469, 5300, -5492), (-892,
    -7675,
    -6356), (-7580, -3620, 5435)), 2, 2, 20, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0492 : BasePool := (.leaf ⟨((-8525, -3380, -4000),
    (-2764,
    9395,
    -2048), (4448, -640, -8939)), 2, 3, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0493 : BasePool := (.node gPool8p95_pool95Part0491
    gPool8p95_pool95Part0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0494 : BasePool := (.leaf ⟨((4987, 2884, 8180), (-4684,
    8837,
    -260), (-7300, -3700, 5755)), 2, 4, 8, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0495 : BasePool := (.leaf ⟨((7955, -6040, 580), (-5992,
    -7669, 2320),
    (-956, -2192, -9715)), 2, 4, 17, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0496 : BasePool := (.node gPool8p95_pool95Part0494
    gPool8p95_pool95Part0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0497 : BasePool := (.node gPool8p95_pool95Part0493
    gPool8p95_pool95Part0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0498 : BasePool := (.leaf ⟨((1427, -8536, 5020), (7064,
    -2677, -6560), (6940, 4480, 5645)), 2, 4, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0499 : BasePool := (.leaf ⟨((-1163, 4616, 8800), (584,
    -8813,
    4700), (9920, 1060, 755)), 3, 1, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0500 : BasePool := (.node gPool8p95_pool95Part0498
    gPool8p95_pool95Part0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0501 : BasePool := (.leaf ⟨((3643, 8060, -4676), (-6700,
    5755,
    4700), (6476, 1420, 7493)), 3, 2, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0502 : BasePool := (.leaf ⟨((-685, 1420, -9880), (-9484,
    2995, 1088),
    (3112, 9440, 1141)), 3, 2, 23, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0503 : BasePool := (.node gPool8p95_pool95Part0501
    gPool8p95_pool95Part0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0504 : BasePool := (.node gPool8p95_pool95Part0500
    gPool8p95_pool95Part0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0505 : BasePool := (.node gPool8p95_pool95Part0497
    gPool8p95_pool95Part0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0506 : BasePool := (.node gPool8p95_pool95Part0490
    gPool8p95_pool95Part0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0507 : BasePool := (.node gPool8p95_pool95Part0475
    gPool8p95_pool95Part0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0508 : BasePool := (.node gPool8p95_pool95Part0444
    gPool8p95_pool95Part0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0509 : BasePool := (.node gPool8p95_pool95Part0381
    gPool8p95_pool95Part0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool8p95_pool95Part0510 : BasePool := (.node gPool8p95_pool95Part0254
    gPool8p95_pool95Part0509)

/-- Generated certificate root. -/
noncomputable def pool95 : BasePool := gPool8p95_pool95Part0510

theorem pool95_ok : poolValid 23 29 dirs23 dirs29 pool95 = true := by
  decide +kernel

end Sun273568.Quad.Geo8
