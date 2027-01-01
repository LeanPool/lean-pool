/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoTable3

/-! # Quad Geo Pool3p47 -/

@[expose] public section

namespace Sun273568.Quad.Geo3
open Sun273568.Quad Sun273568.Field



/-- Indexed geometric entry pool `pool47` for the quad geo pool3p47 case. -/
noncomputable abbrev gPool3p47_pool47_part_0000 : BasePool := (.leaf ⟨((1055, -7310, 370), (5410,
    527,
    -5014), (4930, 986, 5423)), 4, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0001 : BasePool := (.leaf ⟨((895, 5270, -5110), (6250,
    -3247, -2254),
    (-3850, -4046, -4847)), 4, 6, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0002 : BasePool := (.node gPool3p47_pool47_part_0000
    gPool3p47_pool47_part_0001)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0003 : BasePool := (.leaf ⟨((3775, -6358, -106), (-4250,
    -2431,
    -5542), (4730, 2890, -4895)), 4, 6, 2, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0004 : BasePool := (.leaf ⟨((-1105, 6970, -2210), (950,
    2353, 6946),
    (7250, 754, -1247)), 4, 6, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0005 : BasePool := (.node gPool3p47_pool47_part_0003
    gPool3p47_pool47_part_0004)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0006 : BasePool := (.node gPool3p47_pool47_part_0002
    gPool3p47_pool47_part_0005)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0007 : BasePool := (.leaf ⟨((-4495, -3962, -4334),
    (-5510,
    959, 4838), (-2030, 6170, -3535)), 4, 6, 7, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0008 : BasePool := (.leaf ⟨((545, 3934, 6238), (4130,
    -5345,
    3010), (6110, 3262, -2591)), 4, 6, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0009 : BasePool := (.node gPool3p47_pool47_part_0007
    gPool3p47_pool47_part_0008)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0010 : BasePool := (.leaf ⟨((-145, 5510, -4930), (-3190,
    -4495, -4930), (-6670, 2030, 2465)), 1, 0, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0011 : BasePool := (.leaf ⟨((-5185, -1870, 4930), (5270,
    -1615,
    4930), (-170, 6970, 2465)), 2, 0, 0, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0012 : BasePool := (.node gPool3p47_pool47_part_0010
    gPool3p47_pool47_part_0011)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0013 : BasePool := (.node gPool3p47_pool47_part_0009
    gPool3p47_pool47_part_0012)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0014 : BasePool := (.node gPool3p47_pool47_part_0006
    gPool3p47_pool47_part_0013)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0015 : BasePool := (.leaf ⟨((-5185, -4930,
    1870), (170, 2465, 6970), (-5270, 4930, -1615)), 2, 0, 0, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0016 : BasePool := (.leaf ⟨((1131, 7308, 0),
    (-7308, 1131, 0), (0, 0, 7395)), 0, 1, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0017 : BasePool := (.node gPool3p47_pool47_part_0015
    gPool3p47_pool47_part_0016)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0018 : BasePool := (.leaf ⟨((3915, 2088, -5916), (3480,
    -6525, 0), (-5220, -2784, -4437)), 0, 5, 1, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0019 : BasePool := (.leaf ⟨((6815, 2030, -2030), (-406,
    -4495,
    -5858), (-2842, 5510, -4031)), 2, 2, 7, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0020 : BasePool := (.node gPool3p47_pool47_part_0018
    gPool3p47_pool47_part_0019)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0021 : BasePool := (.node gPool3p47_pool47_part_0017
    gPool3p47_pool47_part_0020)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0022 : BasePool := (.leaf ⟨((3915, -5220, 3480),
    (1380, -3285, -6480), (6120, 4080, -765)), 0, 0, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0023 : BasePool := (.leaf ⟨((405, -6720, 3060), (5760,
    2205, 4080), (-4620, 2160, 5355)), 0, 0, 1, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0024 : BasePool := (.node gPool3p47_pool47_part_0022
    gPool3p47_pool47_part_0023)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0025 : BasePool := (.leaf ⟨((1615, -2330, -6830), (1870,
    6895, -1910), (6970, -1310, 2095)), 1, 0, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0026 : BasePool := (.leaf ⟨((-1035, -4020, 6120), (180,
    6165,
    4080), (-7320, 720, -765)), 0, 0, 1, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0027 : BasePool := (.node gPool3p47_pool47_part_0025
    gPool3p47_pool47_part_0026)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0028 : BasePool := (.node gPool3p47_pool47_part_0024
    gPool3p47_pool47_part_0027)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0029 : BasePool := (.node gPool3p47_pool47_part_0021
    gPool3p47_pool47_part_0028)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0030 : BasePool := (.node gPool3p47_pool47_part_0014
    gPool3p47_pool47_part_0029)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0031 : BasePool := (.leaf ⟨((-3247,
    5270, -4046), (4454, -1615, -5678), (-4930, -4930, -2465)), 2, 2, 0, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0032 : BasePool := (.leaf ⟨((-6335,
    -2030, 3230), (-1670, 7105, 1190), (-3430, 290, -6545)), 2, 0, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0033 : BasePool := (.node gPool3p47_pool47_part_0031
    gPool3p47_pool47_part_0032)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0034 : BasePool := (.leaf ⟨((-2095,
    -1910, -6830), (-1310, -6895, 2330), (-6970, 1870, 1615)), 4, 0, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0035 : BasePool := (.leaf ⟨((4255,
    -2210, -5630), (1190, 7055, -1870), (5930, 170, 4415)), 1, 0, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0036 : BasePool := (.node gPool3p47_pool47_part_0034
    gPool3p47_pool47_part_0035)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0037 : BasePool := (.node gPool3p47_pool47_part_0033
    gPool3p47_pool47_part_0036)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0038 : BasePool := (.leaf ⟨((477, -2520, 6936), (-936,
    -6915, -2448), (7320, -720, -765)), 0, 2, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0039 : BasePool := (.leaf ⟨((-6645, 1080, 3060), (2088,
    -3915, 5916), (2484, 6180, 3213)), 0, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0040 : BasePool := (.node gPool3p47_pool47_part_0038
    gPool3p47_pool47_part_0039)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0041 : BasePool := (.leaf ⟨((2589, -6480, 2448), (5040,
    3555, 4080), (-4752, 240, 5661)), 0, 3, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0042 : BasePool := (.leaf ⟨((4149,
    -6120, -132), (-3960, -2805, 5580), (-4668, -3060, -4851)), 0, 3, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0043 : BasePool := (.node gPool3p47_pool47_part_0041
    gPool3p47_pool47_part_0042)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0044 : BasePool := (.node gPool3p47_pool47_part_0040
    gPool3p47_pool47_part_0043)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0045 : BasePool := (.node gPool3p47_pool47_part_0037
    gPool3p47_pool47_part_0044)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0046 : BasePool := (.leaf ⟨((-3915, -5916, 2088), (-1380,
    3213, 6516), (-6120, 3060, -2805)), 0, 6, 3,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0047 : BasePool := (.leaf ⟨((929, 7310, -622), (-5378,
    1105,
    4954), (4990, -170, 5455)), 1, 3, 2, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0048 : BasePool := (.node gPool3p47_pool47_part_0046
    gPool3p47_pool47_part_0047)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0049 : BasePool := (.leaf ⟨((6913, -434, 2590), (-1666,
    4913, 5270), (-2030, -5510, 4495)), 1, 4, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0050 : BasePool := (.leaf ⟨((-4145, 2410, -5630), (-5542,
    -4369, 2210), (-2606, 5458, 4255)), 1, 4, 10, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0051 : BasePool := (.node gPool3p47_pool47_part_0049
    gPool3p47_pool47_part_0050)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0052 : BasePool := (.node gPool3p47_pool47_part_0048
    gPool3p47_pool47_part_0051)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0053 : BasePool := (.leaf ⟨((-5425, 1142, -4894), (2650,
    6769, -1358), (4270, -2750, -5375)), 1, 5,
    16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0054 : BasePool := (.leaf ⟨((-559, 7370, 238), (-6538,
    -385,
    -3434), (-3410, -470, 6545)), 2, 2, 1,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0055 : BasePool := (.node gPool3p47_pool47_part_0053
    gPool3p47_pool47_part_0054)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0056 : BasePool := (.leaf ⟨((-6415, -3430, 1330), (1946,
    -895, 7078), (-3122, 6490, 1679)), 2, 2, 8,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0057 : BasePool := (.leaf ⟨((3745, -6170, 1610), (4054,
    3745, 4922), (-4922, -1610, 5279)), 2, 2, 16,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0058 : BasePool := (.node gPool3p47_pool47_part_0056
    gPool3p47_pool47_part_0057)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0059 : BasePool := (.node gPool3p47_pool47_part_0055
    gPool3p47_pool47_part_0058)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0060 : BasePool := (.node gPool3p47_pool47_part_0052
    gPool3p47_pool47_part_0059)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0061 : BasePool := (.node gPool3p47_pool47_part_0045
    gPool3p47_pool47_part_0060)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0062 : BasePool := (.node gPool3p47_pool47_part_0030
    gPool3p47_pool47_part_0061)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0063 : BasePool := (.leaf ⟨((6671, -3130, 622), (3178,
    6385,
    -1954),
    (290, 2030, 7105)), 2, 3, 16, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0064 : BasePool := (.leaf ⟨((5185, 670, -5230), (-3026,
    6385, -2182), (4318,
    3670, 4751)), 2, 3, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0065 : BasePool := (.node gPool3p47_pool47_part_0063
    gPool3p47_pool47_part_0064)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0066 : BasePool := (.leaf ⟨((-6511, 3170, 1498), (3298,
    4465, 4886), (1190,
    4970, -5345)), 2, 3, 17, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0067 : BasePool := (.leaf ⟨((-3857, -3074, 5510), (2926,
    -6593, -1630), (5590,
    1330, 4655)), 2, 4, 9, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0068 : BasePool := (.node gPool3p47_pool47_part_0066
    gPool3p47_pool47_part_0067)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0069 : BasePool := (.node gPool3p47_pool47_part_0065
    gPool3p47_pool47_part_0068)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0070 : BasePool := (.leaf ⟨((-4097, 5746, 2210), (-754,
    -3103, 6670),
    (6110, 3470, 2305)), 2, 4, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0071 : BasePool := (.leaf ⟨((4913, 5066, -2210), (-5434,
    3887, -3170),
    (-1010, 3730, 6305)), 2, 4, 13, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0072 : BasePool := (.node gPool3p47_pool47_part_0070
    gPool3p47_pool47_part_0071)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0073 : BasePool := (.leaf ⟨((2833, -4394, -5230), (-106,
    5633,
    -4790), (6830, 1910, 2095)), 2, 4, 16, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0074 : BasePool := (.leaf ⟨((2737, 1190, -6766), (-230,
    7295, 1190),
    (6866, -230, 2737)), 4, 3, 1, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0075 : BasePool := (.node gPool3p47_pool47_part_0073
    gPool3p47_pool47_part_0074)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0076 : BasePool := (.node gPool3p47_pool47_part_0072
    gPool3p47_pool47_part_0075)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0077 : BasePool := (.node gPool3p47_pool47_part_0069
    gPool3p47_pool47_part_0076)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0078 : BasePool := (.leaf ⟨((4223, -5570, -2414),
    (1010, -2255, 6970), (-5986, -4310, -527)), 4, 3, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0079 : BasePool := (.leaf ⟨((-4495, 4930, 3190), (1090,
    -3247, 6554), (5770, 4454, 1247)), 4, 5, 2, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0080 : BasePool := (.node gPool3p47_pool47_part_0078
    gPool3p47_pool47_part_0079)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0081 : BasePool := (.leaf ⟨((-2305, -2210, 6670), (6110,
    -4097, 754), (3470, 5746, 3103)), 4, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0082 : BasePool := (.leaf ⟨((-4465, -4886, 3298), (4970,
    -5345,
    -1190), (3170, 1498, 6511)), 4, 6, 1, 8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0083 : BasePool := (.node gPool3p47_pool47_part_0081
    gPool3p47_pool47_part_0082)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0084 : BasePool := (.node gPool3p47_pool47_part_0080
    gPool3p47_pool47_part_0083)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0085 : BasePool := (.leaf ⟨((545, 5878, -4454), (2410,
    4079, 5678), (6970, -1870, -1615)), 4, 6, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0086 : BasePool := (.leaf ⟨((-145, -4930, 5510), (1450,
    -5423,
    -4814), (7250, 986, 1073)), 1, 5, 2, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0087 : BasePool := (.node gPool3p47_pool47_part_0085
    gPool3p47_pool47_part_0086)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0088 : BasePool := (.leaf ⟨((1343, 1190, -7174), (-2074,
    7055,
    782), (6970, 1870, 1615)), 1, 3, 0, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0089 : BasePool := (.leaf ⟨((5355, 2160, 4620), (4896,
    -4053, -3780),
    (1428, 5796, -4365)), 0, 4, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0090 : BasePool := (.node gPool3p47_pool47_part_0088
    gPool3p47_pool47_part_0089)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0091 : BasePool := (.node gPool3p47_pool47_part_0087
    gPool3p47_pool47_part_0090)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0092 : BasePool := (.node gPool3p47_pool47_part_0084
    gPool3p47_pool47_part_0091)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0093 : BasePool := (.node gPool3p47_pool47_part_0077
    gPool3p47_pool47_part_0092)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0094 : BasePool := (.leaf ⟨((5137, 2890,
    4466), (3430, -6545, 290), (4066, 1870, -5887)), 2, 2, 3, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0095 : BasePool := (.leaf ⟨((2431, 2890, -6358),
    (-5542, 4895, 106), (4250, 4730, 3775)), 2, 3, 17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0096 : BasePool := (.node gPool3p47_pool47_part_0094
    gPool3p47_pool47_part_0095)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0097 : BasePool := (.leaf ⟨((-5729, -4550,
    -1078), (4522, -5825, 554), (-1190, -230, 7295)), 2, 3, 17, 28⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0098 : BasePool := (.leaf ⟨((-3285, -5220,
    4080), (6012, -435, 4284), (-2784, 5220, 4437)), 0, 3, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0099 : BasePool := (.node gPool3p47_pool47_part_0097
    gPool3p47_pool47_part_0098)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0100 : BasePool := (.node gPool3p47_pool47_part_0096
    gPool3p47_pool47_part_0099)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0101 : BasePool := (.leaf ⟨((1293,
    5076, -5220), (4500, -4725, -3480), (-5724, -2568, -3915)), 0, 4, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0102 : BasePool := (.leaf ⟨((1035,
    4020, 6120), (5748, -4275, 1836), (4536, 4500, -3723)), 0, 3, 1, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0103 : BasePool := (.node gPool3p47_pool47_part_0101
    gPool3p47_pool47_part_0102)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0104 : BasePool := (.leaf ⟨((-2431,
    -442, -6970), (-6890, -1055, 2470), (-1142, 7306, -65)), 1, 4, 16, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0105 : BasePool := (.leaf ⟨((5249, 4118,
    3190), (2410, 2095, -6670), (-4618, 5774, 145)), 2, 4, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0106 : BasePool := (.node gPool3p47_pool47_part_0104
    gPool3p47_pool47_part_0105)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0107 : BasePool := (.node gPool3p47_pool47_part_0103
    gPool3p47_pool47_part_0106)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0108 : BasePool := (.node gPool3p47_pool47_part_0100
    gPool3p47_pool47_part_0107)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0109 : BasePool := (.leaf ⟨((-6847, -754, -2690), (-2546,
    -1247, 6830), (-1150, 7250, 895)), 2, 4, 16, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0110 : BasePool := (.leaf ⟨((4495, -5858, 406), (-5510,
    -4031, 2842), (-2030, -2030, -6815)), 1, 5, 12, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0111 : BasePool := (.node gPool3p47_pool47_part_0109
    gPool3p47_pool47_part_0110)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0112 : BasePool := (.leaf ⟨((2255, -4990, -4970), (-4310,
    -5105, 3170), (-5570, 1930, -4465)), 2, 0, 9, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0113 : BasePool := (.leaf ⟨((-1855, 4010, -5930), (6110,
    -2305, -3470), (-3730, -5770, -2735)), 2, 0, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0114 : BasePool := (.node gPool3p47_pool47_part_0112
    gPool3p47_pool47_part_0113)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0115 : BasePool := (.node gPool3p47_pool47_part_0111
    gPool3p47_pool47_part_0114)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0116 : BasePool := (.leaf ⟨((4851, 5100, -2268), (4620,
    -5355, -2160), (-3132, 0, -6699)), 0, 3, 2,
    10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0117 : BasePool := (.leaf ⟨((-3915, 5220, -3480), (5724,
    1293, -4500), (-2568, -5076, -4725)), 0, 4, 10,
    16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0118 : BasePool := (.node gPool3p47_pool47_part_0116
    gPool3p47_pool47_part_0117)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0119 : BasePool := (.leaf ⟨((-2997, 4296, -5220), (3480,
    -3915, -5220), (-5796, -4572, -435)), 0, 4,
    12, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0120 : BasePool := (.leaf ⟨((-335, -2270, 7030), (-6914,
    2575, 502), (-2602, -6550, -2239)), 1, 3, 7,
    8⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0121 : BasePool := (.node gPool3p47_pool47_part_0119
    gPool3p47_pool47_part_0120)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0122 : BasePool := (.node gPool3p47_pool47_part_0118
    gPool3p47_pool47_part_0121)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0123 : BasePool := (.node gPool3p47_pool47_part_0115
    gPool3p47_pool47_part_0122)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0124 : BasePool := (.node gPool3p47_pool47_part_0108
    gPool3p47_pool47_part_0123)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0125 : BasePool := (.node gPool3p47_pool47_part_0093
    gPool3p47_pool47_part_0124)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0126 : BasePool := (.node gPool3p47_pool47_part_0062
    gPool3p47_pool47_part_0125)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0127 : BasePool := (.leaf ⟨((-1327, 5390, 4886), (-2030,
    4495, -5510), (-6986, -2330, 673)), 1, 3, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0128 : BasePool := (.leaf ⟨((-1105, 6530, 3290), (-2414,
    2815,
    -6398), (-6902, -2030, 1711)), 1, 3, 17, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0129 : BasePool := (.node gPool3p47_pool47_part_0127
    gPool3p47_pool47_part_0128)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0130 : BasePool := (.leaf ⟨((-4495, -2590, 5270), (-5858,
    1519, -4250), (406, -6758, -2975)), 1, 4, 1, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0131 : BasePool := (.leaf ⟨((-2305, 4010, -5770), (-890,
    5857,
    4426), (6970, 2074, -1343)), 1, 5, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0132 : BasePool := (.node gPool3p47_pool47_part_0130
    gPool3p47_pool47_part_0131)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0133 : BasePool := (.node gPool3p47_pool47_part_0129
    gPool3p47_pool47_part_0132)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0134 : BasePool := (.leaf ⟨((2465, 4118, -5626),
    (170, -6001, -4318), (-6970, 1310, -2095)), 1, 5, 17, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0135 : BasePool := (.leaf ⟨((-3103, 4310, 5146),
    (1450, -5105, 5150), (6554, 3170, 1297)), 2, 2, 13, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0136 : BasePool := (.node gPool3p47_pool47_part_0134
    gPool3p47_pool47_part_0135)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0137 : BasePool := (.leaf ⟨((-4495, 2330,
    -5390), (-406, -6895, -2642), (-5858, -1310, 4319)), 2, 3, 6, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0138 : BasePool := (.leaf ⟨((-5311, -3950,
    3298), (-5102, 3425, -4114), (670, -5230, -5185)), 4, 3, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0139 : BasePool := (.node gPool3p47_pool47_part_0137
    gPool3p47_pool47_part_0138)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0140 : BasePool := (.node gPool3p47_pool47_part_0136
    gPool3p47_pool47_part_0139)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0141 : BasePool := (.node gPool3p47_pool47_part_0133
    gPool3p47_pool47_part_0140)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0142 : BasePool := (.leaf ⟨((-4495, 3190, 4930), (-5770,
    -1247, -4454), (-1090, -6554, 3247)), 4, 6, 1, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0143 : BasePool := (.leaf ⟨((-2465, 4930, -4930), (6230,
    3905, 790), (3130, -3890, -5455)), 2, 0, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0144 : BasePool := (.node gPool3p47_pool47_part_0142
    gPool3p47_pool47_part_0143)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0145 : BasePool := (.leaf ⟨((5355, 5100, 0), (780, -819,
    7308), (5040, -5292, -1131)), 0, 5, 9, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0146 : BasePool := (.leaf ⟨((-4945, 5306, 1442), (-2870,
    -4145, 5410), (4690, 3058, 4831)), 1, 6, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0147 : BasePool := (.node gPool3p47_pool47_part_0145
    gPool3p47_pool47_part_0146)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0148 : BasePool := (.node gPool3p47_pool47_part_0144
    gPool3p47_pool47_part_0147)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0149 : BasePool := (.leaf ⟨((1343, -7174, -1190), (-7126,
    -1057, -1670), (1450, 1450, -7105)), 2, 4, 12,
    21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0150 : BasePool := (.leaf ⟨((-4725, 5592, -1044), (3480,
    3915, 5220), (4500, 2844, -5133)), 0, 5, 13, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0151 : BasePool := (.node gPool3p47_pool47_part_0149
    gPool3p47_pool47_part_0150)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0152 : BasePool := (.leaf ⟨((-4097, -170, 6154), (1930,
    -7055, 1090), (5846, 2210, 3953)), 1, 2, 3, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0153 : BasePool := (.leaf ⟨((1681, -7058, 1430), (-6610,
    -2095, -2570), (2858, -694, -6785)), 2, 4, 10, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0154 : BasePool := (.node gPool3p47_pool47_part_0152
    gPool3p47_pool47_part_0153)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0155 : BasePool := (.node gPool3p47_pool47_part_0151
    gPool3p47_pool47_part_0154)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0156 : BasePool := (.node gPool3p47_pool47_part_0148
    gPool3p47_pool47_part_0155)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0157 : BasePool := (.node gPool3p47_pool47_part_0141
    gPool3p47_pool47_part_0156)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0158 : BasePool := (.leaf ⟨((-1951, 7090, -782), (-6782,
    -2095, -2074), (-2210, 170,
    7055)), 4, 3, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0159 : BasePool := (.leaf ⟨((4587, 5580, 1584), (684,
    1485,
    -7212), (-5760, 4620, 405)), 0,
    3, 10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0160 : BasePool := (.node gPool3p47_pool47_part_0158
    gPool3p47_pool47_part_0159)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0161 : BasePool := (.leaf ⟨((51, 468, -7380), (-6732,
    -3051,
    -240), (-3060, 6720, 405)), 0,
    1, 17, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0162 : BasePool := (.leaf ⟨((4053, 4896, 3780), (2160,
    -5355, 4620), (5796, -1428, -4365)), 0, 4, 2,
    17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0163 : BasePool := (.node gPool3p47_pool47_part_0161
    gPool3p47_pool47_part_0162)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0164 : BasePool := (.node gPool3p47_pool47_part_0160
    gPool3p47_pool47_part_0163)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0165 : BasePool := (.leaf ⟨((-4577, 2686, -5150), (4814,
    5423, -1450), (3250, -4250,
    -5105)), 1, 4, 3, 12⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0166 : BasePool := (.leaf ⟨((-5615, 1822, -4454), (-4030,
    -5521, 2822), (-2630, 4570,
    5185)), 1, 5, 1, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0167 : BasePool := (.node gPool3p47_pool47_part_0165
    gPool3p47_pool47_part_0166)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0168 : BasePool := (.leaf ⟨((-5215, -2974, -4318),
    (-3230,
    -2975, 5950), (-4130,
    6082, 799)), 1, 6, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0169 : BasePool := (.leaf ⟨((-4465, 5570, 1930), (446,
    -2095, 7078), (5878, 4390,
    929)), 2, 2, 13, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0170 : BasePool := (.node gPool3p47_pool47_part_0168
    gPool3p47_pool47_part_0169)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0171 : BasePool := (.node gPool3p47_pool47_part_0167
    gPool3p47_pool47_part_0170)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0172 : BasePool := (.node gPool3p47_pool47_part_0164
    gPool3p47_pool47_part_0171)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0173 : BasePool := (.leaf ⟨((-4495, 2030, -5510), (-4334,
    3535,
    4838), (3962, 6170, -959)), 2, 2, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0174 : BasePool := (.leaf ⟨((3775, -106, -6358), (4730,
    -4895, 2890),
    (-4250, -5542, -2431)), 4, 5, 1, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0175 : BasePool := (.node gPool3p47_pool47_part_0173
    gPool3p47_pool47_part_0174)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0176 : BasePool := (.leaf ⟨((-7135, -698, -1814), (1930,
    -3361,
    -6298), (-230, -6550, 3425)), 4, 5, 9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0177 : BasePool := (.leaf ⟨((1247, -7250, 754), (3190,
    -145,
    -6670),
    (6554, 1450, 3103)), 4, 3, 9, 0⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0178 : BasePool := (.node gPool3p47_pool47_part_0176
    gPool3p47_pool47_part_0177)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0179 : BasePool := (.node gPool3p47_pool47_part_0175
    gPool3p47_pool47_part_0178)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0180 : BasePool := (.leaf ⟨((-2095, 170, -7090), (-5930,
    -4097,
    1654), (-3890, 6154, 1297)), 1, 5, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0181 : BasePool := (.leaf ⟨((-7391, 238, 50), (-50,
    -2975,
    6770),
    (238, 6766, 2975)), 2, 4, 3, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0182 : BasePool := (.node gPool3p47_pool47_part_0180
    gPool3p47_pool47_part_0181)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0183 : BasePool := (.leaf ⟨((5903, 3746, 2410), (-754,
    -3103, 6670),
    (4390, -5570, -2095)), 2, 4, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0184 : BasePool := (.leaf ⟨((7217, -706, 1450), (-994,
    -7183, 1450), (1270,
    -1610, -7105)), 2, 4, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0185 : BasePool := (.node gPool3p47_pool47_part_0183
    gPool3p47_pool47_part_0184)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0186 : BasePool := (.node gPool3p47_pool47_part_0182
    gPool3p47_pool47_part_0185)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0187 : BasePool := (.node gPool3p47_pool47_part_0179
    gPool3p47_pool47_part_0186)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0188 : BasePool := (.node gPool3p47_pool47_part_0172
    gPool3p47_pool47_part_0187)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0189 : BasePool := (.node gPool3p47_pool47_part_0157
    gPool3p47_pool47_part_0188)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0190 : BasePool := (.leaf ⟨((-7317, 1044,
    -240), (180, -435, -7380), (-1056, -7308, 405)), 0, 1, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0191 : BasePool := (.leaf ⟨((3103, -6554, 1450),
    (4054, 3103, 5350), (-5350, -1450, 4895)), 1, 4, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0192 : BasePool := (.node gPool3p47_pool47_part_0190
    gPool3p47_pool47_part_0191)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0193 : BasePool := (.leaf ⟨((3915, -5220, 3480),
    (-4572, 435, 5796), (-4296, -5220, -2997)), 0, 3, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0194 : BasePool := (.leaf ⟨((5619, -3708, -3060),
    (-1692, -5931, 4080), (-4500, -2400, -5355)), 0, 1, 1, 24⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0195 : BasePool := (.node gPool3p47_pool47_part_0193
    gPool3p47_pool47_part_0194)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0196 : BasePool := (.node gPool3p47_pool47_part_0192
    gPool3p47_pool47_part_0195)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0197 : BasePool := (.leaf ⟨((-5473,
    -4030, -2914), (4030, -1055, -6110), (2914, -6110, 2977)), 1, 2, 13, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0198 : BasePool := (.leaf ⟨((1937,
    6970, 1534), (-6550, 1105, 3250), (2834, -2210, 6463)), 4, 3, 2, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0199 : BasePool := (.node gPool3p47_pool47_part_0197
    gPool3p47_pool47_part_0198)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0200 : BasePool := (.leaf ⟨((5375,
    4730, 1850), (2750, -4975, 4730), (4270, -2750, -5375)), 1, 0, 16, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0201 : BasePool := (.leaf ⟨((-2815, 6530,
    -2030), (-2414, 1105, 6902), (6398, 3290, 1711)), 2, 3, 10, 1⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0202 : BasePool := (.node gPool3p47_pool47_part_0200
    gPool3p47_pool47_part_0201)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0203 : BasePool := (.node gPool3p47_pool47_part_0199
    gPool3p47_pool47_part_0202)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0204 : BasePool := (.node gPool3p47_pool47_part_0196
    gPool3p47_pool47_part_0203)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0205 : BasePool := (.leaf ⟨((6545, -1870, 2890), (-3298,
    -5185, 4114), (986, -4930, -5423)), 2, 3, 0, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0206 : BasePool := (.leaf ⟨((527,
    -986, -7310), (-6970, -2465, -170), (-2414, 6902, -1105)), 4, 4, 0, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0207 : BasePool := (.node gPool3p47_pool47_part_0205
    gPool3p47_pool47_part_0206)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0208 : BasePool := (.leaf ⟨((6239, 3502, 1870), (-3298,
    6511, -1190), (-2210, 170, 7055)), 4, 1, 0, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0209 : BasePool := (.leaf ⟨((5185,
    5230, 670), (-170, 1105, -7310), (-5270, 5110, 895)), 1, 0, 17, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0210 : BasePool := (.node gPool3p47_pool47_part_0208
    gPool3p47_pool47_part_0209)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0211 : BasePool := (.node gPool3p47_pool47_part_0207
    gPool3p47_pool47_part_0210)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0212 : BasePool := (.leaf ⟨((4495, -3190, -4930), (-5390,
    -4705, -1870), (-2330, 4730, -5185)), 4, 0, 1, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0213 : BasePool := (.leaf ⟨((4275, -1980, 5700), (-1188,
    -7125, -1584), (5916, 0, -4437)), 0, 2, 14, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0214 : BasePool := (.node gPool3p47_pool47_part_0212
    gPool3p47_pool47_part_0213)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0215 : BasePool := (.leaf ⟨((-1077, 6264, 3780), (1080,
    3915, -6180), (-7236, -348, -1485)), 0, 1, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0216 : BasePool := (.leaf ⟨((1293, -5076, -5220), (-4500,
    -4725, 3480), (-5724, 2568, -3915)), 0, 1, 16, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0217 : BasePool := (.node gPool3p47_pool47_part_0215
    gPool3p47_pool47_part_0216)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0218 : BasePool := (.node gPool3p47_pool47_part_0214
    gPool3p47_pool47_part_0217)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0219 : BasePool := (.node gPool3p47_pool47_part_0211
    gPool3p47_pool47_part_0218)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0220 : BasePool := (.node gPool3p47_pool47_part_0204
    gPool3p47_pool47_part_0219)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0221 : BasePool := (.leaf ⟨((1941, 5760, 4212), (6480,
    405,
    -3540), (-2988, 4620, -4941)),
    0, 3, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0222 : BasePool := (.leaf ⟨((4971, -1260, -5328), (180,
    -7155, 1860), (-5472, -1380, -4779)), 0,
    3, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0223 : BasePool := (.node gPool3p47_pool47_part_0221
    gPool3p47_pool47_part_0222)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0224 : BasePool := (.leaf ⟨((-4131, 408, 6120), (-5592,
    2781, -3960), (-2520, -6840, -1245)),
    0, 4, 9, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0225 : BasePool := (.leaf ⟨((981, -4608, 5700), (1008,
    5781,
    4500), (-7260, 180, 1395)), 0, 4, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0226 : BasePool := (.node gPool3p47_pool47_part_0224
    gPool3p47_pool47_part_0225)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0227 : BasePool := (.node gPool3p47_pool47_part_0223
    gPool3p47_pool47_part_0226)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0228 : BasePool := (.leaf ⟨((3915, -2568, -5724), (-3480,
    4725, -4500), (5220, 5076, 1293)),
    0, 5, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0229 : BasePool := (.leaf ⟨((2325, 1728, -6804), (-6480,
    3285, -1380), (2700, 6396, 2547)), 0, 6,
    9, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0230 : BasePool := (.node gPool3p47_pool47_part_0228
    gPool3p47_pool47_part_0229)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0231 : BasePool := (.leaf ⟨((1105, 5950, 4250), (950,
    4145,
    -6050), (-7250, 1450, -145)), 2, 0,
    10, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0232 : BasePool := (.leaf ⟨((-387, -6840, -2784), (-6984,
    1245, -2088), (2400, 2520, -6525)), 0, 3, 15,
    4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0233 : BasePool := (.node gPool3p47_pool47_part_0231
    gPool3p47_pool47_part_0232)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0234 : BasePool := (.node gPool3p47_pool47_part_0230
    gPool3p47_pool47_part_0233)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0235 : BasePool := (.node gPool3p47_pool47_part_0227
    gPool3p47_pool47_part_0234)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0236 : BasePool := (.leaf ⟨((-2781, 5592, 3960), (-408,
    4131, -6120), (-6840, -2520,
    -1245)), 0, 1, 5, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0237 : BasePool := (.leaf ⟨((3051, 468, -6720), (-6732,
    -51,
    -3060), (-240, 7380, 405)), 0,
    1, 13, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0238 : BasePool := (.node gPool3p47_pool47_part_0236
    gPool3p47_pool47_part_0237)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0239 : BasePool := (.leaf ⟨((3151, 5110, 4318), (-518,
    4945,
    -5474), (-6670, 2030, 2465)), 1,
    2, 1, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0240 : BasePool := (.leaf ⟨((671, -3850, 6278), (-7322,
    -1025, 154), (790, -6230, -3905)), 1, 2, 14,
    18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0241 : BasePool := (.node gPool3p47_pool47_part_0239
    gPool3p47_pool47_part_0240)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0242 : BasePool := (.node gPool3p47_pool47_part_0238
    gPool3p47_pool47_part_0241)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0243 : BasePool := (.leaf ⟨((-545, -2030, 7090), (2254,
    -6815, -1778), (7022, 2030, 1121)),
    1, 2, 16, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0244 : BasePool := (.leaf ⟨((3631, -4010, -5042), (6442,
    2305, 2806), (50, -5770, 4625)), 1, 2, 16,
    19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0245 : BasePool := (.node gPool3p47_pool47_part_0243
    gPool3p47_pool47_part_0244)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0246 : BasePool := (.leaf ⟨((-527, 1150, -7286), (7310,
    -895, -670), (-986, -7250, -1073)), 1, 2,
    17, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0247 : BasePool := (.leaf ⟨((2191, 6910, 1462), (-6962,
    1855, 1666), (1190, -1870, 7055)), 1, 3, 1,
    7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0248 : BasePool := (.node gPool3p47_pool47_part_0246
    gPool3p47_pool47_part_0247)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0249 : BasePool := (.node gPool3p47_pool47_part_0245
    gPool3p47_pool47_part_0248)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0250 : BasePool := (.node gPool3p47_pool47_part_0242
    gPool3p47_pool47_part_0249)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0251 : BasePool := (.node gPool3p47_pool47_part_0235
    gPool3p47_pool47_part_0250)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0252 : BasePool := (.node gPool3p47_pool47_part_0220
    gPool3p47_pool47_part_0251)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0253 : BasePool := (.node gPool3p47_pool47_part_0189
    gPool3p47_pool47_part_0252)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0254 : BasePool := (.node gPool3p47_pool47_part_0126
    gPool3p47_pool47_part_0253)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0255 : BasePool := (.leaf ⟨((-2095, 5570, -4390),
    (446, -4465, -5878), (-7078, -1930, 929)), 1, 3, 9, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0256 : BasePool := (.leaf ⟨((-2095, -7090, 170), (6782,
    -1951, 2210), (-2074, 782, 7055)), 1, 4, 1, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0257 : BasePool := (.node gPool3p47_pool47_part_0255
    gPool3p47_pool47_part_0256)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0258 : BasePool := (.leaf ⟨((5713, 1666, 4390), (-4466,
    4063, 4270), (-1450, -5950, 4145)), 1, 4, 3, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0259 : BasePool := (.leaf ⟨((-5441, -4262, -2630), (4790,
    -3295, -4570), (1462, -5066, 5185)), 1, 4, 5, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0260 : BasePool := (.node gPool3p47_pool47_part_0258
    gPool3p47_pool47_part_0259)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0261 : BasePool := (.node gPool3p47_pool47_part_0257
    gPool3p47_pool47_part_0260)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0262 : BasePool := (.leaf ⟨((4193, 6026, 890),
    (-5974, 3857, 2030), (1190, -1870, 7055)), 1, 4, 10, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0263 : BasePool := (.leaf ⟨((799, -782, -7310), (1010,
    7295, -670), (7282, -926, 895)), 1, 4, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0264 : BasePool := (.node gPool3p47_pool47_part_0262
    gPool3p47_pool47_part_0263)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0265 : BasePool := (.leaf ⟨((-1265, -2, -7286), (4030,
    -6161, -698), (-6070, -4090, 1055)), 1, 5, 10, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0266 : BasePool := (.leaf ⟨((-5105, 1450, -5150), (4250,
    5423, -2686), (3250, -4814, -4577)), 1, 5, 13, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0267 : BasePool := (.node gPool3p47_pool47_part_0265
    gPool3p47_pool47_part_0266)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0268 : BasePool := (.node gPool3p47_pool47_part_0264
    gPool3p47_pool47_part_0267)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0269 : BasePool := (.node gPool3p47_pool47_part_0261
    gPool3p47_pool47_part_0268)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0270 : BasePool := (.leaf ⟨((4655,
    -1330, -5590), (-1630, 6593, -2926), (5510, 3074, 3857)), 1, 5, 16, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0271 : BasePool := (.leaf ⟨((-5185, 2078,
    -4846), (-4930, -4321, 3422), (-1870, 5630, 4415)), 1, 5, 18, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0272 : BasePool := (.node gPool3p47_pool47_part_0270
    gPool3p47_pool47_part_0271)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0273 : BasePool := (.leaf ⟨((1055,
    -5410, 4930), (-2402, -4961, -4930), (6914, -898, -2465)), 2, 1, 1, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0274 : BasePool := (.leaf ⟨((-6655,
    -2890, -1430), (442, 2431, -6970), (3194, -6358, -2015)), 2, 1, 2, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0275 : BasePool := (.node gPool3p47_pool47_part_0273
    gPool3p47_pool47_part_0274)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0276 : BasePool := (.node gPool3p47_pool47_part_0272
    gPool3p47_pool47_part_0275)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0277 : BasePool := (.leaf ⟨((-671, -2378, -6970), (-6970,
    2465, -170), (2378, 6554, -2465)), 2, 1, 4, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0278 : BasePool := (.leaf ⟨((-335, 3970, 6230), (-2402,
    5839, -3850), (-6986, -2198, 1025)), 2, 1, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0279 : BasePool := (.node gPool3p47_pool47_part_0277
    gPool3p47_pool47_part_0278)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0280 : BasePool := (.leaf ⟨((6433, 1294, 3410), (1694,
    -7183, -470), (3230, 1190, -6545)), 2, 1, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0281 : BasePool := (.leaf ⟨((-5263, 3866, -3470), (5066,
    4913, -2210), (1150, -3950, -6145)), 2, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0282 : BasePool := (.node gPool3p47_pool47_part_0280
    gPool3p47_pool47_part_0281)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0283 : BasePool := (.node gPool3p47_pool47_part_0279
    gPool3p47_pool47_part_0282)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0284 : BasePool := (.node gPool3p47_pool47_part_0276
    gPool3p47_pool47_part_0283)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0285 : BasePool := (.node gPool3p47_pool47_part_0269
    gPool3p47_pool47_part_0284)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0286 : BasePool := (.leaf ⟨((-3199, 5018, 4390), (-2650,
    -5425, 4270), (6118, 274, 4145)),
    2, 1, 13, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0287 : BasePool := (.leaf ⟨((-4097, 1654, 5930), (-6154,
    -1297, -3890), (170, -7090, 2095)), 2, 1,
    17, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0288 : BasePool := (.node gPool3p47_pool47_part_0286
    gPool3p47_pool47_part_0287)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0289 : BasePool := (.leaf ⟨((1793, -70, 7174), (4970,
    5345,
    -1190), (-5174, 5110, 1343)), 2, 2,
    4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0290 : BasePool := (.leaf ⟨((2017, 2410, -6694), (-7030,
    1745, -1490), (1094, 6770, 2767)), 2, 2, 6,
    22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0291 : BasePool := (.node gPool3p47_pool47_part_0289
    gPool3p47_pool47_part_0290)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0292 : BasePool := (.node gPool3p47_pool47_part_0288
    gPool3p47_pool47_part_0291)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0293 : BasePool := (.leaf ⟨((-1871, 2290, -6778), (2878,
    6655, 1454), (6550, -2270, -2575)),
    2, 2, 7, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0294 : BasePool := (.leaf ⟨((1871, 1370, -7022), (3722,
    -6385, -254), (-6110, -3470, -2305)), 2, 2,
    10, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0295 : BasePool := (.node gPool3p47_pool47_part_0293
    gPool3p47_pool47_part_0294)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0296 : BasePool := (.leaf ⟨((-607, -1450, -7226), (-7370,
    145, 590), (26, 7250, -1457)), 2, 2,
    13, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0297 : BasePool := (.leaf ⟨((-4369, -3190, -5042),
    (-5542,
    -145, 4894), (-2210, 6670, -2305)), 2, 2, 18,
    2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0298 : BasePool := (.node gPool3p47_pool47_part_0296
    gPool3p47_pool47_part_0297)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0299 : BasePool := (.node gPool3p47_pool47_part_0295
    gPool3p47_pool47_part_0298)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0300 : BasePool := (.node gPool3p47_pool47_part_0292
    gPool3p47_pool47_part_0299)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0301 : BasePool := (.leaf ⟨((-4561, 1190, 5698), (2198,
    7055, 286), (-5390, 1870,
    -4705)), 2, 3, 2, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0302 : BasePool := (.leaf ⟨((2737, -1190, -6766), (230,
    7295, -1190), (6866, 230, 2737)),
    2, 3, 4, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0303 : BasePool := (.node gPool3p47_pool47_part_0301
    gPool3p47_pool47_part_0302)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0304 : BasePool := (.leaf ⟨((-4063, -1330, 6034), (5950,
    1105, 4250), (-1666, 7190, 463)),
    2, 3, 17, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0305 : BasePool := (.leaf ⟨((-4097, -5930, -1654), (170,
    -2095, 7090), (-6154, 3890, 1297)), 2, 3,
    18, 17⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0306 : BasePool := (.node gPool3p47_pool47_part_0304
    gPool3p47_pool47_part_0305)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0307 : BasePool := (.node gPool3p47_pool47_part_0303
    gPool3p47_pool47_part_0306)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0308 : BasePool := (.leaf ⟨((-2015, 6970, 1430), (6358,
    2431, -2890), (-3194, 442,
    -6655)), 2, 4, 2, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0309 : BasePool := (.leaf ⟨((-5423, -986, -4930), (-5014,
    527, 5410), (-370, 7310,
    -1055)), 2, 4, 3, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0310 : BasePool := (.node gPool3p47_pool47_part_0308
    gPool3p47_pool47_part_0309)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0311 : BasePool := (.leaf ⟨((-799, -4318, 5950), (2750,
    5375, 4270), (-6818, 2674,
    1025)), 2, 4, 5, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0312 : BasePool := (.leaf ⟨((-2639, 5902, 3590), (290,
    -3745, 6370), (6902, 2414, 1105)),
    2, 4, 5, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0313 : BasePool := (.node gPool3p47_pool47_part_0311
    gPool3p47_pool47_part_0312)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0314 : BasePool := (.node gPool3p47_pool47_part_0310
    gPool3p47_pool47_part_0313)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0315 : BasePool := (.node gPool3p47_pool47_part_0307
    gPool3p47_pool47_part_0314)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0316 : BasePool := (.node gPool3p47_pool47_part_0300
    gPool3p47_pool47_part_0315)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0317 : BasePool := (.node gPool3p47_pool47_part_0285
    gPool3p47_pool47_part_0316)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0318 : BasePool := (.leaf ⟨((-5423, -986, -4930), (-4486,
    4223, 4090), (2270, 5990, -3695)), 2, 4, 6, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0319 : BasePool := (.leaf ⟨((-6335, -1670, -3430),
    (-3802,
    3311,
    5410), (314, 6398, -3695)), 2, 4, 7, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0320 : BasePool := (.node gPool3p47_pool47_part_0318
    gPool3p47_pool47_part_0319)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0321 : BasePool := (.leaf ⟨((-527, -2414, -6970), (-5986,
    4223,
    -1010), (4310, 5570, -2255)), 2, 4, 7, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0322 : BasePool := (.leaf ⟨((-2575, -6550, -2270), (502,
    2239,
    -7030), (6914, -2602, -335)), 2, 4, 16, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0323 : BasePool := (.node gPool3p47_pool47_part_0321
    gPool3p47_pool47_part_0322)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0324 : BasePool := (.node gPool3p47_pool47_part_0320
    gPool3p47_pool47_part_0323)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0325 : BasePool := (.leaf ⟨((6239, -3502, 1870),
    (-1870, -5665, -4370), (3502, 3214, -5665)), 2, 4, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0326 : BasePool := (.leaf ⟨((5185, -2822, 4454),
    (-4730, 271, 5678), (-2330, -6830, -1615)), 2, 5, 1, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0327 : BasePool := (.node gPool3p47_pool47_part_0325
    gPool3p47_pool47_part_0326)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0328 : BasePool := (.leaf ⟨((2015, -6358,
    -3194), (6970, 2431, -442), (1430, -2890, 6655)), 2, 5, 3, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0329 : BasePool := (.leaf ⟨((-1105, 4250, 5950),
    (-7190, 463, -1666), (-1330, -6034, 4063)), 2, 5, 4, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0330 : BasePool := (.node gPool3p47_pool47_part_0328
    gPool3p47_pool47_part_0329)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0331 : BasePool := (.node gPool3p47_pool47_part_0327
    gPool3p47_pool47_part_0330)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0332 : BasePool := (.node gPool3p47_pool47_part_0324
    gPool3p47_pool47_part_0331)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0333 : BasePool := (.leaf ⟨((385, 6538, 3434), (-7370,
    559,
    -238), (-470, -3410, 6545)), 2, 5, 4, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0334 : BasePool := (.leaf ⟨((-2095,
    3890, -5930), (-7090, -1297, 1654), (-170, 6154, 4097)), 2, 5, 7, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0335 : BasePool := (.node gPool3p47_pool47_part_0333
    gPool3p47_pool47_part_0334)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0336 : BasePool := (.leaf ⟨((545,
    -3934, 6238), (-4130, -5345, -3010), (6110, -3262, -2591)), 2, 5, 10, 6⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0337 : BasePool := (.leaf ⟨((-2975,
    -5006, -4558), (3230, -5425, 3850), (-5950, -442, 4369)), 2, 5, 17, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0338 : BasePool := (.node gPool3p47_pool47_part_0336
    gPool3p47_pool47_part_0337)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0339 : BasePool := (.node gPool3p47_pool47_part_0335
    gPool3p47_pool47_part_0338)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0340 : BasePool := (.leaf ⟨((-5185, 3782, -3674), (5270,
    3551, -3782), (-170, -5270, -5185)), 2, 5, 18, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0341 : BasePool := (.leaf ⟨((7105, 1798, 986), (-1190,
    6511,
    -3298), (-1670, 3010, 6545)), 2, 6, 4, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0342 : BasePool := (.node gPool3p47_pool47_part_0340
    gPool3p47_pool47_part_0341)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0343 : BasePool := (.leaf ⟨((-6895, -406, -2642), (2330,
    -4495, -5390), (-1310, -5858, 4319)), 2, 6, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0344 : BasePool := (.leaf ⟨((4705, 3190, 4730), (-4730,
    -1247, 5546), (3190, -6554, 1247)), 2, 6, 10, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0345 : BasePool := (.node gPool3p47_pool47_part_0343
    gPool3p47_pool47_part_0344)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0346 : BasePool := (.node gPool3p47_pool47_part_0342
    gPool3p47_pool47_part_0345)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0347 : BasePool := (.node gPool3p47_pool47_part_0339
    gPool3p47_pool47_part_0346)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0348 : BasePool := (.node gPool3p47_pool47_part_0332
    gPool3p47_pool47_part_0347)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0349 : BasePool := (.leaf ⟨((-1855, -682, 7126), (-4010,
    -5999, -1618), (5930, -4270,
    1135)), 2, 6, 12, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0350 : BasePool := (.leaf ⟨((1615, -6602, -2914), (-5270,
    961, -5098), (4930, 3190,
    -4495)), 2, 6, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0351 : BasePool := (.node gPool3p47_pool47_part_0349
    gPool3p47_pool47_part_0350)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0352 : BasePool := (.leaf ⟨((6959, 1462, 2030), (-890,
    7055,
    -2030), (-2338, 1666,
    6815)), 3, 1, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0353 : BasePool := (.leaf ⟨((383, -1406, 7250), (2606,
    -6767, -1450), (6910, 2630, 145)), 3,
    1, 10, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0354 : BasePool := (.node gPool3p47_pool47_part_0352
    gPool3p47_pool47_part_0353)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0355 : BasePool := (.node gPool3p47_pool47_part_0351
    gPool3p47_pool47_part_0354)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0356 : BasePool := (.leaf ⟨((1343, 2074, -6970), (2326,
    6593, 2410), (6890, -2630,
    545)), 3, 1, 12, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0357 : BasePool := (.leaf ⟨((2689, -898, -6830), (1090,
    7295, -530), (6802, -814, 2785)),
    3, 1, 12, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0358 : BasePool := (.node gPool3p47_pool47_part_0356
    gPool3p47_pool47_part_0357)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0359 : BasePool := (.leaf ⟨((4223, 5914, 1370), (-86,
    1727,
    -7190), (-6070, 4090, 1055)),
    3, 1, 16, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0360 : BasePool := (.leaf ⟨((3905, 4930, 3890), (3106,
    2465,
    -6242), (-5458, 4930, -769)), 3, 2,
    3, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0361 : BasePool := (.node gPool3p47_pool47_part_0359
    gPool3p47_pool47_part_0360)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0362 : BasePool := (.node gPool3p47_pool47_part_0358
    gPool3p47_pool47_part_0361)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0363 : BasePool := (.node gPool3p47_pool47_part_0355
    gPool3p47_pool47_part_0362)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0364 : BasePool := (.leaf ⟨((-671, -6970, -2378), (-2378,
    2465, -6554), (6970,
    170, -2465)), 3, 2, 3, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0365 : BasePool := (.leaf ⟨((895, 5270, 5110), (5446,
    2975,
    -4022), (-4922, 4250,
    -3521)), 3, 2, 3, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0366 : BasePool := (.node gPool3p47_pool47_part_0364
    gPool3p47_pool47_part_0365)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0367 : BasePool := (.leaf ⟨((2465, 6970, 170), (-5626,
    2095,
    -4318), (-4118, 1310,
    6001)), 3, 2, 4, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0368 : BasePool := (.leaf ⟨((1711, 6230, 3598), (-6902,
    2465, -986), (-2030, -3130, 6385)),
    3, 2, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0369 : BasePool := (.node gPool3p47_pool47_part_0367
    gPool3p47_pool47_part_0368)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0370 : BasePool := (.node gPool3p47_pool47_part_0366
    gPool3p47_pool47_part_0369)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0371 : BasePool := (.leaf ⟨((4705, 4730, 3190), (-5434,
    4975, 638), (-1738, -2750,
    6641)), 3, 2, 13, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0372 : BasePool := (.leaf ⟨((2273, 1450, -6886), (-7030,
    145, -2290), (-314, 7250, 1423)),
    3, 2, 14, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0373 : BasePool := (.node gPool3p47_pool47_part_0371
    gPool3p47_pool47_part_0372)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0374 : BasePool := (.leaf ⟨((-4913, -3430, -4334),
    (-5270,
    4655, 2290), (1666, 4610,
    -5537)), 3, 2, 17, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0375 : BasePool := (.leaf ⟨((-271, -4730, 5678), (-2822,
    -5185, -4454), (6830, -2330,
    -1615)), 3, 3, 1, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0376 : BasePool := (.node gPool3p47_pool47_part_0374
    gPool3p47_pool47_part_0375)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0377 : BasePool := (.node gPool3p47_pool47_part_0373
    gPool3p47_pool47_part_0376)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0378 : BasePool := (.node gPool3p47_pool47_part_0370
    gPool3p47_pool47_part_0377)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0379 : BasePool := (.node gPool3p47_pool47_part_0363
    gPool3p47_pool47_part_0378)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0380 : BasePool := (.node gPool3p47_pool47_part_0348
    gPool3p47_pool47_part_0379)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0381 : BasePool := (.node gPool3p47_pool47_part_0317
    gPool3p47_pool47_part_0380)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0382 : BasePool := (.leaf ⟨((-7295, 230,
    -1190), (554, -5825, -4522), (-1078, -4550, 5729)), 3, 3, 4, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0383 : BasePool := (.leaf ⟨((-65, 3470, -6530),
    (4094, 5455, 2858), (6158, -3590, -1969)), 3, 3, 6, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0384 : BasePool := (.node gPool3p47_pool47_part_0382
    gPool3p47_pool47_part_0383)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0385 : BasePool := (.leaf ⟨((5825, -2270, 3950),
    (-2546, 3695, 5878), (-3778, -5990, 2129)), 3, 3, 10, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0386 : BasePool := (.leaf ⟨((1841, 6562, 2870), (50,
    -2975, 6770), (7162, -1666, -785)), 3, 4, 2, 25⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0387 : BasePool := (.node gPool3p47_pool47_part_0385
    gPool3p47_pool47_part_0386)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0388 : BasePool := (.node gPool3p47_pool47_part_0384
    gPool3p47_pool47_part_0387)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0389 : BasePool := (.leaf ⟨((6719, 2158, 2210),
    (-2210, 7055, -170), (-2158, -506, 7055)), 3, 4, 4, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0390 : BasePool := (.leaf ⟨((5311, 5102, 670), (3950,
    -3425, -5230), (-3298, 4114, -5185)), 3, 4, 9, 9⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0391 : BasePool := (.node gPool3p47_pool47_part_0389
    gPool3p47_pool47_part_0390)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0392 : BasePool := (.leaf ⟨((1601, 6082, 3890),
    (-5710, 3505, -3130), (-4418, -2326, 5455)), 3, 4, 10, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0393 : BasePool := (.leaf ⟨((-2975, -5950, -3230),
    (1618, 2801, -6650), (6574, -3382, 175)), 3, 4, 10, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0394 : BasePool := (.node gPool3p47_pool47_part_0392
    gPool3p47_pool47_part_0393)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0395 : BasePool := (.node gPool3p47_pool47_part_0391
    gPool3p47_pool47_part_0394)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0396 : BasePool := (.node gPool3p47_pool47_part_0388
    gPool3p47_pool47_part_0395)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0397 : BasePool := (.leaf ⟨((3569, -2942, -5770), (-670,
    6385, -3670), (6442, 2294, 2815)), 3, 4, 12, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0398 : BasePool := (.leaf ⟨((-5839, 502, -4510), (-2630,
    5615, 4030), (3698, 4786, -4255)), 3, 4, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0399 : BasePool := (.node gPool3p47_pool47_part_0397
    gPool3p47_pool47_part_0398)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0400 : BasePool := (.leaf ⟨((-1903, 4954, 5150), (5654,
    4303, -2050), (-4370, 3410, -4895)), 3, 4, 16, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0401 : BasePool := (.leaf ⟨((3281, 1342, -6490), (1870,
    -7135, -530), (-6358, -1406, -3505)), 3, 4, 17, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0402 : BasePool := (.node gPool3p47_pool47_part_0400
    gPool3p47_pool47_part_0401)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0403 : BasePool := (.node gPool3p47_pool47_part_0399
    gPool3p47_pool47_part_0402)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0404 : BasePool := (.leaf ⟨((1615, -1870, 6970), (5678,
    -4079, -2410), (4454, 5878, 545)), 3, 4,
    18, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0405 : BasePool := (.leaf ⟨((2465, -986, 6902), (3430,
    6545,
    -290), (-6070, 3298, 2639)), 3, 5, 2, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0406 : BasePool := (.node gPool3p47_pool47_part_0404
    gPool3p47_pool47_part_0405)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0407 : BasePool := (.leaf ⟨((1615, 7106, 1258), (1630,
    -1615, 7030), (7030, -1258, -1919)), 3, 5, 3, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0408 : BasePool := (.leaf ⟨((4145, -5306, -3058), (-2870,
    -4945, 4690), (-5410, -1442, -4831)), 3, 5, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0409 : BasePool := (.node gPool3p47_pool47_part_0407
    gPool3p47_pool47_part_0408)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0410 : BasePool := (.node gPool3p47_pool47_part_0406
    gPool3p47_pool47_part_0409)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0411 : BasePool := (.node gPool3p47_pool47_part_0403
    gPool3p47_pool47_part_0410)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0412 : BasePool := (.node gPool3p47_pool47_part_0396
    gPool3p47_pool47_part_0411)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0413 : BasePool := (.leaf ⟨((625, 7358, 394), (5150,
    -719,
    5258), (5270, -170,
    -5185)), 3, 5, 7, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0414 : BasePool := (.leaf ⟨((-545, 4130, -6110), (-7090,
    1393, 1574), (2030, 5974, 3857)),
    3, 5, 12, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0415 : BasePool := (.node gPool3p47_pool47_part_0413
    gPool3p47_pool47_part_0414)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0416 : BasePool := (.leaf ⟨((895, -3430, 6490), (6250,
    -3073, -2486), (3850, 5786, 2527)),
    3, 6, 7, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0417 : BasePool := (.leaf ⟨((-3295, 370, -6610), (1090,
    7313, -134), (6530, -1034, -3313)), 3, 6,
    9, 21⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0418 : BasePool := (.node gPool3p47_pool47_part_0416
    gPool3p47_pool47_part_0417)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0419 : BasePool := (.node gPool3p47_pool47_part_0415
    gPool3p47_pool47_part_0418)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0420 : BasePool := (.leaf ⟨((1105, 7190, 1330), (4250,
    463,
    -6034), (-5950, 1666,
    -4063)), 3, 6, 17, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0421 : BasePool := (.leaf ⟨((-401, 1682, 7190), (-5710,
    4495, -1370), (-4682, -5626,
    1055)), 4, 1, 5, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0422 : BasePool := (.node gPool3p47_pool47_part_0420
    gPool3p47_pool47_part_0421)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0423 : BasePool := (.leaf ⟨((1937, -2834, 6550), (-1534,
    6463, 3250), (-6970, -2210,
    1105)), 4, 1, 5, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0424 : BasePool := (.leaf ⟨((4975, 2750, 4730), (-638,
    6641,
    -3190), (-5434, 1738, 4705)),
    4, 1, 6, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0425 : BasePool := (.node gPool3p47_pool47_part_0423
    gPool3p47_pool47_part_0424)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0426 : BasePool := (.node gPool3p47_pool47_part_0422
    gPool3p47_pool47_part_0425)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0427 : BasePool := (.node gPool3p47_pool47_part_0419
    gPool3p47_pool47_part_0426)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0428 : BasePool := (.leaf ⟨((-6305, 1010, -3730), (3662,
    3841, -5150),
    (1234, -6238, -3775)), 4, 1, 6, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0429 : BasePool := (.leaf ⟨((-161, -2650, 6902), (-6698,
    2975, 986), (-3130,
    -6230, -2465)), 4, 2, 4, 4⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0430 : BasePool := (.node gPool3p47_pool47_part_0428
    gPool3p47_pool47_part_0429)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0431 : BasePool := (.leaf ⟨((4303, -2050, 5654), (3410,
    -4895, -4370),
    (4954, 5150, -1903)), 4, 2, 6, 10⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0432 : BasePool := (.leaf ⟨((-2255, 5570, 4310), (-6974,
    -1135, -2182),
    (-982, -4730, 5599)), 4, 2, 13, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0433 : BasePool := (.node gPool3p47_pool47_part_0431
    gPool3p47_pool47_part_0432)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0434 : BasePool := (.node gPool3p47_pool47_part_0430
    gPool3p47_pool47_part_0433)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0435 : BasePool := (.leaf ⟨((1105, 170, 7310), (-7226,
    -1105, 1118), (1118, -7310, 1)), 4, 3, 3, 19⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0436 : BasePool := (.leaf ⟨((-3263, -6550, -1066), (-170,
    -1105,
    7310), (-6634, 3250, 337)), 4, 3, 6, 11⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0437 : BasePool := (.node gPool3p47_pool47_part_0435
    gPool3p47_pool47_part_0436)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0438 : BasePool := (.leaf ⟨((1777, -5350, -4786), (1930,
    5105,
    -4990), (6914, -50, 2623)), 4, 3, 10, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0439 : BasePool := (.leaf ⟨((6593, 2410, 2326), (-2630,
    545,
    6890),
    (2074, -6970, 1343)), 4, 3, 15, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0440 : BasePool := (.node gPool3p47_pool47_part_0438
    gPool3p47_pool47_part_0439)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0441 : BasePool := (.node gPool3p47_pool47_part_0437
    gPool3p47_pool47_part_0440)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0442 : BasePool := (.node gPool3p47_pool47_part_0434
    gPool3p47_pool47_part_0441)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0443 : BasePool := (.node gPool3p47_pool47_part_0427
    gPool3p47_pool47_part_0442)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0444 : BasePool := (.node gPool3p47_pool47_part_0412
    gPool3p47_pool47_part_0443)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0445 : BasePool := (.leaf ⟨((-2975,
    -1270, 6650), (-6154, 3535, -2078), (-2822, -6370, -2479)), 4, 3, 18, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0446 : BasePool := (.leaf ⟨((3775,
    4250, 4730), (1882, -6001, 3890), (6074, -782, -4145)), 4, 4, 3, 18⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0447 : BasePool := (.node gPool3p47_pool47_part_0445
    gPool3p47_pool47_part_0446)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0448 : BasePool := (.leaf ⟨((1727,
    -86, -7190), (5914, 4223, 1370), (4090, -6070, 1055)), 4, 4, 7, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0449 : BasePool := (.leaf ⟨((-5249, -4618,
    -2410), (-3190, 145, 6670), (-4118, 5774, -2095)), 4, 4, 9, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0450 : BasePool := (.node gPool3p47_pool47_part_0448
    gPool3p47_pool47_part_0449)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0451 : BasePool := (.node gPool3p47_pool47_part_0447
    gPool3p47_pool47_part_0450)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0452 : BasePool := (.leaf ⟨((5537, 4234, 2470), (3034,
    -5887, 3290), (3850, -1450, -6145)), 4, 4, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0453 : BasePool := (.leaf ⟨((3311, 3802, 5410), (1670,
    -6335, 3430), (6398, -314, -3695)), 4, 4, 10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0454 : BasePool := (.node gPool3p47_pool47_part_0452
    gPool3p47_pool47_part_0453)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0455 : BasePool := (.leaf ⟨((2111, 6202, 3430), (1610,
    -3905, 6070), (6902, -986, -2465)), 4, 4, 13, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0456 : BasePool := (.leaf ⟨((2095, -5626, -4318), (6970,
    2465, 170), (1310, -4118, 6001)), 4, 5, 1, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0457 : BasePool := (.node gPool3p47_pool47_part_0455
    gPool3p47_pool47_part_0456)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0458 : BasePool := (.node gPool3p47_pool47_part_0454
    gPool3p47_pool47_part_0457)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0459 : BasePool := (.node gPool3p47_pool47_part_0451
    gPool3p47_pool47_part_0458)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0460 : BasePool := (.leaf ⟨((-3295, -782, 6574), (6610,
    -799, 3218), (370, 7310, 1055)), 4, 5, 3, 5⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0461 : BasePool := (.leaf ⟨((-3295, 2206, -6242), (-6530,
    65, 3470), (1090, 7058, 1919)), 4, 5, 10, 23⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0462 : BasePool := (.node gPool3p47_pool47_part_0460
    gPool3p47_pool47_part_0461)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0463 : BasePool := (.leaf ⟨((895, -3850, -6250), (5110,
    4847, -2254), (5270, -4046, 3247)), 4, 5, 16, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0464 : BasePool := (.leaf ⟨((-5425, 442, -5006), (3850,
    -4369, -4558), (-3230, -5950, 2975)), 4, 6, 3, 14⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0465 : BasePool := (.node gPool3p47_pool47_part_0463
    gPool3p47_pool47_part_0464)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0466 : BasePool := (.node gPool3p47_pool47_part_0462
    gPool3p47_pool47_part_0465)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0467 : BasePool := (.leaf ⟨((7055, 1666, 1462), (-2030,
    6815, 2030), (-890, -2338, 6959)), 4, 6, 10, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0468 : BasePool := (.leaf ⟨((6815, 406, 2842), (-2870,
    785,
    6770), (70, -7342, 881)), 4, 6, 12, 22⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0469 : BasePool := (.node gPool3p47_pool47_part_0467
    gPool3p47_pool47_part_0468)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0470 : BasePool := (.leaf ⟨((799, -782, 7310), (-4318,
    -6001, -170), (5950, -4250, -1105)), 2, 4, 0, 15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0471 : BasePool := (.leaf ⟨((-3247, 4046, -5270), (4930,
    -2465, -4930), (-4454, -5678, -1615)), 2, 4, 0, 7⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0472 : BasePool := (.node gPool3p47_pool47_part_0470
    gPool3p47_pool47_part_0471)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0473 : BasePool := (.node gPool3p47_pool47_part_0469
    gPool3p47_pool47_part_0472)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0474 : BasePool := (.node gPool3p47_pool47_part_0466
    gPool3p47_pool47_part_0473)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0475 : BasePool := (.node gPool3p47_pool47_part_0459
    gPool3p47_pool47_part_0474)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0476 : BasePool := (.leaf ⟨((-145, -590, -7370), (3190,
    -6655, 470), (-6670, -3170, 385)),
    4, 0, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0477 : BasePool := (.leaf ⟨((-6305, 1210, -3670), (1010,
    7295, 670), (3730, 70, -6385)), 2, 0, 9,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0478 : BasePool := (.node gPool3p47_pool47_part_0476
    gPool3p47_pool47_part_0477)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0479 : BasePool := (.leaf ⟨((-4255, -5830, -1610),
    (-4030,
    1265, 6070), (-4510, 4370, -3905)), 2, 0,
    10, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0480 : BasePool := (.leaf ⟨((-4255, -4030, 4510), (-5830,
    1265, -4370), (1610, -6070, -3905)), 2, 0, 16,
    13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0481 : BasePool := (.node gPool3p47_pool47_part_0479
    gPool3p47_pool47_part_0480)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0482 : BasePool := (.node gPool3p47_pool47_part_0478
    gPool3p47_pool47_part_0481)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0483 : BasePool := (.leaf ⟨((-145, 7370, 590), (-6554,
    145,
    -3422), (-3422, -590, 6529)), 1,
    2, 13, 30⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0484 : BasePool := (.leaf ⟨((-5185, -4930, -1870), (5234,
    -4495, -2662), (638, -3190, 6641)), 1, 3,
    6, 3⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0485 : BasePool := (.node gPool3p47_pool47_part_0483
    gPool3p47_pool47_part_0484)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0486 : BasePool := (.leaf ⟨((-959, -5510, -4838), (-3962,
    4495, -4334), (6170, 2030, -3535)), 1,
    3, 10, 2⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0487 : BasePool := (.leaf ⟨((-2927, -2570, 6286), (1190,
    6545, 3230), (-6686, 2290, -2177)), 1, 3, 12,
    15⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0488 : BasePool := (.node gPool3p47_pool47_part_0486
    gPool3p47_pool47_part_0487)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0489 : BasePool := (.node gPool3p47_pool47_part_0485
    gPool3p47_pool47_part_0488)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0490 : BasePool := (.node gPool3p47_pool47_part_0482
    gPool3p47_pool47_part_0489)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0491 : BasePool := (.leaf ⟨((1073, 5930, 4286), (-5510,
    3505, -3470), (-4814, -2690,
    4927)), 1, 3, 15, 29⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0492 : BasePool := (.leaf ⟨((4591, 562, 5770), (-5150,
    3775,
    3730), (-2662, -6334, 2735)),
    1, 4, 12, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0493 : BasePool := (.node gPool3p47_pool47_part_0491
    gPool3p47_pool47_part_0492)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0494 : BasePool := (.leaf ⟨((4783, 4006, 3970), (1594,
    4033,
    -5990), (-5410, 4730, 1745)),
    1, 4, 13, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0495 : BasePool := (.leaf ⟨((4255, -3698, 4786), (-4510,
    -5839, -502), (4030, -2630, -5615)), 1,
    5, 7, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0496 : BasePool := (.node gPool3p47_pool47_part_0494
    gPool3p47_pool47_part_0495)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0497 : BasePool := (.node gPool3p47_pool47_part_0493
    gPool3p47_pool47_part_0496)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0498 : BasePool := (.leaf ⟨((-5345, -2534, 4438), (70,
    6385,
    3730), (-5110, 2738,
    -4591)), 1, 5, 7, 27⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0499 : BasePool := (.leaf ⟨((-4495, 5510, 2030), (2330,
    -673, 6986), (5390, 4886, -1327)),
    1, 5, 16, 13⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0500 : BasePool := (.node gPool3p47_pool47_part_0498
    gPool3p47_pool47_part_0499)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0501 : BasePool := (.leaf ⟨((-3745, 1610, 6170), (-5270,
    3247, -4046), (-3590, -6446,
    -497)), 1, 6, 12, 20⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0502 : BasePool := (.leaf ⟨((65, -2470, 6970), (7306,
    -1055,
    -442), (1142, 6890, 2431)),
    2, 2, 1, 16⟩)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0503 : BasePool := (.node gPool3p47_pool47_part_0501
    gPool3p47_pool47_part_0502)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0504 : BasePool := (.node gPool3p47_pool47_part_0500
    gPool3p47_pool47_part_0503)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0505 : BasePool := (.node gPool3p47_pool47_part_0497
    gPool3p47_pool47_part_0504)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0506 : BasePool := (.node gPool3p47_pool47_part_0490
    gPool3p47_pool47_part_0505)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0507 : BasePool := (.node gPool3p47_pool47_part_0475
    gPool3p47_pool47_part_0506)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0508 : BasePool := (.node gPool3p47_pool47_part_0444
    gPool3p47_pool47_part_0507)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0509 : BasePool := (.node gPool3p47_pool47_part_0381
    gPool3p47_pool47_part_0508)
/-- Generated certificate helper. -/
noncomputable abbrev gPool3p47_pool47_part_0510 : BasePool := (.node gPool3p47_pool47_part_0254
    gPool3p47_pool47_part_0509)

/-- Generated certificate root. -/
noncomputable def pool47 : BasePool := gPool3p47_pool47_part_0510

theorem pool47_ok : poolValid 17 29 dirs17 dirs29 pool47 = true := by
  decide +kernel

end Sun273568.Quad.Geo3
