/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x10 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x10f1` for the tripleq17x10face1 case. -/
noncomputable def q17x10f1_part_0000 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0001 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0002 : Tree := (.leaf [o17x3816,o17x3565,o17x5968,o17x5910])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0003 : Tree := (.leaf [o17x5875,o17x3565])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0004 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0005 : Tree := (.split
    [o17x5732,o17x3412,o17x5748,o17x5788,o17x5902] q17x10f1_part_0001 q17x10f1_part_0002
    q17x10f1_part_0003 q17x10f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0006 : Tree := (.leaf [o17x5656])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0007 : Tree := (.leaf [o17x5748,o17x3565])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0008 : Tree := (.leaf [o17x5656,o17x3821,o17x3565])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0009 : Tree := (.leaf [o17x5732])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0010 : Tree := (.split
    [o17x5833,o17x3633,o17x3325,o17x5818,o17x5875,o17x5657,o17x5788] q17x10f1_part_0006
    q17x10f1_part_0007 q17x10f1_part_0008 q17x10f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0011 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0012 : Tree := (.split [o17x3695, o17x5724, o17x5725,
    o17x3602,
    o17x3115, o17x3679, o17x5750, o17x5561, o17x5548, o17x5836, o17x5726, o17x5837, o17x5727,
    o17x3592, o17x3444, o17x5554, o17x5901, o17x5785, o17x3685, o17x3687, o17x5728, o17x3690,
    o17x5914, o17x5915, o17x3792, o17x5729, o17x5967, o17x3555] q17x10f1_part_0000
    q17x10f1_part_0005 q17x10f1_part_0010 q17x10f1_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0013 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0014 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0015 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0016 : Tree := (.leaf [o17x3145,o17x5700,o17x5794])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0017 : Tree := (.split [o17x3451, o17x3679,
   o17x3544, o17x5836, o17x3817, o17x5837, o17x5727, o17x3592, o17x5729, o17x5973, o17x3555,
   o17x5744] q17x10f1_part_0013 q17x10f1_part_0014 q17x10f1_part_0015 q17x10f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0018 : Tree := (.leaf [o17x5727])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0019 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0020 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0021 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0022 : Tree := (.split [o17x5738,o17x5739,o17x5784,o17x5794]
    q17x10f1_part_0018 q17x10f1_part_0019 q17x10f1_part_0020 q17x10f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0023 : Tree := (.leaf [o17x3624,o17x5744])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0024 : Tree := (.leaf [o17x3437])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0025 : Tree := (.leaf [o17x3437,o17x3624])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0026 : Tree := (.leaf [o17x5738,o17x3552])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0027 : Tree := (.split [o17x3150,o17x3679,o17x5836,o17x3667]
    q17x10f1_part_0023 q17x10f1_part_0024 q17x10f1_part_0025 q17x10f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0028 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0030 : Tree := (.leaf [o17x5533])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0031 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0032 : Tree := (.split
    [o17x3145,o17x5739,o17x5794,o17x5727,o17x3555] q17x10f1_part_0028 q17x10f1_part_0029
    q17x10f1_part_0030 q17x10f1_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0033 : Tree := (.split [o17x5732, o17x3379, o17x3412,
    o17x5748, o17x5725, o17x3439, o17x3384, o17x3816,
   o17x3758, o17x5726, o17x3444, o17x3528, o17x5901, o17x5788, o17x3397, o17x5969, o17x5970,
   o17x5971, o17x5968, o17x5902, o17x5736, o17x5737, o17x5972] q17x10f1_part_0017 q17x10f1_part_0022
    q17x10f1_part_0027 q17x10f1_part_0032)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0034 : Tree := (.leaf [o17x5656, o17x5515, o17x3590])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0035 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0036 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0037 : Tree := (.leaf [o17x5967])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0038 : Tree := (.split [o17x3695, o17x3821,
   o17x5561, o17x5548, o17x3592, o17x3552] q17x10f1_part_0034 q17x10f1_part_0035 q17x10f1_part_0036
    q17x10f1_part_0037)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0041 : Tree := (.leaf [o17x3657])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0042 : Tree := (.leaf [o17x3384])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0043 : Tree := (.split [o17x3150,o17x3437,o17x3592,o17x3444]
    q17x10f1_part_0039 q17x10f1_part_0040 q17x10f1_part_0041 q17x10f1_part_0042)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0044 : Tree := (.leaf [o17x3112,o17x3657])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0045 : Tree := (.leaf [o17x3186,o17x3657])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0046 : Tree := (.leaf [o17x3613,o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0047 : Tree := (.leaf [o17x3657])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0048 : Tree := (.split [o17x3150,o17x3437,o17x5656,o17x5975]
    q17x10f1_part_0044 q17x10f1_part_0045 q17x10f1_part_0046 q17x10f1_part_0047)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0049 : Tree := (.leaf [o17x3821,
   o17x3544])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0050 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0051 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0052 : Tree := (.leaf [o17x3816,o17x3544])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0053 : Tree := (.split [o17x3695, o17x3758, o17x3592,
    o17x5968, o17x5902, o17x3552, o17x5973] q17x10f1_part_0049 q17x10f1_part_0050 q17x10f1_part_0051
    q17x10f1_part_0052)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0054 : Tree := (.split [o17x5732, o17x3412, o17x5724,
    o17x5748, o17x3624, o17x5725, o17x3679, o17x5750,
   o17x5836, o17x5726, o17x3817, o17x5751, o17x5788, o17x3565, o17x5974, o17x3685, o17x3687,
   o17x5969, o17x3690, o17x5733, o17x3828, o17x5729, o17x3555] q17x10f1_part_0038 q17x10f1_part_0043
    q17x10f1_part_0048 q17x10f1_part_0053)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0055 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0056 : Tree := (.split [o17x5703, o17x3539, o17x5704,
    o17x3481, o17x5705, o17x3702, o17x3382,
    o17x5706, o17x3542, o17x3632, o17x3514, o17x5707, o17x3443, o17x3486, o17x3671, o17x5712,
    o17x5713, o17x5714, o17x5715, o17x5716, o17x5965, o17x5717, o17x3532, o17x5718, o17x5719,
    o17x5966, o17x3538, o17x5823, o17x3780] q17x10f1_part_0012 q17x10f1_part_0033 q17x10f1_part_0054
    q17x10f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0057 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0058 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0059 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0060 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0062 : Tree := (.split [o17x5732, o17x5765, o17x5641,
    o17x3186, o17x5621, o17x5836,
   o17x3657, o17x3687, o17x5975] q17x10f1_part_0058 q17x10f1_part_0059 q17x10f1_part_0060
    q17x10f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0063 : Tree := (.leaf [o17x5724,
   o17x3186, o17x3628, o17x5767])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0064 : Tree := (.leaf [o17x3820,o17x5740,o17x3740])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0065 : Tree := (.leaf [o17x5724,o17x3186,o17x3820,o17x5936])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0066 : Tree := (.leaf [o17x3628,o17x5767])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0067 : Tree := (.split [o17x5732, o17x5765, o17x5617,
    o17x3657, o17x3777, o17x5814, o17x5787] q17x10f1_part_0063 q17x10f1_part_0064 q17x10f1_part_0065
    q17x10f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0068 : Tree := (.leaf [o17x3613, o17x5641])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0069 : Tree := (.leaf [o17x3820,o17x5936])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0070 : Tree := (.leaf [o17x5641,o17x3687])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0071 : Tree := (.leaf [o17x5641,o17x3687])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0072 : Tree := (.split [o17x5745, o17x5724, o17x3186,
    o17x5656, o17x5617, o17x5545, o17x5798, o17x5621,
   o17x3657] q17x10f1_part_0068 q17x10f1_part_0069 q17x10f1_part_0070 q17x10f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0073 : Tree := (.leaf [o17x3687])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0075 : Tree := (.leaf [o17x3687])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0076 : Tree := (.leaf [o17x3687])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0077 : Tree := (.split
    [o17x5732,o17x5765,o17x5641,o17x3657,o17x5713,o17x5975,o17x3628] q17x10f1_part_0073
    q17x10f1_part_0074 q17x10f1_part_0075 q17x10f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0078 : Tree := (.split [o17x3150, o17x3539, o17x3412,
    o17x5759,
   o17x3469, o17x3437, o17x3624, o17x5705, o17x3702, o17x3590, o17x5642, o17x3542, o17x3632,
   o17x3821, o17x3418, o17x5636, o17x5664, o17x5707, o17x3443, o17x3667, o17x5637, o17x5788,
   o17x5785, o17x3644, o17x5772, o17x3789, o17x5969, o17x5716, o17x5760, o17x3532, o17x5786,
   o17x5761, o17x5828] q17x10f1_part_0062 q17x10f1_part_0067 q17x10f1_part_0072 q17x10f1_part_0077)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0079 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0080 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0081 : Tree := (.leaf [o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0082 : Tree := (.leaf [o17x3460,o17x3586])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0083 : Tree := (.leaf [o17x5745])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0084 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0085 : Tree := (.split [o17x3219, o17x3820, o17x5779,
    o17x3384, o17x3590, o17x3632, o17x3657, o17x5788,
   o17x3623, o17x5983, o17x5723] q17x10f1_part_0081 q17x10f1_part_0082 q17x10f1_part_0083
    q17x10f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0086 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0087 : Tree := (.split [o17x5662, o17x3150, o17x3678,
    o17x5759, o17x3469, o17x3437, o17x3624, o17x3682,
   o17x5617, o17x5770, o17x5771, o17x3758, o17x3388, o17x3389, o17x5740, o17x5660, o17x3740,
   o17x3644, o17x5772, o17x5773, o17x5982, o17x5852, o17x5777, o17x3629, o17x5925, o17x3571,
   o17x5893, o17x5828, o17x5778, o17x3810] q17x10f1_part_0079 q17x10f1_part_0080 q17x10f1_part_0085
    q17x10f1_part_0086)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0092 : Tree := (.split [o17x3539, o17x3186, o17x5656,
    o17x5545,
   o17x5664, o17x5985, o17x3134] q17x10f1_part_0088 q17x10f1_part_0089 q17x10f1_part_0090
    q17x10f1_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0093 : Tree := (.leaf [o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0094 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0095 : Tree := (.leaf [o17x3146])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0096 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0097 : Tree := (.split [o17x3219, o17x3186, o17x5793,
    o17x5545, o17x3615, o17x5985, o17x5933, o17x5925,
   o17x5986] q17x10f1_part_0093 q17x10f1_part_0094 q17x10f1_part_0095 q17x10f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0098 : Tree := (.leaf [o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0101 : Tree := (.leaf [o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0102 : Tree := (.split [o17x3219, o17x3186, o17x5545,
    o17x3542, o17x3265, o17x5985, o17x3789, o17x3618,
   o17x5802] q17x10f1_part_0098 q17x10f1_part_0099 q17x10f1_part_0100 q17x10f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0103 : Tree := (.leaf [o17x3186, o17x5656,
   o17x3789])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0104 : Tree := (.leaf [o17x3219,o17x3186,o17x3615])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0105 : Tree := (.leaf [o17x3219,o17x3186,o17x5656,o17x5985])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0106 : Tree := (.leaf [o17x5732,o17x3389,o17x5740])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0107 : Tree := (.split [o17x3539, o17x5770, o17x5664,
    o17x3740, o17x5969, o17x5610] q17x10f1_part_0103 q17x10f1_part_0104 q17x10f1_part_0105
    q17x10f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0108 : Tree := (.split [o17x3150, o17x3678, o17x3222,
    o17x5764, o17x5745, o17x3412, o17x5759, o17x5634,
   o17x3437, o17x3820, o17x3624, o17x3413, o17x3682, o17x5617, o17x3590, o17x5642, o17x3632,
   o17x3821, o17x3418, o17x5636, o17x5931, o17x3667, o17x3657, o17x5660, o17x5984, o17x5709,
   o17x5788, o17x5785, o17x3644, o17x3652, o17x3623, o17x5787, o17x5936, o17x5766, o17x3571,
   o17x5828, o17x5778, o17x3810, o17x5723] q17x10f1_part_0092 q17x10f1_part_0097 q17x10f1_part_0102
    q17x10f1_part_0107)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0109 : Tree := (.leaf [o17x5836,
   o17x5736])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0110 : Tree := (.leaf [o17x5771])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0111 : Tree := (.leaf [o17x5771,o17x3628])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0112 : Tree := (.leaf [o17x5836,o17x5736])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0113 : Tree := (.split [o17x5703, o17x3150,
   o17x3624, o17x5705, o17x3702, o17x3667, o17x5637, o17x3486, o17x5828] q17x10f1_part_0109
    q17x10f1_part_0110 q17x10f1_part_0111 q17x10f1_part_0112)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0114 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0115 : Tree := (.leaf [o17x5713, o17x5767])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0116 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0117 : Tree := (.leaf [o17x3820,o17x5770,o17x3389])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0118 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0119 : Tree := (.split [o17x3150, o17x5764, o17x3469,
    o17x3624, o17x5705, o17x3702, o17x3682, o17x3590,
   o17x3821, o17x5771, o17x5636, o17x3740, o17x5760, o17x5828] q17x10f1_part_0115 q17x10f1_part_0116
    q17x10f1_part_0117 q17x10f1_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0120 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0121 : Tree := (.split [o17x5732, o17x3539, o17x5758,
    o17x5765, o17x3412, o17x3437, o17x3413, o17x3816,
   o17x3758, o17x5726, o17x3443, o17x5740, o17x5788, o17x3644, o17x3777, o17x5772, o17x5969,
   o17x5715, o17x5873, o17x3532, o17x3571, o17x5893, o17x5879] q17x10f1_part_0113 q17x10f1_part_0114
    q17x10f1_part_0119 q17x10f1_part_0120)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0122 : Tree := (.split [o17x3379, o17x5746, o17x5747,
    o17x5748, o17x3452, o17x3383, o17x3439, o17x5749,
   o17x5976, o17x3390, o17x5750, o17x3514, o17x3817, o17x5741, o17x5751, o17x3485, o17x3528,
   o17x3565, o17x3457, o17x3519, o17x5752, o17x3520, o17x5977, o17x3425, o17x5753, o17x5754,
   o17x5755, o17x5978, o17x5979, o17x5980, o17x5757, o17x5718, o17x3522, o17x5742, o17x5737,
   o17x5922, o17x5923, o17x5831, o17x5981] q17x10f1_part_0078 q17x10f1_part_0087 q17x10f1_part_0108
    q17x10f1_part_0121)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0123 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0124 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0125 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0126 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0127 : Tree := (.split [o17x5738, o17x5703, o17x3412,
    o17x3451, o17x5791, o17x5792, o17x5793, o17x3442,
   o17x5700, o17x5794, o17x3390, o17x5735, o17x3443, o17x5740, o17x5727, o17x3527, o17x3397,
   o17x3446, o17x5797, o17x5720, o17x3462, o17x5736, o17x5895, o17x3538, o17x5972]
    q17x10f1_part_0123 q17x10f1_part_0124 q17x10f1_part_0125 q17x10f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x10f1_part_0128 : Tree := (.split [] q17x10f1_part_0056
    q17x10f1_part_0057 q17x10f1_part_0122 q17x10f1_part_0127)

/-- Generated certificate tree. -/
noncomputable def q17x10f1 : Tree := q17x10f1_part_0128
theorem okq17x10f1 : (covered 17 dirs17 (5, 2, 5) (-1, 0, 0) (0, 1, 1) q17x10f1 |||
  (sunMask% [
      "1z16/8z75/2z138/d00a80480400002z467/4z79/741a00000001a0d5069068000340000000029",
      "001z20/8000008z468/20900000012z11/480001z11/a8140000000140a000205000008z32/100",
      "00090002z104/2000004z331/1z72/68854424420002100000004z551/500800080400002z547/",
      "550a00000000a85000142800214000a000001z23/8c00018000002z271/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
