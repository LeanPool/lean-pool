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


/-- Subdivision tree `q17x10f2` for the tripleq17x10face2 case. -/
noncomputable def q17x10f2_part_0000 : Tree := (.leaf [o17x3113,
    o17x5677])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0001 : Tree := (.leaf [o17x3150,o17x3113])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0002 : Tree := (.leaf [o17x3150,o17x3113])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0003 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0004 : Tree := (.split [o17x5517, o17x3344]
    q17x10f2_part_0000 q17x10f2_part_0001 q17x10f2_part_0002 q17x10f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0005 : Tree := (.leaf [o17x3150,o17x3113,o17x5517])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0006 : Tree := (.leaf [o17x3150,o17x5811,o17x3331])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0007 : Tree := (.leaf [o17x3632])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0009 : Tree := (.leaf [o17x5811])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0010 : Tree := (.leaf [o17x5811])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0011 : Tree := (.split [o17x3150,o17x3331]
    q17x10f2_part_0007 q17x10f2_part_0008 q17x10f2_part_0009 q17x10f2_part_0010)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0012 : Tree := (.split [o17x3345, o17x5512,
    o17x5534, o17x5513, o17x3181, o17x5725, o17x3602, o17x3070, o17x5515, o17x3277, o17x3118,
    o17x3611, o17x3074, o17x3076, o17x3079, o17x3080, o17x5734, o17x5638, o17x5697, o17x5651,
    o17x3132, o17x5908, o17x5813, o17x3136] q17x10f2_part_0004 q17x10f2_part_0005 q17x10f2_part_0006
    q17x10f2_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0013 : Tree := (.leaf [o17x5532, o17x3602, o17x5642,
    o17x5734, o17x5908])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0014 : Tree := (.leaf
    [o17x3602,o17x5518,o17x5642,o17x3615,o17x3323])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0015 : Tree := (.leaf [o17x5518])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0016 : Tree := (.leaf [o17x5518])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0017 : Tree := (.leaf [o17x3330,o17x3675])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0018 : Tree := (.leaf [o17x5651,o17x5530])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0019 : Tree := (.split [o17x3602,o17x5642,o17x3615,o17x3331]
    q17x10f2_part_0015 q17x10f2_part_0016 q17x10f2_part_0017 q17x10f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0020 : Tree := (.leaf [o17x5532,o17x5642])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0021 : Tree := (.leaf [o17x3070,o17x5642])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0022 : Tree := (.leaf [o17x5518,o17x5642])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0023 : Tree := (.leaf [o17x3070,o17x3618])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0024 : Tree := (.split
    [o17x5725,o17x3602,o17x3615,o17x3331,o17x5651,o17x5530] q17x10f2_part_0020 q17x10f2_part_0021
    q17x10f2_part_0022 q17x10f2_part_0023)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0025 : Tree := (.split [o17x3150, o17x5512, o17x3186,
    o17x5513, o17x3181, o17x5556, o17x3113, o17x3158,
   o17x3277, o17x3118, o17x5945, o17x5946, o17x3079, o17x3080, o17x5803, o17x5638, o17x3253,
   o17x5639, o17x3649] q17x10f2_part_0013 q17x10f2_part_0014 q17x10f2_part_0019 q17x10f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0026 : Tree := (.leaf [o17x3632, o17x3649, o17x5530])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0027 : Tree := (.leaf [o17x3649,o17x5530])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0028 : Tree := (.leaf [o17x3558,o17x3649])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0029 : Tree := (.leaf [o17x3632,o17x3558])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0030 : Tree := (.split [o17x5512, o17x3106, o17x5811,
    o17x5725, o17x5946, o17x3079, o17x3080, o17x5638,
   o17x5987] q17x10f2_part_0026 q17x10f2_part_0027 q17x10f2_part_0028 q17x10f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0031 : Tree := (.leaf [o17x3222, o17x3113])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0032 : Tree := (.leaf [o17x3222,o17x3113])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0033 : Tree := (.leaf [o17x3222,o17x3113])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0034 : Tree := (.leaf [o17x3222,o17x3558])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0035 : Tree := (.split [o17x3106, o17x5682, o17x5642,
    o17x3158, o17x5946, o17x3080, o17x5814, o17x5638,
   o17x3649] q17x10f2_part_0031 q17x10f2_part_0032 q17x10f2_part_0033 q17x10f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0036 : Tree := (.leaf [o17x3106,
   o17x5725, o17x3139, o17x5988, o17x3649])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0037 : Tree := (.leaf [o17x3106,o17x3413,o17x5642,o17x3649])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0038 : Tree := (.leaf [o17x3633,o17x3413,o17x3649])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0039 : Tree := (.leaf [o17x3633,o17x3106,o17x5725,o17x3413])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0040 : Tree := (.split [o17x5724, o17x5621, o17x5728,
    o17x5982, o17x3628, o17x3558, o17x5778] q17x10f2_part_0036 q17x10f2_part_0037 q17x10f2_part_0038
    q17x10f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0041 : Tree := (.leaf [o17x3632, o17x5946, o17x3079])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0042 : Tree := (.leaf [o17x5946,o17x3079])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0043 : Tree := (.leaf [o17x3633,o17x5982])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0044 : Tree := (.leaf [o17x3632,o17x3628])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0045 : Tree := (.split [o17x5724, o17x3106, o17x5725,
    o17x3139, o17x5621, o17x5728, o17x5988, o17x3558] q17x10f2_part_0041 q17x10f2_part_0042
    q17x10f2_part_0043 q17x10f2_part_0044)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0046 : Tree := (.split [o17x3150, o17x3186, o17x5656,
    o17x3181, o17x3602, o17x3320, o17x3277, o17x3118,
   o17x5805, o17x3331, o17x5806, o17x5734, o17x5808, o17x3618, o17x3306, o17x3675, o17x3556]
    q17x10f2_part_0030 q17x10f2_part_0035 q17x10f2_part_0040 q17x10f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0047 : Tree := (.leaf [o17x3277])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0048 : Tree := (.leaf [o17x3277])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0049 : Tree := (.leaf [o17x5724])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0050 : Tree := (.leaf [o17x3641])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0051 : Tree := (.split [o17x3150, o17x3154,
   o17x3181, o17x3070, o17x3331] q17x10f2_part_0047 q17x10f2_part_0048 q17x10f2_part_0049
    q17x10f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0052 : Tree := (.leaf [o17x3150,o17x3070,o17x3277,o17x3331])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0053 : Tree := (.leaf [o17x3150,o17x3695,o17x3277])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0054 : Tree := (.leaf [o17x3150,o17x3199])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0055 : Tree := (.leaf [o17x3150,o17x3181])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0056 : Tree := (.leaf [o17x3181,o17x3331])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0058 : Tree := (.split
    [o17x3641,o17x3695,o17x3154,o17x3070,o17x5587] q17x10f2_part_0054 q17x10f2_part_0055
    q17x10f2_part_0056 q17x10f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0059 : Tree := (.split [o17x5512, o17x5656, o17x5534,
    o17x3106, o17x5811, o17x5725, o17x3602, o17x5515,
   o17x3118, o17x3611, o17x3632, o17x3120, o17x5734, o17x5733, o17x5638, o17x3618, o17x5812,
   o17x5651, o17x3558, o17x5838, o17x3675, o17x5809, o17x5722] q17x10f2_part_0051 q17x10f2_part_0052
    q17x10f2_part_0053 q17x10f2_part_0058)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0060 : Tree := (.split [o17x5531, o17x3103, o17x5641,
    o17x5634, o17x5533, o17x5555, o17x5535,
    o17x5553, o17x5537, o17x3115, o17x3590, o17x3140, o17x5557, o17x5798, o17x5548, o17x3591,
    o17x3592, o17x5551, o17x3124, o17x5667, o17x3127, o17x5632, o17x5799, o17x5800, o17x5826,
    o17x5801, o17x5730, o17x3601, o17x3135, o17x5633, o17x5802] q17x10f2_part_0012
    q17x10f2_part_0025 q17x10f2_part_0046 q17x10f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0061 : Tree := (.leaf [o17x5533, o17x3070])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0062 : Tree := (.leaf [o17x3070])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0063 : Tree := (.leaf [o17x3070])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0064 : Tree := (.leaf [o17x5533,o17x3591])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0065 : Tree := (.split [o17x3103, o17x5512, o17x5534,
    o17x5513, o17x5518, o17x3079, o17x5638,
   o17x3127] q17x10f2_part_0061 q17x10f2_part_0062 q17x10f2_part_0063 q17x10f2_part_0064)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0066 : Tree := (.leaf [o17x5619, o17x3079])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0067 : Tree := (.leaf [o17x3154,o17x5645,o17x3437])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0068 : Tree := (.leaf [o17x3437,o17x5825,o17x3675])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0069 : Tree := (.leaf [o17x5619])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0070 : Tree := (.split [o17x5534, o17x5513, o17x5818,
    o17x5682, o17x3070, o17x5627, o17x3657, o17x3331,
   o17x5666, o17x3324] q17x10f2_part_0066 q17x10f2_part_0067 q17x10f2_part_0068 q17x10f2_part_0069)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0071 : Tree := (.leaf [o17x5745, o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0072 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0073 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0074 : Tree := (.leaf [o17x5745,o17x5753])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0075 : Tree := (.split [o17x3437, o17x5513, o17x5818,
    o17x5682, o17x5825, o17x3657, o17x3331, o17x3329,
   o17x3324, o17x3675] q17x10f2_part_0071 q17x10f2_part_0072 q17x10f2_part_0073 q17x10f2_part_0074)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0076 : Tree := (.leaf [o17x5512, o17x5533, o17x5556,
    o17x3602, o17x5518])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0077 : Tree := (.leaf
    [o17x5512,o17x5533,o17x5556,o17x3070,o17x3675])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0078 : Tree := (.leaf [o17x5533,o17x3618,o17x3675,o17x3654])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0079 : Tree := (.leaf [o17x5512,o17x5533,o17x3602,o17x3675])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0080 : Tree := (.split [o17x3103, o17x5513, o17x5682,
    o17x3591, o17x3331, o17x5638, o17x3127, o17x3324,
   o17x5826, o17x3601] q17x10f2_part_0076 q17x10f2_part_0077 q17x10f2_part_0078 q17x10f2_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0081 : Tree := (.split [o17x5531, o17x3222, o17x5641,
    o17x5634, o17x3186, o17x3181, o17x5553, o17x5537,
   o17x3111, o17x3113, o17x5832, o17x3330, o17x5538, o17x5945, o17x5946, o17x5975, o17x3135,
   o17x5633] q17x10f2_part_0065 q17x10f2_part_0070 q17x10f2_part_0075 q17x10f2_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0082 : Tree := (.leaf [o17x5531, o17x5662, o17x3154])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0083 : Tree := (.leaf [o17x5662,o17x5746,o17x5918,o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0084 : Tree := (.leaf [o17x5662,o17x5746,o17x5779,o17x5660])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0085 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0086 : Tree := (.leaf [o17x5627])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0087 : Tree := (.leaf [o17x5660])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0088 : Tree := (.leaf [o17x3628])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0089 : Tree := (.split [o17x5531,o17x5662]
    q17x10f2_part_0085 q17x10f2_part_0086 q17x10f2_part_0087 q17x10f2_part_0088)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0090 : Tree := (.split [o17x3219, o17x3613, o17x3469,
    o17x3437, o17x3186, o17x5656, o17x5534, o17x5920,
   o17x5825, o17x5537, o17x3111, o17x3113, o17x5832, o17x3330, o17x5646, o17x5945, o17x3657,
   o17x3331, o17x3668, o17x3336, o17x5551, o17x5640, o17x5950, o17x3675, o17x5989, o17x5633]
    q17x10f2_part_0082 q17x10f2_part_0083 q17x10f2_part_0084 q17x10f2_part_0089)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0091 : Tree := (.leaf [o17x3437, o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0092 : Tree := (.leaf [o17x3437,o17x5821])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0093 : Tree := (.leaf [o17x3437,o17x5784])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0094 : Tree := (.leaf [o17x3437])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0095 : Tree := (.leaf [o17x3437])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0096 : Tree := (.leaf [o17x3437])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0098 : Tree := (.split [o17x5826] q17x10f2_part_0094
    q17x10f2_part_0095 q17x10f2_part_0096 q17x10f2_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0099 : Tree := (.split [o17x5662, o17x3219, o17x3613,
    o17x5745, o17x3633, o17x3186, o17x5553, o17x5832,
   o17x3330, o17x3331, o17x3329, o17x5783, o17x3628] q17x10f2_part_0091 q17x10f2_part_0092
    q17x10f2_part_0093 q17x10f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0100 : Tree := (.leaf [o17x5805, o17x3079, o17x5638,
    o17x3127])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0101 : Tree := (.leaf [o17x5753,o17x3659,o17x3324,o17x3654])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0102 : Tree := (.leaf
    [o17x3413,o17x5805,o17x3657,o17x3628,o17x3654])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0103 : Tree := (.leaf
    [o17x5805,o17x3657,o17x3127,o17x3628,o17x3654])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0104 : Tree := (.split [o17x3222, o17x5533, o17x3106,
    o17x3602, o17x5682, o17x5537, o17x3113,
   o17x5946, o17x3601, o17x5633] q17x10f2_part_0100 q17x10f2_part_0101 q17x10f2_part_0102
    q17x10f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0105 : Tree := (.leaf [o17x5682])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0106 : Tree := (.leaf [o17x5662,o17x5746])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0107 : Tree := (.leaf [o17x5662,o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0108 : Tree := (.leaf [o17x5662,o17x3633])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0109 : Tree := (.split [o17x3219, o17x3413, o17x5537,
    o17x5832, o17x3657, o17x5753, o17x3659, o17x5666,
   o17x3628, o17x3135, o17x3654] q17x10f2_part_0105 q17x10f2_part_0106 q17x10f2_part_0107
    q17x10f2_part_0108)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0110 : Tree := (.leaf [o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0111 : Tree := (.leaf [o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0113 : Tree := (.leaf [o17x3135])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0114 : Tree := (.split [o17x5662,o17x3633,o17x3628]
    q17x10f2_part_0110 q17x10f2_part_0111 q17x10f2_part_0112 q17x10f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0115 : Tree := (.leaf [o17x5734])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0116 : Tree := (.leaf [o17x3222,o17x5615])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0117 : Tree := (.leaf [o17x5662])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0118 : Tree := (.leaf [o17x5734])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0119 : Tree := (.split [o17x3633, o17x3413, o17x3602,
    o17x5537, o17x5798, o17x5805, o17x3657, o17x3659,
   o17x3628, o17x3601] q17x10f2_part_0115 q17x10f2_part_0116 q17x10f2_part_0117 q17x10f2_part_0118)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0120 : Tree := (.split [o17x5531, o17x5745, o17x5641,
    o17x5634, o17x3186, o17x3181, o17x5825, o17x5553,
   o17x3590, o17x3330, o17x5538, o17x5668, o17x3331, o17x3664, o17x5632, o17x5990, o17x3630,
   o17x3675] q17x10f2_part_0104 q17x10f2_part_0109 q17x10f2_part_0114 q17x10f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0121 : Tree := (.split [o17x3150, o17x3281, o17x3325,
    o17x5670, o17x3625, o17x5635, o17x3182, o17x3156,
   o17x3320, o17x5642, o17x3158, o17x3277, o17x5657, o17x3615, o17x3707, o17x5636, o17x5664,
   o17x5661, o17x3642, o17x5637, o17x3265, o17x3080, o17x3161, o17x3643, o17x5562, o17x3644,
   o17x5932, o17x3091, o17x5665, o17x5814, o17x5667, o17x3199, o17x3323, o17x3227, o17x5815,
   o17x3646, o17x3095, o17x3306, o17x3648, o17x3221, o17x3649, o17x5809, o17x5778, o17x3651]
    q17x10f2_part_0081 q17x10f2_part_0090 q17x10f2_part_0099 q17x10f2_part_0120)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0122 : Tree := (.leaf [o17x5533, o17x5805])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0123 : Tree := (.leaf [o17x5662,o17x5533])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0124 : Tree := (.leaf [o17x5662,o17x5834])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0125 : Tree := (.leaf [o17x5533,o17x5780])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0126 : Tree := (.split [o17x5531, o17x3150,
   o17x3281, o17x3452, o17x3602] q17x10f2_part_0122 q17x10f2_part_0123 q17x10f2_part_0124
    q17x10f2_part_0125)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0128 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0130 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0131 : Tree := (.split [o17x5531,o17x5662,o17x3392]
    q17x10f2_part_0127 q17x10f2_part_0128 q17x10f2_part_0129 q17x10f2_part_0130)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0133 : Tree := (.leaf [o17x5662,o17x3463])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0134 : Tree := (.leaf [o17x3463])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0135 : Tree := (.leaf [o17x3463])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0136 : Tree := (.split [o17x3150, o17x3678, o17x5764,
    o17x3625, o17x3702, o17x5780, o17x3392, o17x5782,
   o17x3652, o17x5994] q17x10f2_part_0132 q17x10f2_part_0133 q17x10f2_part_0134 q17x10f2_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0137 : Tree := (.leaf [o17x3231, o17x5834])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0138 : Tree := (.leaf [o17x5764,o17x5831])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0139 : Tree := (.leaf [o17x3539,o17x5764])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0140 : Tree := (.leaf [o17x3539,o17x5764,o17x5522])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0141 : Tree := (.split [o17x3150, o17x3678, o17x5724,
    o17x3473, o17x3702, o17x3452, o17x5780, o17x3419,
   o17x5772, o17x5949, o17x3580, o17x3693] q17x10f2_part_0137 q17x10f2_part_0138 q17x10f2_part_0139
    q17x10f2_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0142 : Tree := (.split [o17x5641, o17x3325, o17x3624,
   o17x3181, o17x3320, o17x3277, o17x3665, o17x3707, o17x5798, o17x5735, o17x3642, o17x3265,
   o17x3331, o17x5709, o17x5562, o17x3789, o17x5993, o17x5807, o17x5667, o17x3664, o17x5982,
   o17x3628, o17x5742, o17x5936, o17x5669, o17x3601, o17x5802] q17x10f2_part_0126 q17x10f2_part_0131
    q17x10f2_part_0136 q17x10f2_part_0141)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0145 : Tree := (.leaf [o17x3463])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0146 : Tree := (.leaf [o17x3463])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0147 : Tree := (.split [] q17x10f2_part_0143
    q17x10f2_part_0144 q17x10f2_part_0145 q17x10f2_part_0146)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0148 : Tree := (.leaf [o17x3437])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0149 : Tree := (.leaf [o17x3463])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0150 : Tree := (.leaf [o17x3463])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0151 : Tree := (.split [o17x5662, o17x3219, o17x3150,
    o17x3678, o17x3642, o17x3392, o17x5660, o17x3681] q17x10f2_part_0147 q17x10f2_part_0148
    q17x10f2_part_0149 q17x10f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0152 : Tree := (.leaf [o17x5798, o17x5664])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0153 : Tree := (.leaf [o17x3219])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0154 : Tree := (.leaf [o17x3219])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0155 : Tree := (.leaf [o17x3222])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0156 : Tree := (.split [o17x3331,
   o17x3664, o17x5947] q17x10f2_part_0152 q17x10f2_part_0153 q17x10f2_part_0154 q17x10f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0157 : Tree := (.leaf [o17x3219,o17x5771])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0158 : Tree := (.leaf [o17x3219,o17x5771])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0159 : Tree := (.leaf [o17x5705])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0160 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0161 : Tree := (.leaf [o17x3571])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0162 : Tree := (.leaf [o17x5705])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0163 : Tree := (.split [o17x3222,o17x3323]
    q17x10f2_part_0159 q17x10f2_part_0160 q17x10f2_part_0161 q17x10f2_part_0162)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0164 : Tree := (.split [o17x3150, o17x3678, o17x5764,
    o17x5759, o17x3437, o17x3820, o17x5748, o17x3452,
   o17x5617, o17x5642, o17x5780, o17x3632, o17x3392, o17x5751, o17x5660, o17x3265, o17x5709,
   o17x5985, o17x3565, o17x3644, o17x3652, o17x3789, o17x5632, o17x5757, o17x3628, o17x5742,
   o17x5936, o17x3648, o17x3134, o17x5829, o17x3810, o17x3661, o17x5802] q17x10f2_part_0156
    q17x10f2_part_0157 q17x10f2_part_0158 q17x10f2_part_0163)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0165 : Tree := (.leaf [o17x3418])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0167 : Tree := (.leaf [o17x5748])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0168 : Tree := (.leaf [o17x3418])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0169 : Tree := (.split [o17x3539, o17x5764,
   o17x5705] q17x10f2_part_0165 q17x10f2_part_0166 q17x10f2_part_0167 q17x10f2_part_0168)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0170 : Tree := (.leaf
    [o17x5764,o17x5748,o17x5705,o17x3642,o17x3392,o17x3265,o17x3463])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0171 : Tree := (.leaf [o17x3539,o17x5764,o17x5748,o17x5705])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0172 : Tree := (.leaf [o17x3539,o17x5764,o17x5748,o17x5705])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0173 : Tree := (.split [o17x3150, o17x3678, o17x5641,
    o17x5759, o17x3702, o17x3452, o17x3320, o17x5642,
   o17x5780, o17x3665, o17x3632, o17x5798, o17x5664, o17x5709, o17x3652, o17x3789, o17x5993,
   o17x3323, o17x3664, o17x3693, o17x3628, o17x5742, o17x5813] q17x10f2_part_0169 q17x10f2_part_0170
    q17x10f2_part_0171 q17x10f2_part_0172)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0174 : Tree := (.split [o17x3613, o17x5745, o17x3341,
    o17x3633, o17x5634, o17x3186, o17x5656, o17x3156,
   o17x3413, o17x5825, o17x5553, o17x3590, o17x5545, o17x5538, o17x3542, o17x3821, o17x5668,
   o17x5621, o17x3591, o17x3667, o17x3657, o17x3329, o17x3670, o17x3671, o17x5991, o17x5785,
   o17x3457, o17x3333, o17x5810, o17x5734, o17x3623, o17x5783, o17x3618, o17x5639, o17x5826,
   o17x3221, o17x5992, o17x5721, o17x3649, o17x3675] q17x10f2_part_0142 q17x10f2_part_0151
    q17x10f2_part_0164 q17x10f2_part_0173)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0175 : Tree := (.leaf [o17x5534])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0176 : Tree := (.leaf [o17x5534,o17x3331])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0177 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0178 : Tree := (.leaf [o17x5534])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0179 : Tree := (.split [o17x5531, o17x5512,
   o17x3702, o17x3068, o17x5537, o17x3115, o17x3543, o17x5530] q17x10f2_part_0175 q17x10f2_part_0176
    q17x10f2_part_0177 q17x10f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0180 : Tree := (.leaf [o17x5512, o17x5534,
   o17x3106, o17x3702])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0181 : Tree := (.leaf
    [o17x5531,o17x5512,o17x3106,o17x3277,o17x5676])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0182 : Tree := (.leaf
    [o17x3633,o17x3325,o17x3329,o17x5709,o17x5995])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0183 : Tree := (.leaf [o17x5531,o17x3106,o17x3702,o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0184 : Tree := (.split [o17x5634, o17x3181, o17x3115,
    o17x3139, o17x5621, o17x3331] q17x10f2_part_0180 q17x10f2_part_0181 q17x10f2_part_0182
    q17x10f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0185 : Tree := (.leaf [o17x3702])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0186 : Tree := (.leaf [o17x3633,o17x3413,o17x3331])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0187 : Tree := (.leaf [o17x3539,o17x3702])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0188 : Tree := (.leaf [o17x3539,o17x3702])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0189 : Tree := (.split [o17x3450, o17x3325, o17x3624,
    o17x3440, o17x5621, o17x5709, o17x5995, o17x3538] q17x10f2_part_0185 q17x10f2_part_0186
    q17x10f2_part_0187 q17x10f2_part_0188)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0190 : Tree := (.leaf [o17x3543])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0192 : Tree := (.leaf [o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0193 : Tree := (.leaf [o17x3539])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0194 : Tree := (.split [o17x5531, o17x3702, o17x5682,
    o17x3115, o17x3139, o17x5709, o17x3317, o17x5717,
   o17x5967] q17x10f2_part_0190 q17x10f2_part_0191 q17x10f2_part_0192 q17x10f2_part_0193)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0195 : Tree := (.split [o17x3103, o17x3641, o17x3695,
    o17x3473, o17x5535, o17x3602, o17x5515, o17x3590, o17x3140,
   o17x3632, o17x5798, o17x3120, o17x5548, o17x5836, o17x5805, o17x5708, o17x3785, o17x3697,
   o17x3529, o17x5772, o17x5550, o17x5551, o17x5728, o17x5522, o17x5683, o17x5523, o17x5632,
   o17x5812, o17x5907, o17x3701, o17x5838, o17x5809, o17x3601] q17x10f2_part_0179 q17x10f2_part_0184
    q17x10f2_part_0189 q17x10f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0196 : Tree := (.leaf [o17x3146, o17x3106, o17x5537,
   o17x3632])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0197 : Tree := (.leaf [o17x5531,o17x3450,o17x3413,o17x5537])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0198 : Tree := (.leaf [o17x5531,o17x3450,o17x3413,o17x5709])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0199 : Tree := (.leaf [o17x3641,o17x3695,o17x3632,o17x5709])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0200 : Tree := (.split [o17x3103, o17x3341, o17x5533,
    o17x3186, o17x5535, o17x5805, o17x3529,
   o17x5772, o17x5683, o17x5667, o17x5761, o17x3538] q17x10f2_part_0196 q17x10f2_part_0197
    q17x10f2_part_0198 q17x10f2_part_0199)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0201 : Tree := (.leaf [o17x5537, o17x5761])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0202 : Tree := (.leaf [o17x3657])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0203 : Tree := (.leaf [o17x3452,o17x5761,o17x3649])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0204 : Tree := (.leaf [o17x3450,o17x5761])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0205 : Tree := (.split [o17x5531, o17x3150, o17x5533,
    o17x3156, o17x3413, o17x5805, o17x3642, o17x3329,
   o17x5709, o17x5667] q17x10f2_part_0201 q17x10f2_part_0202 q17x10f2_part_0203 q17x10f2_part_0204)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0206 : Tree := (.leaf [o17x3103, o17x3111, o17x5805])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0207 : Tree := (.leaf [o17x3281,o17x3642])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0208 : Tree := (.leaf [o17x5965,o17x3580])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0209 : Tree := (.leaf [o17x5805,o17x5837,o17x5969])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0210 : Tree := (.split [o17x3341, o17x3450, o17x3186,
    o17x3702, o17x3452, o17x3413, o17x5642, o17x5668,
   o17x5709, o17x5772, o17x5717, o17x3432, o17x5761] q17x10f2_part_0206 q17x10f2_part_0207
    q17x10f2_part_0208 q17x10f2_part_0209)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0211 : Tree := (.leaf [o17x3341,
   o17x3695, o17x3140, o17x3632, o17x5550])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0212 : Tree := (.leaf [o17x3341,o17x3186,o17x3702])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0213 : Tree := (.leaf
    [o17x3341,o17x3186,o17x3702,o17x3452,o17x5717])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0214 : Tree := (.leaf
    [o17x3539,o17x3695,o17x3702,o17x3140,o17x3632,o17x5550])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0215 : Tree := (.split [o17x3103, o17x3450, o17x3156,
    o17x3413, o17x5805, o17x5837, o17x5709, o17x3529,
   o17x5772, o17x5683, o17x5982, o17x3432, o17x5761, o17x3538, o17x3555] q17x10f2_part_0211
    q17x10f2_part_0212 q17x10f2_part_0213 q17x10f2_part_0214)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0216 : Tree := (.split [o17x3231, o17x5745, o17x3633,
    o17x5634, o17x3325, o17x3624, o17x3473, o17x3181,
   o17x3602, o17x5553, o17x3112, o17x3590, o17x3277, o17x5545, o17x3542, o17x3707, o17x3708,
   o17x5798, o17x3419, o17x5621, o17x5548, o17x3331, o17x5708, o17x3643, o17x5551, o17x5728,
   o17x5629, o17x5949, o17x5522, o17x5988, o17x5523, o17x5632, o17x3628, o17x5669, o17x3675,
   o17x5809] q17x10f2_part_0200 q17x10f2_part_0205 q17x10f2_part_0210 q17x10f2_part_0215)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0217 : Tree := (.leaf [o17x3641,
   o17x3695, o17x5551])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0218 : Tree := (.leaf
    [o17x3341,o17x3413,o17x5780,o17x3118,o17x5805])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0219 : Tree := (.leaf [o17x3641,o17x3341,o17x3695])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0220 : Tree := (.leaf [o17x3641,o17x3695])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0221 : Tree := (.split [o17x3231, o17x5745, o17x5759,
    o17x5634, o17x3452, o17x5706, o17x3785] q17x10f2_part_0217 q17x10f2_part_0218 q17x10f2_part_0219
    q17x10f2_part_0220)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0222 : Tree := (.leaf [o17x3277])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0223 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0224 : Tree := (.leaf [o17x3150,o17x3472])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0225 : Tree := (.leaf [o17x3785])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0226 : Tree := (.split [o17x3231, o17x5745, o17x3341,
    o17x5759, o17x5634, o17x3186, o17x3452, o17x3413,
   o17x5780, o17x5538] q17x10f2_part_0222 q17x10f2_part_0223 q17x10f2_part_0224 q17x10f2_part_0225)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0228 : Tree := (.leaf [o17x3412])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0229 : Tree := (.leaf [o17x5703])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0230 : Tree := (.leaf [o17x5703])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0231 : Tree := (.split [o17x3150, o17x5745, o17x5759,
    o17x3186, o17x3452, o17x3413, o17x5780, o17x3632,
   o17x3565, o17x3472] q17x10f2_part_0227 q17x10f2_part_0228 q17x10f2_part_0229 q17x10f2_part_0230)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0232 : Tree := (.leaf [o17x5745, o17x3785])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0233 : Tree := (.leaf [o17x5745,o17x5634,o17x3785])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0234 : Tree := (.leaf [o17x3150])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0235 : Tree := (.leaf [o17x3785])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0236 : Tree := (.split [o17x5703, o17x3231, o17x3641,
    o17x3695, o17x5759, o17x5706, o17x5548, o17x5909] q17x10f2_part_0232 q17x10f2_part_0233
    q17x10f2_part_0234 q17x10f2_part_0235)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0237 : Tree := (.split [o17x3539, o17x3633, o17x3325,
    o17x3624, o17x5705, o17x3702, o17x3156, o17x5553,
   o17x3440, o17x3112, o17x3679, o17x3590, o17x5642, o17x3542, o17x3821, o17x5798, o17x3419,
   o17x5621, o17x5836, o17x3443, o17x5837, o17x3671, o17x5995, o17x5711, o17x5785, o17x3697,
   o17x3529, o17x5772, o17x5728, o17x5969, o17x5716, o17x5683, o17x5965, o17x5717, o17x5817,
   o17x3432, o17x5761, o17x5975, o17x5632, o17x3538, o17x5838, o17x3555, o17x3675]
    q17x10f2_part_0221 q17x10f2_part_0226 q17x10f2_part_0231 q17x10f2_part_0236)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0238 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0239 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0240 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0241 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0242 : Tree := (.split [o17x5531, o17x3103, o17x3120,
    o17x5805, o17x5717] q17x10f2_part_0238 q17x10f2_part_0239 q17x10f2_part_0240 q17x10f2_part_0241)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0243 : Tree := (.leaf [o17x3103, o17x3140, o17x5550,
    o17x5812])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0244 : Tree := (.leaf [o17x3103,o17x5551,o17x5812])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0245 : Tree := (.leaf [o17x5703,o17x5745,o17x5706])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0246 : Tree := (.leaf [o17x3103,o17x5703,o17x5706])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0247 : Tree := (.split [o17x3231, o17x3633, o17x3325,
    o17x3440, o17x3590, o17x5678, o17x5621, o17x5995,
   o17x3709, o17x5949, o17x5632] q17x10f2_part_0243 q17x10f2_part_0244 q17x10f2_part_0245
    q17x10f2_part_0246)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0248 : Tree := (.leaf [o17x3440,o17x5848])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0249 : Tree := (.leaf [o17x3156,o17x3440,o17x3821])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0250 : Tree := (.leaf [o17x3821,o17x3707])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0251 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0252 : Tree := (.split
    [o17x5703,o17x3231,o17x3633,o17x5706,o17x3590,o17x5717] q17x10f2_part_0248 q17x10f2_part_0249
    q17x10f2_part_0250 q17x10f2_part_0251)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0253 : Tree := (.leaf [o17x5731])
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0254 : Tree := (.split [o17x3539, o17x3641, o17x3695,
    o17x3624, o17x3473, o17x3702, o17x5515, o17x3679,
   o17x3632, o17x5835, o17x5798, o17x3419, o17x5548, o17x5727, o17x3671, o17x3785, o17x5712,
   o17x5785, o17x3697, o17x3529, o17x5772, o17x5728, o17x5716, o17x5683, o17x5965, o17x5815,
   o17x5762, o17x3701, o17x3577, o17x3552, o17x5967, o17x5838, o17x5809, o17x5989]
    q17x10f2_part_0242 q17x10f2_part_0247 q17x10f2_part_0252 q17x10f2_part_0253)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0255 : Tree := (.split [o17x5833, o17x5540, o17x5641,
    o17x5724, o17x5656, o17x5725, o17x5657, o17x3119,
   o17x5664, o17x5735, o17x5561, o17x5661, o17x3670, o17x5788, o17x3685, o17x3689, o17x3584,
   o17x5734, o17x5733, o17x3664, o17x3693, o17x3623, o17x3618, o17x3646, o17x5640, o17x5826,
   o17x3558, o17x5742, o17x5729, o17x5730, o17x3694, o17x5834, o17x5813, o17x5722]
    q17x10f2_part_0195 q17x10f2_part_0216 q17x10f2_part_0237 q17x10f2_part_0254)
/-- Generated certificate helper. -/
noncomputable def q17x10f2_part_0256 : Tree := (.split [] q17x10f2_part_0060
    q17x10f2_part_0121 q17x10f2_part_0174 q17x10f2_part_0255)

/-- Generated certificate tree. -/
noncomputable def q17x10f2 : Tree := q17x10f2_part_0256
theorem okq17x10f2 : (covered 17 dirs17 (5, 2, 5) (0, 1, 0) (1, 0, 1) q17x10f2 |||
  (sunMask% [
      "1z22/20000000044z99/2z156/4z548/1z443/8z403/1z98/26000010000040000002z77/68854",
      "4244200021000000040001480200009004000200800000004z19/40020000004z62/2208z15/40",
      "0008001z11/4z79/400000080800000004z19/10008000101z12/8z127/4z20/2z22/2004002z4",
      "2/4z27/50000008z263/50810000004z14/4z152/88z26/88z36/1z46/55z10/a800001400002z",
      "247/420000000002800000004z18/1z10/41z12/40000000"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
