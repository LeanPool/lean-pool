/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x10 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x10f3` for the tripleq19x10face3 case. -/
noncomputable def q19x10f3Part0000 : Tree := (.leaf [o19x3400, o19x3679, o19x3407])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0005 : Tree := (.split [o19x3679,o19x3407,o19x3536]
    q19x10f3Part0001 q19x10f3Part0002 q19x10f3Part0003 q19x10f3Part0004)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0006 : Tree := (.leaf [o19x3407])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0007 : Tree := (.leaf [o19x3407])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0008 : Tree := (.leaf [o19x6083])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0009 : Tree := (.leaf [o19x3407])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0010 : Tree := (.split [o19x3679,o19x3914,o19x6355]
    q19x10f3Part0006 q19x10f3Part0007 q19x10f3Part0008 q19x10f3Part0009)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0011 : Tree := (.leaf [o19x3400,o19x3914,o19x3407])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0012 : Tree := (.split [o19x3621, o19x3362, o19x3721,
    o19x6247, o19x6057, o19x6298, o19x6195, o19x3663,
    o19x3874, o19x6200, o19x6131, o19x3612, o19x3455, o19x3529, o19x6061, o19x6194, o19x3682,
    o19x6148, o19x6362, o19x3485, o19x6202, o19x6350] q19x10f3Part0000 q19x10f3Part0005
    q19x10f3Part0010 q19x10f3Part0011)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0013 : Tree := (.leaf [o19x6045])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0016 : Tree := (.leaf [o19x6045])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0017 : Tree := (.split [o19x6247, o19x6057,
   o19x3407, o19x6054, o19x3874, o19x3536, o19x3482, o19x6362, o19x6202, o19x3726, o19x3394,
   o19x3493, o19x6169] q19x10f3Part0013 q19x10f3Part0014 q19x10f3Part0015 q19x10f3Part0016)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0018 : Tree := (.leaf [o19x3495, o19x6200])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0019 : Tree := (.leaf [o19x6106])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0020 : Tree := (.leaf [o19x6106])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0021 : Tree := (.leaf [o19x3495,o19x6200,o19x6362])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0022 : Tree := (.split [o19x3407, o19x6054, o19x6139,
    o19x3536, o19x3538, o19x6090, o19x3583, o19x3693,
   o19x6093, o19x3482, o19x6376, o19x3726, o19x3394, o19x3493, o19x4140, o19x6169]
    q19x10f3Part0018 q19x10f3Part0019 q19x10f3Part0020 q19x10f3Part0021)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0023 : Tree := (.leaf [o19x6298, o19x6054, o19x3536,
    o19x3726, o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0024 : Tree := (.leaf [o19x6054,o19x3536,o19x6375,o19x3726])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0025 : Tree := (.leaf [o19x3536,o19x6375,o19x3726,o19x3493])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0026 : Tree := (.leaf [o19x6298])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0027 : Tree := (.split [o19x3914, o19x3495, o19x3874,
    o19x6200, o19x6139, o19x3800, o19x6090, o19x3482,
   o19x3935] q19x10f3Part0023 q19x10f3Part0024 q19x10f3Part0025 q19x10f3Part0026)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0028 : Tree := (.leaf [o19x6045, o19x3407, o19x6054,
    o19x3536])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0029 : Tree := (.leaf [o19x3407,o19x6054,o19x3536,o19x3726])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0030 : Tree := (.leaf [o19x6350])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0031 : Tree := (.leaf [o19x6350])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0032 : Tree := (.split [o19x6247, o19x3914, o19x3495,
    o19x6298, o19x3874, o19x6362, o19x3394, o19x3935] q19x10f3Part0028 q19x10f3Part0029
    q19x10f3Part0030 q19x10f3Part0031)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0033 : Tree := (.split [o19x3621, o19x3362, o19x3739,
    o19x3679, o19x3563, o19x6127, o19x3663, o19x6131,
   o19x6140, o19x3612, o19x3529, o19x3472, o19x3613, o19x3667, o19x6061, o19x6194, o19x3682,
   o19x3642, o19x3509, o19x6148, o19x3485, o19x3534, o19x6097] q19x10f3Part0017 q19x10f3Part0022
    q19x10f3Part0027 q19x10f3Part0032)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0034 : Tree := (.leaf [o19x3679, o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0035 : Tree := (.leaf [o19x3757,o19x3679,o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0036 : Tree := (.leaf [o19x3757,o19x6390,o19x4103])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0037 : Tree := (.leaf [o19x6206,o19x6390,o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0038 : Tree := (.split [o19x3362, o19x6247, o19x3739,
    o19x6298,
   o19x6359, o19x6194, o19x3682, o19x6148, o19x6350, o19x6097] q19x10f3Part0034 q19x10f3Part0035
    q19x10f3Part0036 q19x10f3Part0037)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0039 : Tree := (.leaf [o19x6298])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0040 : Tree := (.leaf [o19x6243,o19x3679,o19x3941])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0041 : Tree := (.leaf [o19x6243,o19x3941])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0042 : Tree := (.leaf [o19x6243,o19x6298,o19x3941])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0043 : Tree := (.split [o19x3362, o19x3757, o19x3739,
    o19x6366, o19x3682, o19x6358, o19x6375, o19x6148,
   o19x6390, o19x6097] q19x10f3Part0039 q19x10f3Part0040 q19x10f3Part0041 q19x10f3Part0042)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0044 : Tree := (.leaf [o19x6206,
   o19x3739, o19x6298, o19x6194])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0045 : Tree := (.leaf [o19x3362,o19x3739,o19x6194])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0046 : Tree := (.leaf [o19x6206,o19x3870])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0047 : Tree := (.leaf [o19x6206,o19x3739,o19x6298,o19x6194])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0048 : Tree := (.split [o19x3757, o19x6243, o19x6366,
    o19x3941, o19x3499, o19x6375, o19x6390] q19x10f3Part0044 q19x10f3Part0045 q19x10f3Part0046
    q19x10f3Part0047)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0049 : Tree := (.leaf [o19x3682,
   o19x6148])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0050 : Tree := (.leaf [o19x6243,o19x3682,o19x6375])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0051 : Tree := (.leaf [o19x6243,o19x6375])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0052 : Tree := (.leaf [o19x6243])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0053 : Tree := (.split [o19x6206, o19x6247, o19x3739,
    o19x6298, o19x6194, o19x6390, o19x4103] q19x10f3Part0049 q19x10f3Part0050 q19x10f3Part0051
    q19x10f3Part0052)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0054 : Tree := (.split [o19x3621, o19x3856, o19x3913,
    o19x3914, o19x3495, o19x6195, o19x3663, o19x6200,
   o19x6131, o19x3667, o19x3920, o19x6061, o19x6357, o19x3475, o19x3642, o19x6083, o19x3953,
   o19x6524, o19x6525, o19x3935, o19x6526] q19x10f3Part0038 q19x10f3Part0043 q19x10f3Part0048
    q19x10f3Part0053)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0055 : Tree := (.leaf [o19x3400, o19x6047, o19x3752])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0056 : Tree := (.leaf [o19x3721,o19x6047])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0058 : Tree := (.leaf [o19x6206,o19x6390])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0059 : Tree := (.leaf [o19x6206,o19x3721,o19x6047])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0060 : Tree := (.split
    [o19x6045,o19x3663,o19x3752,o19x3475,o19x3682,o19x6148] q19x10f3Part0056 q19x10f3Part0057
    q19x10f3Part0058 q19x10f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0061 : Tree := (.leaf [o19x3721, o19x6047,
   o19x3682, o19x6148])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0062 : Tree := (.leaf [o19x3682,o19x6148,o19x4103])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0063 : Tree := (.leaf [o19x3755,o19x3910])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0064 : Tree := (.leaf [o19x3755,o19x6148,o19x4103])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0065 : Tree := (.split [o19x3752, o19x3475, o19x3836,
    o19x6390, o19x6373, o19x3394] q19x10f3Part0061 q19x10f3Part0062 q19x10f3Part0063
    q19x10f3Part0064)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0066 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0067 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0068 : Tree := (.leaf [o19x3755])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0069 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0070 : Tree := (.split
    [o19x6206,o19x3721,o19x6047,o19x3836,o19x6148] q19x10f3Part0066 q19x10f3Part0067
    q19x10f3Part0068 q19x10f3Part0069)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0071 : Tree := (.split [o19x3856, o19x3362, o19x3647,
    o19x6247, o19x3913, o19x3739, o19x3914, o19x3495,
   o19x6298, o19x6195, o19x6200, o19x3612, o19x3455, o19x3472, o19x6359, o19x6194, o19x6083,
   o19x6355, o19x6350] q19x10f3Part0055 q19x10f3Part0060 q19x10f3Part0065 q19x10f3Part0070)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0072 : Tree := (.split [o19x3567, o19x6084, o19x6049,
    o19x3634, o19x3602, o19x3566, o19x6068,
    o19x3649, o19x3650, o19x6087, o19x6130, o19x4069, o19x3938, o19x3734, o19x3652, o19x3750,
    o19x3827, o19x3644, o19x4070, o19x4105, o19x6135, o19x6480, o19x4071, o19x6523, o19x6091,
    o19x6115, o19x6137, o19x4219, o19x6125, o19x6344, o19x6138, o19x6346, o19x6378, o19x4125]
    q19x10f3Part0012 q19x10f3Part0033 q19x10f3Part0054 q19x10f3Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0073 : Tree := (.leaf [o19x3362, o19x3407, o19x6140,
    o19x3413, o19x4105, o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0074 : Tree := (.leaf [o19x6054,o19x3413,o19x6056,o19x4206])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0075 : Tree := (.leaf [o19x6243,o19x4206,o19x6439])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0076 : Tree := (.leaf [o19x3362,o19x6140,o19x4105])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0077 : Tree := (.split [o19x6053, o19x3739, o19x3563,
    o19x3529,
   o19x6152, o19x3536, o19x3472, o19x3575, o19x3538, o19x3682, o19x3485, o19x3493, o19x6169,
   o19x6097, o19x4125] q19x10f3Part0073 q19x10f3Part0074 q19x10f3Part0075 q19x10f3Part0076)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0078 : Tree := (.leaf [o19x4109, o19x3413, o19x3682,
    o19x3485,
   o19x6169])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0079 : Tree := (.leaf
    [o19x6101,o19x4109,o19x6029,o19x6435,o19x6169])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0080 : Tree := (.leaf
    [o19x3856,o19x6243,o19x6101,o19x4109,o19x6147])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0081 : Tree := (.leaf [o19x3856,o19x6243,o19x4109])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0082 : Tree := (.split [o19x6053, o19x3563, o19x6021,
    o19x6141, o19x6152, o19x3536, o19x3472, o19x3575,
   o19x6056, o19x4206, o19x6439, o19x6097] q19x10f3Part0078 q19x10f3Part0079 q19x10f3Part0080
    q19x10f3Part0081)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0083 : Tree := (.leaf [o19x3563, o19x3472])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0084 : Tree := (.leaf [o19x3563,o19x6147])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0085 : Tree := (.leaf [o19x6382,o19x6487,o19x6147])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0086 : Tree := (.leaf [o19x6487])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0087 : Tree := (.split [o19x3856, o19x6243, o19x6053,
    o19x3914, o19x6366, o19x6021, o19x6141, o19x3575,
   o19x4109, o19x6439] q19x10f3Part0083 q19x10f3Part0084 q19x10f3Part0085 q19x10f3Part0086)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0088 : Tree := (.leaf [o19x3362, o19x3563, o19x3495,
    o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0089 : Tree := (.leaf [o19x6053,o19x3563,o19x3575,o19x6439])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0090 : Tree := (.leaf [o19x6053,o19x3495,o19x3575])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0091 : Tree := (.leaf
    [o19x3362,o19x3563,o19x3495,o19x3874,o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0092 : Tree := (.split [o19x3856, o19x6243, o19x3739,
    o19x3914, o19x3682, o19x4105, o19x4206, o19x4125] q19x10f3Part0088 q19x10f3Part0089
    q19x10f3Part0090 q19x10f3Part0091)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0093 : Tree := (.split [o19x3567,
   o19x6084, o19x3602, o19x3679, o19x6087, o19x6131, o19x6139, o19x3612, o19x3471, o19x3613,
   o19x3653, o19x3644, o19x4070, o19x6194, o19x3642, o19x6135, o19x4183, o19x6089, o19x6527,
   o19x4086, o19x3509, o19x6090, o19x6148, o19x3583, o19x3693, o19x6115, o19x6093, o19x3482,
   o19x4200, o19x6345, o19x6138, o19x3619] q19x10f3Part0077 q19x10f3Part0082 q19x10f3Part0087
    q19x10f3Part0092)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0094 : Tree := (.leaf [o19x6020, o19x3679, o19x6152,
    o19x6029])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0095 : Tree := (.leaf [o19x3856,o19x6020,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0096 : Tree := (.leaf [o19x3856,o19x6243,o19x3620,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0097 : Tree := (.leaf [o19x3856,o19x6243,o19x3679,o19x6153])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0098 : Tree := (.split [o19x3602,
   o19x3563, o19x6113, o19x6101, o19x3574, o19x3538, o19x3644, o19x6135, o19x3969, o19x6138]
    q19x10f3Part0094 q19x10f3Part0095 q19x10f3Part0096 q19x10f3Part0097)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0099 : Tree := (.leaf [o19x3969, o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0100 : Tree := (.leaf [o19x3969,o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0101 : Tree := (.leaf [o19x6243,o19x6382])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0102 : Tree := (.leaf [o19x6243,o19x3969,o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0103 : Tree := (.split [o19x3856, o19x6020, o19x3602,
    o19x6366, o19x3620, o19x3574, o19x3538, o19x6361,
   o19x3541] q19x10f3Part0099 q19x10f3Part0100 q19x10f3Part0101 q19x10f3Part0102)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0104 : Tree := (.leaf [o19x3602, o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0105 : Tree := (.leaf [o19x6020])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0107 : Tree := (.leaf [o19x3602])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0108 : Tree := (.split [o19x3856, o19x6243, o19x6382,
    o19x3620, o19x6101, o19x3574, o19x3498, o19x3767] q19x10f3Part0104 q19x10f3Part0105
    q19x10f3Part0106 q19x10f3Part0107)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0109 : Tree := (.leaf [o19x3563, o19x6101, o19x3574,
   o19x3969])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0110 : Tree := (.leaf
    [o19x3563,o19x6382,o19x3620,o19x6101,o19x3574,o19x6361])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0111 : Tree := (.leaf
    [o19x6382,o19x3620,o19x6101,o19x3574,o19x3498,o19x3767])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0112 : Tree := (.leaf [o19x6382,o19x6101,o19x6361,o19x3969])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0113 : Tree := (.split [o19x3856, o19x6243, o19x3602,
    o19x6135, o19x6138] q19x10f3Part0109 q19x10f3Part0110 q19x10f3Part0111 q19x10f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0114 : Tree := (.split [o19x3567, o19x6084, o19x6112,
    o19x6053, o19x6128, o19x6087, o19x3572, o19x3469,
   o19x6141, o19x4023, o19x6023, o19x3471, o19x6108, o19x3575, o19x4109, o19x3653, o19x3659,
   o19x3642, o19x4183, o19x6089, o19x6527, o19x4206, o19x6439, o19x6437, o19x3509, o19x6147,
   o19x6090, o19x6115, o19x6093, o19x3631, o19x6478, o19x6435, o19x6097] q19x10f3Part0098
    q19x10f3Part0103 q19x10f3Part0108 q19x10f3Part0113)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0115 : Tree := (.leaf [o19x3602,
   o19x6135, o19x6089, o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0116 : Tree := (.leaf
    [o19x3620,o19x3767,o19x6089,o19x6282,o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0117 : Tree := (.leaf [o19x3620,o19x3767,o19x6282,o19x6395])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0118 : Tree := (.leaf
    [o19x3828,o19x3870,o19x6089,o19x6282,o19x6395,o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0119 : Tree := (.split [o19x3572, o19x6141,
   o19x3471, o19x3575, o19x3642, o19x4183, o19x6527, o19x6487, o19x6090] q19x10f3Part0115
    q19x10f3Part0116 q19x10f3Part0117 q19x10f3Part0118)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0120 : Tree := (.leaf [o19x6089])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0121 : Tree := (.leaf [o19x6089])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0122 : Tree := (.leaf [o19x6116,o19x6284])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0124 : Tree := (.split [o19x3572, o19x6141, o19x3620,
    o19x6101, o19x3575, o19x3498, o19x3767, o19x3642,
   o19x4183, o19x4204, o19x6527, o19x6090] q19x10f3Part0120 q19x10f3Part0121 q19x10f3Part0122
    q19x10f3Part0123)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0125 : Tree := (.leaf [o19x3828, o19x6101, o19x6116,
    o19x6527])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0126 : Tree := (.leaf [o19x6101,o19x6116,o19x6527,o19x6284])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0127 : Tree := (.leaf [o19x3828,o19x6101,o19x6507,o19x6116])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0128 : Tree := (.leaf [o19x3828,o19x6506,o19x6507,o19x6395])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0129 : Tree := (.split [o19x6141, o19x3620, o19x3575,
    o19x3498, o19x3767, o19x3835, o19x3642, o19x3836,
   o19x4204, o19x6282, o19x6406, o19x4090] q19x10f3Part0125 q19x10f3Part0126 q19x10f3Part0127
    q19x10f3Part0128)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0130 : Tree := (.leaf [o19x6141, o19x3575, o19x6527,
    o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0131 : Tree := (.leaf [o19x6141,o19x3620,o19x3575,o19x6527])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0132 : Tree := (.leaf
    [o19x6141,o19x3620,o19x3575,o19x6507,o19x4204,o19x6527])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0133 : Tree := (.leaf [o19x3575,o19x3763,o19x6507])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0134 : Tree := (.split [o19x3828, o19x6246, o19x3870,
    o19x3642, o19x3836, o19x6282, o19x6487, o19x6395] q19x10f3Part0130 q19x10f3Part0131
    q19x10f3Part0132 q19x10f3Part0133)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0135 : Tree := (.split [o19x3856, o19x6050, o19x6243,
    o19x6112, o19x6053, o19x6128, o19x3914, o19x3566,
   o19x6366, o19x3469, o19x6382, o19x4109, o19x6118, o19x3653, o19x6385, o19x3659, o19x3943,
   o19x6439, o19x6361, o19x6528, o19x3909, o19x6383, o19x6478] q19x10f3Part0119 q19x10f3Part0124
    q19x10f3Part0129 q19x10f3Part0134)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0136 : Tree := (.leaf [o19x3362, o19x3913, o19x3739,
   o19x3679, o19x3941, o19x3682, o19x6358, o19x3482])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0137 : Tree := (.leaf
    [o19x3828,o19x3739,o19x3679,o19x3471,o19x3575,o19x3682,o19x6090,o19x3482])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0138 : Tree := (.leaf
    [o19x3913,o19x3679,o19x6382,o19x3941,o19x3471,o19x3482,o19x6528])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0139 : Tree := (.leaf
    [o19x3362,o19x3757,o19x3739,o19x3679,o19x3941,o19x3682])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0140 : Tree := (.split [o19x3567, o19x3602, o19x6195,
    o19x3612, o19x3938, o19x6194, o19x6135,
   o19x6089, o19x6527, o19x6390, o19x6093, o19x6380] q19x10f3Part0136 q19x10f3Part0137
    q19x10f3Part0138 q19x10f3Part0139)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0141 : Tree := (.leaf [o19x6053,
   o19x3679, o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0142 : Tree := (.leaf [o19x6053,o19x3575,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0143 : Tree := (.leaf [o19x6053,o19x3870,o19x3575,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0144 : Tree := (.leaf [o19x3575,o19x3920,o19x6390])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0145 : Tree := (.split [o19x3567, o19x3828, o19x3602,
    o19x6141, o19x6382, o19x3471, o19x3659, o19x4185,
   o19x6135, o19x6089, o19x6527, o19x6439, o19x6093, o19x6528, o19x6478] q19x10f3Part0141
    q19x10f3Part0142 q19x10f3Part0143 q19x10f3Part0144)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0146 : Tree := (.leaf [o19x3941, o19x6135, o19x6527,
    o19x6390])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0147 : Tree := (.leaf [o19x3575,o19x6527,o19x6282])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0148 : Tree := (.leaf [o19x3941,o19x3763,o19x6282])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0149 : Tree := (.leaf [o19x3941,o19x6135,o19x6390])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0150 : Tree := (.split [o19x6050, o19x3828, o19x6382,
    o19x3870, o19x3471, o19x3659, o19x3836, o19x4185,
   o19x6439, o19x3887, o19x6528, o19x6383] q19x10f3Part0146 q19x10f3Part0147 q19x10f3Part0148
    q19x10f3Part0149)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0151 : Tree := (.leaf [o19x3567, o19x3757, o19x3602,
    o19x3739,
   o19x6194, o19x6089])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0152 : Tree := (.leaf
    [o19x3567,o19x3870,o19x3938,o19x3659,o19x3835,o19x3887])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0153 : Tree := (.leaf
    [o19x3757,o19x3870,o19x4223,o19x3853,o19x3659,o19x3835])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0154 : Tree := (.leaf
    [o19x6206,o19x3567,o19x4069,o19x3870,o19x3835,o19x6530])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0155 : Tree := (.split [o19x3528, o19x3828, o19x3913,
    o19x6195, o19x3941, o19x3920, o19x3836, o19x6135,
   o19x6257, o19x4114, o19x6390, o19x6528] q19x10f3Part0151 q19x10f3Part0152 q19x10f3Part0153
    q19x10f3Part0154)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0156 : Tree := (.split [o19x3856, o19x6243, o19x6112,
    o19x3914, o19x3495, o19x3566, o19x6366, o19x6246,
   o19x6131, o19x3653, o19x6385, o19x6170, o19x3642, o19x3499, o19x4110, o19x6487, o19x6395,
   o19x6115, o19x4101, o19x6345, o19x6138, o19x3619, o19x6363, o19x4123, o19x6529, o19x6304,
   o19x4125] q19x10f3Part0140 q19x10f3Part0145 q19x10f3Part0150 q19x10f3Part0155)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0157 : Tree := (.split [o19x3621, o19x6127, o19x6106,
    o19x3649, o19x3650, o19x3663, o19x3501, o19x3666,
   o19x6070, o19x3667, o19x3841, o19x3576, o19x3652, o19x6122, o19x6061, o19x3475, o19x6375,
   o19x6480, o19x6447, o19x3844, o19x4083, o19x6203, o19x6376, o19x4085, o19x6377, o19x3601,
   o19x3618, o19x6525, o19x3638, o19x3935, o19x6378, o19x3700, o19x4152] q19x10f3Part0093
    q19x10f3Part0114 q19x10f3Part0135 q19x10f3Part0156)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0158 : Tree := (.leaf [o19x4069])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0160 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0162 : Tree := (.split [o19x6206, o19x3877, o19x3612,
    o19x3853,
   o19x3642, o19x4181, o19x4085] q19x10f3Part0158 q19x10f3Part0159 q19x10f3Part0160
    q19x10f3Part0161)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0163 : Tree := (.leaf [o19x6242, o19x3666])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0164 : Tree := (.leaf
    [o19x3666,o19x3943,o19x6282,o19x6439,o19x3748])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0165 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0166 : Tree := (.leaf [o19x6242,o19x3757])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0167 : Tree := (.split [o19x6085, o19x6175, o19x3652,
    o19x3763, o19x3659, o19x3642, o19x4185, o19x6480,
   o19x4107] q19x10f3Part0163 q19x10f3Part0164 q19x10f3Part0165 q19x10f3Part0166)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0168 : Tree := (.leaf [o19x3757])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0169 : Tree := (.leaf [o19x4109])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0170 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0171 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0172 : Tree := (.split
    [o19x6242,o19x6238,o19x3938,o19x3763,o19x6404] q19x10f3Part0168 q19x10f3Part0169
    q19x10f3Part0170 q19x10f3Part0171)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0175 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0176 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0177 : Tree := (.split [o19x6242,o19x6206,o19x6253,o19x6404]
    q19x10f3Part0173 q19x10f3Part0174 q19x10f3Part0175 q19x10f3Part0176)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0178 : Tree := (.split [o19x3856,
   o19x3913, o19x6128, o19x6366, o19x6087, o19x3501, o19x6382, o19x3576, o19x3920, o19x4105,
   o19x3835, o19x4229, o19x4071, o19x3872, o19x6390, o19x3907, o19x3935, o19x6345, o19x6363,
   o19x6286, o19x6529, o19x6304, o19x4152] q19x10f3Part0162 q19x10f3Part0167 q19x10f3Part0172
    q19x10f3Part0177)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0179 : Tree := (.leaf [o19x3666, o19x3642, o19x6487,
   o19x3907])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0180 : Tree := (.leaf
    [o19x3666,o19x3620,o19x6506,o19x3575,o19x4204])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0181 : Tree := (.leaf [o19x6274,o19x6506,o19x3824,o19x4204])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0182 : Tree := (.leaf [o19x6242,o19x6506])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0183 : Tree := (.split [o19x6085,
   o19x3469, o19x3652, o19x3748, o19x3700, o19x4152] q19x10f3Part0179 q19x10f3Part0180
    q19x10f3Part0181 q19x10f3Part0182)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0184 : Tree := (.leaf [o19x3683])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0185 : Tree := (.leaf [o19x6141,o19x3498])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0186 : Tree := (.leaf [o19x4041])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0187 : Tree := (.leaf [o19x6274])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0188 : Tree := (.split [o19x6085, o19x3469, o19x3666,
    o19x3620, o19x6506, o19x3652, o19x4204, o19x3748,
   o19x3700, o19x4152] q19x10f3Part0184 q19x10f3Part0185 q19x10f3Part0186 q19x10f3Part0187)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0189 : Tree := (.leaf [o19x6085, o19x4152])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0190 : Tree := (.leaf [o19x6085,o19x4152])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0191 : Tree := (.leaf [o19x6242,o19x3498])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0192 : Tree := (.leaf [o19x6242,o19x3872])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0193 : Tree := (.split [o19x3757, o19x6285, o19x6274,
    o19x3877, o19x3469, o19x6506, o19x4204, o19x4044,
   o19x3700] q19x10f3Part0189 q19x10f3Part0190 q19x10f3Part0191 q19x10f3Part0192)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0194 : Tree := (.leaf [o19x6085,o19x3938,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0195 : Tree := (.leaf [o19x6085,o19x4204,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0196 : Tree := (.leaf [o19x3757])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0197 : Tree := (.leaf [o19x3757])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0198 : Tree := (.split
    [o19x6242,o19x6238,o19x6506,o19x3872,o19x4152] q19x10f3Part0194 q19x10f3Part0195
    q19x10f3Part0196 q19x10f3Part0197)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0199 : Tree := (.split [o19x3856, o19x6128, o19x6127,
    o19x6366, o19x3501, o19x3625, o19x6382, o19x3667,
   o19x3576, o19x4109, o19x3763, o19x3659, o19x3835, o19x3943, o19x4071, o19x6282, o19x6439,
   o19x6377, o19x6383, o19x6355, o19x6363, o19x6286, o19x6529, o19x6531] q19x10f3Part0183
    q19x10f3Part0188 q19x10f3Part0193 q19x10f3Part0198)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0200 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0201 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0202 : Tree := (.split [o19x3621, o19x6243, o19x6112,
    o19x3828, o19x3914, o19x3566, o19x6129, o19x3663,
   o19x6246, o19x3870, o19x6113, o19x6367, o19x6108, o19x6118, o19x3752, o19x6385, o19x6393,
   o19x3836, o19x6281, o19x6394, o19x6507, o19x6375, o19x6296, o19x6257, o19x6368, o19x3844,
   o19x6530, o19x6121, o19x6395, o19x3887, o19x6396, o19x4097, o19x3865, o19x6528, o19x4101,
   o19x3822, o19x6399, o19x4102, o19x3618, o19x6369, o19x3866, o19x4123] q19x10f3Part0178
    q19x10f3Part0199 q19x10f3Part0200 q19x10f3Part0201)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0203 : Tree := (.leaf [o19x3400,
   o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0204 : Tree := (.leaf [o19x3567,o19x4103])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0205 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0206 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0207 : Tree := (.split [o19x3847, o19x6057, o19x3895]
    q19x10f3Part0203 q19x10f3Part0204 q19x10f3Part0205 q19x10f3Part0206)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0208 : Tree := (.leaf [o19x3847,o19x6057,o19x6346])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0209 : Tree := (.leaf [o19x6115,o19x4122])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0210 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0211 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0212 : Tree := (.split [o19x3528,o19x3910]
    q19x10f3Part0208 q19x10f3Part0209 q19x10f3Part0210 q19x10f3Part0211)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0213 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0214 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0215 : Tree := (.split [o19x3755,
   o19x3647, o19x3634, o19x4050, o19x6247, o19x3914, o19x3495, o19x3815, o19x3442, o19x6195,
   o19x3954, o19x6130, o19x3917, o19x3455, o19x4118, o19x4119, o19x6341, o19x6186, o19x6410,
   o19x6178, o19x4219, o19x6373] q19x10f3Part0207 q19x10f3Part0212 q19x10f3Part0213
    q19x10f3Part0214)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0216 : Tree := (.leaf [o19x3567, o19x3755])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0217 : Tree := (.leaf [o19x3567,o19x6194,o19x6375])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0218 : Tree := (.leaf [o19x3877,o19x6375,o19x6257])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0219 : Tree := (.leaf [o19x3847,o19x3755,o19x4050])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0220 : Tree := (.split [o19x3528, o19x6247, o19x3815,
    o19x3442,
   o19x4069, o19x6200] q19x10f3Part0216 q19x10f3Part0217 q19x10f3Part0218 q19x10f3Part0219)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0221 : Tree := (.leaf [o19x3602, o19x6298, o19x3499])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0222 : Tree := (.leaf [o19x6128,o19x3877,o19x3835])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0223 : Tree := (.leaf [o19x6128,o19x6298,o19x3877,o19x3835])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0224 : Tree := (.leaf [o19x3815,o19x3877,o19x3835])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0225 : Tree := (.split [o19x3528, o19x3828, o19x6366,
    o19x4069, o19x6131, o19x3870, o19x3667, o19x3642,
   o19x6375, o19x6257, o19x6378] q19x10f3Part0221 q19x10f3Part0222 q19x10f3Part0223
    q19x10f3Part0224)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0226 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0227 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0228 : Tree := (.split [o19x3621, o19x6243, o19x3914,
    o19x3495, o19x6195, o19x3650, o19x3663, o19x6246,
   o19x6130, o19x3941, o19x6108, o19x6061, o19x6357, o19x4070, o19x3844, o19x6137, o19x3725,
   o19x6363, o19x4123, o19x6364, o19x4125] q19x10f3Part0220 q19x10f3Part0225 q19x10f3Part0226
    q19x10f3Part0227)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0229 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0230 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0231 : Tree := (.split [o19x3856, o19x6206, o19x3913,
    o19x3566, o19x6068, o19x6087, o19x3612, o19x3938,
   o19x3734, o19x3853, o19x4105, o19x3836, o19x4181, o19x6083, o19x4114, o19x6404, o19x3774,
   o19x6390, o19x6374, o19x6348, o19x6397, o19x6398, o19x6405, o19x6406, o19x6193, o19x4116,
   o19x6407, o19x6391, o19x6482, o19x4117, o19x6532, o19x6408, o19x6305] q19x10f3Part0215
    q19x10f3Part0228 q19x10f3Part0229 q19x10f3Part0230)
/-- Generated certificate helper. -/
noncomputable def q19x10f3Part0232 : Tree := (.split [] q19x10f3Part0072
    q19x10f3Part0157 q19x10f3Part0202 q19x10f3Part0231)

/-- Generated certificate tree. -/
noncomputable def q19x10f3 : Tree := q19x10f3Part0232
theorem okq19x10f3 : (covered 19 dirs19 (5, 2, 5) (0, -1, 0) (1, 0, 1) q19x10f3 |||
  (sunMask% [
      "800200018z20/1z13/1z28/41000cz12/8cz56/40ez17/14008z13/40000006z19/2z19/1z58/1",
      "8z15/4z18/10000082z25/1z21/8z17/4z20/410000002z310/24z10/2z20/e00400000008008z",
      "71/c480000000400682000000042000092000000004z26/8z91/4001z84/6100000108004z13/1",
      "z1485/2002z21/4z166/12z36/19000001z18/100001z17/21840001z17/42002z72/102z31/4z",
      "27/602100001z87/404z12/28z77/4z73/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
