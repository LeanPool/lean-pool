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
noncomputable def q19x10f3_part_0000 : Tree := (.leaf [o19x3400, o19x3679, o19x3407])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0004 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0005 : Tree := (.split [o19x3679,o19x3407,o19x3536]
    q19x10f3_part_0001 q19x10f3_part_0002 q19x10f3_part_0003 q19x10f3_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0006 : Tree := (.leaf [o19x3407])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0007 : Tree := (.leaf [o19x3407])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0008 : Tree := (.leaf [o19x6083])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0009 : Tree := (.leaf [o19x3407])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0010 : Tree := (.split [o19x3679,o19x3914,o19x6355]
    q19x10f3_part_0006 q19x10f3_part_0007 q19x10f3_part_0008 q19x10f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0011 : Tree := (.leaf [o19x3400,o19x3914,o19x3407])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0012 : Tree := (.split [o19x3621, o19x3362, o19x3721,
    o19x6247, o19x6057, o19x6298, o19x6195, o19x3663,
    o19x3874, o19x6200, o19x6131, o19x3612, o19x3455, o19x3529, o19x6061, o19x6194, o19x3682,
    o19x6148, o19x6362, o19x3485, o19x6202, o19x6350] q19x10f3_part_0000 q19x10f3_part_0005
    q19x10f3_part_0010 q19x10f3_part_0011)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0013 : Tree := (.leaf [o19x6045])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0014 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0016 : Tree := (.leaf [o19x6045])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0017 : Tree := (.split [o19x6247, o19x6057,
   o19x3407, o19x6054, o19x3874, o19x3536, o19x3482, o19x6362, o19x6202, o19x3726, o19x3394,
   o19x3493, o19x6169] q19x10f3_part_0013 q19x10f3_part_0014 q19x10f3_part_0015 q19x10f3_part_0016)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0018 : Tree := (.leaf [o19x3495, o19x6200])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0019 : Tree := (.leaf [o19x6106])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0020 : Tree := (.leaf [o19x6106])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0021 : Tree := (.leaf [o19x3495,o19x6200,o19x6362])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0022 : Tree := (.split [o19x3407, o19x6054, o19x6139,
    o19x3536, o19x3538, o19x6090, o19x3583, o19x3693,
   o19x6093, o19x3482, o19x6376, o19x3726, o19x3394, o19x3493, o19x4140, o19x6169]
    q19x10f3_part_0018 q19x10f3_part_0019 q19x10f3_part_0020 q19x10f3_part_0021)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0023 : Tree := (.leaf [o19x6298, o19x6054, o19x3536,
    o19x3726, o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0024 : Tree := (.leaf [o19x6054,o19x3536,o19x6375,o19x3726])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0025 : Tree := (.leaf [o19x3536,o19x6375,o19x3726,o19x3493])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0026 : Tree := (.leaf [o19x6298])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0027 : Tree := (.split [o19x3914, o19x3495, o19x3874,
    o19x6200, o19x6139, o19x3800, o19x6090, o19x3482,
   o19x3935] q19x10f3_part_0023 q19x10f3_part_0024 q19x10f3_part_0025 q19x10f3_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0028 : Tree := (.leaf [o19x6045, o19x3407, o19x6054,
    o19x3536])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0029 : Tree := (.leaf [o19x3407,o19x6054,o19x3536,o19x3726])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0030 : Tree := (.leaf [o19x6350])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0031 : Tree := (.leaf [o19x6350])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0032 : Tree := (.split [o19x6247, o19x3914, o19x3495,
    o19x6298, o19x3874, o19x6362, o19x3394, o19x3935] q19x10f3_part_0028 q19x10f3_part_0029
    q19x10f3_part_0030 q19x10f3_part_0031)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0033 : Tree := (.split [o19x3621, o19x3362, o19x3739,
    o19x3679, o19x3563, o19x6127, o19x3663, o19x6131,
   o19x6140, o19x3612, o19x3529, o19x3472, o19x3613, o19x3667, o19x6061, o19x6194, o19x3682,
   o19x3642, o19x3509, o19x6148, o19x3485, o19x3534, o19x6097] q19x10f3_part_0017 q19x10f3_part_0022
    q19x10f3_part_0027 q19x10f3_part_0032)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0034 : Tree := (.leaf [o19x3679, o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0035 : Tree := (.leaf [o19x3757,o19x3679,o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0036 : Tree := (.leaf [o19x3757,o19x6390,o19x4103])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0037 : Tree := (.leaf [o19x6206,o19x6390,o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0038 : Tree := (.split [o19x3362, o19x6247, o19x3739,
    o19x6298,
   o19x6359, o19x6194, o19x3682, o19x6148, o19x6350, o19x6097] q19x10f3_part_0034 q19x10f3_part_0035
    q19x10f3_part_0036 q19x10f3_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0039 : Tree := (.leaf [o19x6298])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0040 : Tree := (.leaf [o19x6243,o19x3679,o19x3941])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0041 : Tree := (.leaf [o19x6243,o19x3941])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0042 : Tree := (.leaf [o19x6243,o19x6298,o19x3941])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0043 : Tree := (.split [o19x3362, o19x3757, o19x3739,
    o19x6366, o19x3682, o19x6358, o19x6375, o19x6148,
   o19x6390, o19x6097] q19x10f3_part_0039 q19x10f3_part_0040 q19x10f3_part_0041 q19x10f3_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0044 : Tree := (.leaf [o19x6206,
   o19x3739, o19x6298, o19x6194])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0045 : Tree := (.leaf [o19x3362,o19x3739,o19x6194])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0046 : Tree := (.leaf [o19x6206,o19x3870])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0047 : Tree := (.leaf [o19x6206,o19x3739,o19x6298,o19x6194])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0048 : Tree := (.split [o19x3757, o19x6243, o19x6366,
    o19x3941, o19x3499, o19x6375, o19x6390] q19x10f3_part_0044 q19x10f3_part_0045 q19x10f3_part_0046
    q19x10f3_part_0047)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0049 : Tree := (.leaf [o19x3682,
   o19x6148])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0050 : Tree := (.leaf [o19x6243,o19x3682,o19x6375])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0051 : Tree := (.leaf [o19x6243,o19x6375])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0052 : Tree := (.leaf [o19x6243])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0053 : Tree := (.split [o19x6206, o19x6247, o19x3739,
    o19x6298, o19x6194, o19x6390, o19x4103] q19x10f3_part_0049 q19x10f3_part_0050 q19x10f3_part_0051
    q19x10f3_part_0052)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0054 : Tree := (.split [o19x3621, o19x3856, o19x3913,
    o19x3914, o19x3495, o19x6195, o19x3663, o19x6200,
   o19x6131, o19x3667, o19x3920, o19x6061, o19x6357, o19x3475, o19x3642, o19x6083, o19x3953,
   o19x6524, o19x6525, o19x3935, o19x6526] q19x10f3_part_0038 q19x10f3_part_0043 q19x10f3_part_0048
    q19x10f3_part_0053)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0055 : Tree := (.leaf [o19x3400, o19x6047, o19x3752])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0056 : Tree := (.leaf [o19x3721,o19x6047])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0057 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0058 : Tree := (.leaf [o19x6206,o19x6390])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0059 : Tree := (.leaf [o19x6206,o19x3721,o19x6047])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0060 : Tree := (.split
    [o19x6045,o19x3663,o19x3752,o19x3475,o19x3682,o19x6148] q19x10f3_part_0056 q19x10f3_part_0057
    q19x10f3_part_0058 q19x10f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0061 : Tree := (.leaf [o19x3721, o19x6047,
   o19x3682, o19x6148])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0062 : Tree := (.leaf [o19x3682,o19x6148,o19x4103])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0063 : Tree := (.leaf [o19x3755,o19x3910])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0064 : Tree := (.leaf [o19x3755,o19x6148,o19x4103])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0065 : Tree := (.split [o19x3752, o19x3475, o19x3836,
    o19x6390, o19x6373, o19x3394] q19x10f3_part_0061 q19x10f3_part_0062 q19x10f3_part_0063
    q19x10f3_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0066 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0067 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0068 : Tree := (.leaf [o19x3755])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0069 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0070 : Tree := (.split
    [o19x6206,o19x3721,o19x6047,o19x3836,o19x6148] q19x10f3_part_0066 q19x10f3_part_0067
    q19x10f3_part_0068 q19x10f3_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0071 : Tree := (.split [o19x3856, o19x3362, o19x3647,
    o19x6247, o19x3913, o19x3739, o19x3914, o19x3495,
   o19x6298, o19x6195, o19x6200, o19x3612, o19x3455, o19x3472, o19x6359, o19x6194, o19x6083,
   o19x6355, o19x6350] q19x10f3_part_0055 q19x10f3_part_0060 q19x10f3_part_0065 q19x10f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0072 : Tree := (.split [o19x3567, o19x6084, o19x6049,
    o19x3634, o19x3602, o19x3566, o19x6068,
    o19x3649, o19x3650, o19x6087, o19x6130, o19x4069, o19x3938, o19x3734, o19x3652, o19x3750,
    o19x3827, o19x3644, o19x4070, o19x4105, o19x6135, o19x6480, o19x4071, o19x6523, o19x6091,
    o19x6115, o19x6137, o19x4219, o19x6125, o19x6344, o19x6138, o19x6346, o19x6378, o19x4125]
    q19x10f3_part_0012 q19x10f3_part_0033 q19x10f3_part_0054 q19x10f3_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0073 : Tree := (.leaf [o19x3362, o19x3407, o19x6140,
    o19x3413, o19x4105, o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0074 : Tree := (.leaf [o19x6054,o19x3413,o19x6056,o19x4206])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0075 : Tree := (.leaf [o19x6243,o19x4206,o19x6439])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0076 : Tree := (.leaf [o19x3362,o19x6140,o19x4105])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0077 : Tree := (.split [o19x6053, o19x3739, o19x3563,
    o19x3529,
   o19x6152, o19x3536, o19x3472, o19x3575, o19x3538, o19x3682, o19x3485, o19x3493, o19x6169,
   o19x6097, o19x4125] q19x10f3_part_0073 q19x10f3_part_0074 q19x10f3_part_0075 q19x10f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0078 : Tree := (.leaf [o19x4109, o19x3413, o19x3682,
    o19x3485,
   o19x6169])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0079 : Tree := (.leaf
    [o19x6101,o19x4109,o19x6029,o19x6435,o19x6169])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0080 : Tree := (.leaf
    [o19x3856,o19x6243,o19x6101,o19x4109,o19x6147])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0081 : Tree := (.leaf [o19x3856,o19x6243,o19x4109])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0082 : Tree := (.split [o19x6053, o19x3563, o19x6021,
    o19x6141, o19x6152, o19x3536, o19x3472, o19x3575,
   o19x6056, o19x4206, o19x6439, o19x6097] q19x10f3_part_0078 q19x10f3_part_0079 q19x10f3_part_0080
    q19x10f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0083 : Tree := (.leaf [o19x3563, o19x3472])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0084 : Tree := (.leaf [o19x3563,o19x6147])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0085 : Tree := (.leaf [o19x6382,o19x6487,o19x6147])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0086 : Tree := (.leaf [o19x6487])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0087 : Tree := (.split [o19x3856, o19x6243, o19x6053,
    o19x3914, o19x6366, o19x6021, o19x6141, o19x3575,
   o19x4109, o19x6439] q19x10f3_part_0083 q19x10f3_part_0084 q19x10f3_part_0085 q19x10f3_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0088 : Tree := (.leaf [o19x3362, o19x3563, o19x3495,
    o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0089 : Tree := (.leaf [o19x6053,o19x3563,o19x3575,o19x6439])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0090 : Tree := (.leaf [o19x6053,o19x3495,o19x3575])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0091 : Tree := (.leaf
    [o19x3362,o19x3563,o19x3495,o19x3874,o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0092 : Tree := (.split [o19x3856, o19x6243, o19x3739,
    o19x3914, o19x3682, o19x4105, o19x4206, o19x4125] q19x10f3_part_0088 q19x10f3_part_0089
    q19x10f3_part_0090 q19x10f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0093 : Tree := (.split [o19x3567,
   o19x6084, o19x3602, o19x3679, o19x6087, o19x6131, o19x6139, o19x3612, o19x3471, o19x3613,
   o19x3653, o19x3644, o19x4070, o19x6194, o19x3642, o19x6135, o19x4183, o19x6089, o19x6527,
   o19x4086, o19x3509, o19x6090, o19x6148, o19x3583, o19x3693, o19x6115, o19x6093, o19x3482,
   o19x4200, o19x6345, o19x6138, o19x3619] q19x10f3_part_0077 q19x10f3_part_0082 q19x10f3_part_0087
    q19x10f3_part_0092)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0094 : Tree := (.leaf [o19x6020, o19x3679, o19x6152,
    o19x6029])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0095 : Tree := (.leaf [o19x3856,o19x6020,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0096 : Tree := (.leaf [o19x3856,o19x6243,o19x3620,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0097 : Tree := (.leaf [o19x3856,o19x6243,o19x3679,o19x6153])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0098 : Tree := (.split [o19x3602,
   o19x3563, o19x6113, o19x6101, o19x3574, o19x3538, o19x3644, o19x6135, o19x3969, o19x6138]
    q19x10f3_part_0094 q19x10f3_part_0095 q19x10f3_part_0096 q19x10f3_part_0097)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0099 : Tree := (.leaf [o19x3969, o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0100 : Tree := (.leaf [o19x3969,o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0101 : Tree := (.leaf [o19x6243,o19x6382])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0102 : Tree := (.leaf [o19x6243,o19x3969,o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0103 : Tree := (.split [o19x3856, o19x6020, o19x3602,
    o19x6366, o19x3620, o19x3574, o19x3538, o19x6361,
   o19x3541] q19x10f3_part_0099 q19x10f3_part_0100 q19x10f3_part_0101 q19x10f3_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0104 : Tree := (.leaf [o19x3602, o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0105 : Tree := (.leaf [o19x6020])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0107 : Tree := (.leaf [o19x3602])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0108 : Tree := (.split [o19x3856, o19x6243, o19x6382,
    o19x3620, o19x6101, o19x3574, o19x3498, o19x3767] q19x10f3_part_0104 q19x10f3_part_0105
    q19x10f3_part_0106 q19x10f3_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0109 : Tree := (.leaf [o19x3563, o19x6101, o19x3574,
   o19x3969])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0110 : Tree := (.leaf
    [o19x3563,o19x6382,o19x3620,o19x6101,o19x3574,o19x6361])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0111 : Tree := (.leaf
    [o19x6382,o19x3620,o19x6101,o19x3574,o19x3498,o19x3767])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0112 : Tree := (.leaf [o19x6382,o19x6101,o19x6361,o19x3969])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0113 : Tree := (.split [o19x3856, o19x6243, o19x3602,
    o19x6135, o19x6138] q19x10f3_part_0109 q19x10f3_part_0110 q19x10f3_part_0111 q19x10f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0114 : Tree := (.split [o19x3567, o19x6084, o19x6112,
    o19x6053, o19x6128, o19x6087, o19x3572, o19x3469,
   o19x6141, o19x4023, o19x6023, o19x3471, o19x6108, o19x3575, o19x4109, o19x3653, o19x3659,
   o19x3642, o19x4183, o19x6089, o19x6527, o19x4206, o19x6439, o19x6437, o19x3509, o19x6147,
   o19x6090, o19x6115, o19x6093, o19x3631, o19x6478, o19x6435, o19x6097] q19x10f3_part_0098
    q19x10f3_part_0103 q19x10f3_part_0108 q19x10f3_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0115 : Tree := (.leaf [o19x3602,
   o19x6135, o19x6089, o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0116 : Tree := (.leaf
    [o19x3620,o19x3767,o19x6089,o19x6282,o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0117 : Tree := (.leaf [o19x3620,o19x3767,o19x6282,o19x6395])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0118 : Tree := (.leaf
    [o19x3828,o19x3870,o19x6089,o19x6282,o19x6395,o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0119 : Tree := (.split [o19x3572, o19x6141,
   o19x3471, o19x3575, o19x3642, o19x4183, o19x6527, o19x6487, o19x6090] q19x10f3_part_0115
    q19x10f3_part_0116 q19x10f3_part_0117 q19x10f3_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0120 : Tree := (.leaf [o19x6089])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0121 : Tree := (.leaf [o19x6089])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0122 : Tree := (.leaf [o19x6116,o19x6284])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0124 : Tree := (.split [o19x3572, o19x6141, o19x3620,
    o19x6101, o19x3575, o19x3498, o19x3767, o19x3642,
   o19x4183, o19x4204, o19x6527, o19x6090] q19x10f3_part_0120 q19x10f3_part_0121 q19x10f3_part_0122
    q19x10f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0125 : Tree := (.leaf [o19x3828, o19x6101, o19x6116,
    o19x6527])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0126 : Tree := (.leaf [o19x6101,o19x6116,o19x6527,o19x6284])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0127 : Tree := (.leaf [o19x3828,o19x6101,o19x6507,o19x6116])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0128 : Tree := (.leaf [o19x3828,o19x6506,o19x6507,o19x6395])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0129 : Tree := (.split [o19x6141, o19x3620, o19x3575,
    o19x3498, o19x3767, o19x3835, o19x3642, o19x3836,
   o19x4204, o19x6282, o19x6406, o19x4090] q19x10f3_part_0125 q19x10f3_part_0126 q19x10f3_part_0127
    q19x10f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0130 : Tree := (.leaf [o19x6141, o19x3575, o19x6527,
    o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0131 : Tree := (.leaf [o19x6141,o19x3620,o19x3575,o19x6527])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0132 : Tree := (.leaf
    [o19x6141,o19x3620,o19x3575,o19x6507,o19x4204,o19x6527])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0133 : Tree := (.leaf [o19x3575,o19x3763,o19x6507])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0134 : Tree := (.split [o19x3828, o19x6246, o19x3870,
    o19x3642, o19x3836, o19x6282, o19x6487, o19x6395] q19x10f3_part_0130 q19x10f3_part_0131
    q19x10f3_part_0132 q19x10f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0135 : Tree := (.split [o19x3856, o19x6050, o19x6243,
    o19x6112, o19x6053, o19x6128, o19x3914, o19x3566,
   o19x6366, o19x3469, o19x6382, o19x4109, o19x6118, o19x3653, o19x6385, o19x3659, o19x3943,
   o19x6439, o19x6361, o19x6528, o19x3909, o19x6383, o19x6478] q19x10f3_part_0119 q19x10f3_part_0124
    q19x10f3_part_0129 q19x10f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0136 : Tree := (.leaf [o19x3362, o19x3913, o19x3739,
   o19x3679, o19x3941, o19x3682, o19x6358, o19x3482])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0137 : Tree := (.leaf
    [o19x3828,o19x3739,o19x3679,o19x3471,o19x3575,o19x3682,o19x6090,o19x3482])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0138 : Tree := (.leaf
    [o19x3913,o19x3679,o19x6382,o19x3941,o19x3471,o19x3482,o19x6528])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0139 : Tree := (.leaf
    [o19x3362,o19x3757,o19x3739,o19x3679,o19x3941,o19x3682])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0140 : Tree := (.split [o19x3567, o19x3602, o19x6195,
    o19x3612, o19x3938, o19x6194, o19x6135,
   o19x6089, o19x6527, o19x6390, o19x6093, o19x6380] q19x10f3_part_0136 q19x10f3_part_0137
    q19x10f3_part_0138 q19x10f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0141 : Tree := (.leaf [o19x6053,
   o19x3679, o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0142 : Tree := (.leaf [o19x6053,o19x3575,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0143 : Tree := (.leaf [o19x6053,o19x3870,o19x3575,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0144 : Tree := (.leaf [o19x3575,o19x3920,o19x6390])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0145 : Tree := (.split [o19x3567, o19x3828, o19x3602,
    o19x6141, o19x6382, o19x3471, o19x3659, o19x4185,
   o19x6135, o19x6089, o19x6527, o19x6439, o19x6093, o19x6528, o19x6478] q19x10f3_part_0141
    q19x10f3_part_0142 q19x10f3_part_0143 q19x10f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0146 : Tree := (.leaf [o19x3941, o19x6135, o19x6527,
    o19x6390])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0147 : Tree := (.leaf [o19x3575,o19x6527,o19x6282])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0148 : Tree := (.leaf [o19x3941,o19x3763,o19x6282])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0149 : Tree := (.leaf [o19x3941,o19x6135,o19x6390])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0150 : Tree := (.split [o19x6050, o19x3828, o19x6382,
    o19x3870, o19x3471, o19x3659, o19x3836, o19x4185,
   o19x6439, o19x3887, o19x6528, o19x6383] q19x10f3_part_0146 q19x10f3_part_0147 q19x10f3_part_0148
    q19x10f3_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0151 : Tree := (.leaf [o19x3567, o19x3757, o19x3602,
    o19x3739,
   o19x6194, o19x6089])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0152 : Tree := (.leaf
    [o19x3567,o19x3870,o19x3938,o19x3659,o19x3835,o19x3887])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0153 : Tree := (.leaf
    [o19x3757,o19x3870,o19x4223,o19x3853,o19x3659,o19x3835])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0154 : Tree := (.leaf
    [o19x6206,o19x3567,o19x4069,o19x3870,o19x3835,o19x6530])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0155 : Tree := (.split [o19x3528, o19x3828, o19x3913,
    o19x6195, o19x3941, o19x3920, o19x3836, o19x6135,
   o19x6257, o19x4114, o19x6390, o19x6528] q19x10f3_part_0151 q19x10f3_part_0152 q19x10f3_part_0153
    q19x10f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0156 : Tree := (.split [o19x3856, o19x6243, o19x6112,
    o19x3914, o19x3495, o19x3566, o19x6366, o19x6246,
   o19x6131, o19x3653, o19x6385, o19x6170, o19x3642, o19x3499, o19x4110, o19x6487, o19x6395,
   o19x6115, o19x4101, o19x6345, o19x6138, o19x3619, o19x6363, o19x4123, o19x6529, o19x6304,
   o19x4125] q19x10f3_part_0140 q19x10f3_part_0145 q19x10f3_part_0150 q19x10f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0157 : Tree := (.split [o19x3621, o19x6127, o19x6106,
    o19x3649, o19x3650, o19x3663, o19x3501, o19x3666,
   o19x6070, o19x3667, o19x3841, o19x3576, o19x3652, o19x6122, o19x6061, o19x3475, o19x6375,
   o19x6480, o19x6447, o19x3844, o19x4083, o19x6203, o19x6376, o19x4085, o19x6377, o19x3601,
   o19x3618, o19x6525, o19x3638, o19x3935, o19x6378, o19x3700, o19x4152] q19x10f3_part_0093
    q19x10f3_part_0114 q19x10f3_part_0135 q19x10f3_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0158 : Tree := (.leaf [o19x4069])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0159 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0160 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0161 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0162 : Tree := (.split [o19x6206, o19x3877, o19x3612,
    o19x3853,
   o19x3642, o19x4181, o19x4085] q19x10f3_part_0158 q19x10f3_part_0159 q19x10f3_part_0160
    q19x10f3_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0163 : Tree := (.leaf [o19x6242, o19x3666])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0164 : Tree := (.leaf
    [o19x3666,o19x3943,o19x6282,o19x6439,o19x3748])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0165 : Tree := (.leaf [o19x6242])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0166 : Tree := (.leaf [o19x6242,o19x3757])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0167 : Tree := (.split [o19x6085, o19x6175, o19x3652,
    o19x3763, o19x3659, o19x3642, o19x4185, o19x6480,
   o19x4107] q19x10f3_part_0163 q19x10f3_part_0164 q19x10f3_part_0165 q19x10f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0168 : Tree := (.leaf [o19x3757])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0169 : Tree := (.leaf [o19x4109])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0170 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0171 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0172 : Tree := (.split
    [o19x6242,o19x6238,o19x3938,o19x3763,o19x6404] q19x10f3_part_0168 q19x10f3_part_0169
    q19x10f3_part_0170 q19x10f3_part_0171)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0173 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0175 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0176 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0177 : Tree := (.split [o19x6242,o19x6206,o19x6253,o19x6404]
    q19x10f3_part_0173 q19x10f3_part_0174 q19x10f3_part_0175 q19x10f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0178 : Tree := (.split [o19x3856,
   o19x3913, o19x6128, o19x6366, o19x6087, o19x3501, o19x6382, o19x3576, o19x3920, o19x4105,
   o19x3835, o19x4229, o19x4071, o19x3872, o19x6390, o19x3907, o19x3935, o19x6345, o19x6363,
   o19x6286, o19x6529, o19x6304, o19x4152] q19x10f3_part_0162 q19x10f3_part_0167 q19x10f3_part_0172
    q19x10f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0179 : Tree := (.leaf [o19x3666, o19x3642, o19x6487,
   o19x3907])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0180 : Tree := (.leaf
    [o19x3666,o19x3620,o19x6506,o19x3575,o19x4204])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0181 : Tree := (.leaf [o19x6274,o19x6506,o19x3824,o19x4204])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0182 : Tree := (.leaf [o19x6242,o19x6506])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0183 : Tree := (.split [o19x6085,
   o19x3469, o19x3652, o19x3748, o19x3700, o19x4152] q19x10f3_part_0179 q19x10f3_part_0180
    q19x10f3_part_0181 q19x10f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0184 : Tree := (.leaf [o19x3683])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0185 : Tree := (.leaf [o19x6141,o19x3498])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0186 : Tree := (.leaf [o19x4041])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0187 : Tree := (.leaf [o19x6274])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0188 : Tree := (.split [o19x6085, o19x3469, o19x3666,
    o19x3620, o19x6506, o19x3652, o19x4204, o19x3748,
   o19x3700, o19x4152] q19x10f3_part_0184 q19x10f3_part_0185 q19x10f3_part_0186 q19x10f3_part_0187)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0189 : Tree := (.leaf [o19x6085, o19x4152])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0190 : Tree := (.leaf [o19x6085,o19x4152])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0191 : Tree := (.leaf [o19x6242,o19x3498])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0192 : Tree := (.leaf [o19x6242,o19x3872])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0193 : Tree := (.split [o19x3757, o19x6285, o19x6274,
    o19x3877, o19x3469, o19x6506, o19x4204, o19x4044,
   o19x3700] q19x10f3_part_0189 q19x10f3_part_0190 q19x10f3_part_0191 q19x10f3_part_0192)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0194 : Tree := (.leaf [o19x6085,o19x3938,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0195 : Tree := (.leaf [o19x6085,o19x4204,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0196 : Tree := (.leaf [o19x3757])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0197 : Tree := (.leaf [o19x3757])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0198 : Tree := (.split
    [o19x6242,o19x6238,o19x6506,o19x3872,o19x4152] q19x10f3_part_0194 q19x10f3_part_0195
    q19x10f3_part_0196 q19x10f3_part_0197)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0199 : Tree := (.split [o19x3856, o19x6128, o19x6127,
    o19x6366, o19x3501, o19x3625, o19x6382, o19x3667,
   o19x3576, o19x4109, o19x3763, o19x3659, o19x3835, o19x3943, o19x4071, o19x6282, o19x6439,
   o19x6377, o19x6383, o19x6355, o19x6363, o19x6286, o19x6529, o19x6531] q19x10f3_part_0183
    q19x10f3_part_0188 q19x10f3_part_0193 q19x10f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0200 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0201 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0202 : Tree := (.split [o19x3621, o19x6243, o19x6112,
    o19x3828, o19x3914, o19x3566, o19x6129, o19x3663,
   o19x6246, o19x3870, o19x6113, o19x6367, o19x6108, o19x6118, o19x3752, o19x6385, o19x6393,
   o19x3836, o19x6281, o19x6394, o19x6507, o19x6375, o19x6296, o19x6257, o19x6368, o19x3844,
   o19x6530, o19x6121, o19x6395, o19x3887, o19x6396, o19x4097, o19x3865, o19x6528, o19x4101,
   o19x3822, o19x6399, o19x4102, o19x3618, o19x6369, o19x3866, o19x4123] q19x10f3_part_0178
    q19x10f3_part_0199 q19x10f3_part_0200 q19x10f3_part_0201)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0203 : Tree := (.leaf [o19x3400,
   o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0204 : Tree := (.leaf [o19x3567,o19x4103])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0205 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0206 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0207 : Tree := (.split [o19x3847, o19x6057, o19x3895]
    q19x10f3_part_0203 q19x10f3_part_0204 q19x10f3_part_0205 q19x10f3_part_0206)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0208 : Tree := (.leaf [o19x3847,o19x6057,o19x6346])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0209 : Tree := (.leaf [o19x6115,o19x4122])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0210 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0211 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0212 : Tree := (.split [o19x3528,o19x3910]
    q19x10f3_part_0208 q19x10f3_part_0209 q19x10f3_part_0210 q19x10f3_part_0211)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0213 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0214 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0215 : Tree := (.split [o19x3755,
   o19x3647, o19x3634, o19x4050, o19x6247, o19x3914, o19x3495, o19x3815, o19x3442, o19x6195,
   o19x3954, o19x6130, o19x3917, o19x3455, o19x4118, o19x4119, o19x6341, o19x6186, o19x6410,
   o19x6178, o19x4219, o19x6373] q19x10f3_part_0207 q19x10f3_part_0212 q19x10f3_part_0213
    q19x10f3_part_0214)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0216 : Tree := (.leaf [o19x3567, o19x3755])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0217 : Tree := (.leaf [o19x3567,o19x6194,o19x6375])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0218 : Tree := (.leaf [o19x3877,o19x6375,o19x6257])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0219 : Tree := (.leaf [o19x3847,o19x3755,o19x4050])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0220 : Tree := (.split [o19x3528, o19x6247, o19x3815,
    o19x3442,
   o19x4069, o19x6200] q19x10f3_part_0216 q19x10f3_part_0217 q19x10f3_part_0218 q19x10f3_part_0219)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0221 : Tree := (.leaf [o19x3602, o19x6298, o19x3499])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0222 : Tree := (.leaf [o19x6128,o19x3877,o19x3835])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0223 : Tree := (.leaf [o19x6128,o19x6298,o19x3877,o19x3835])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0224 : Tree := (.leaf [o19x3815,o19x3877,o19x3835])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0225 : Tree := (.split [o19x3528, o19x3828, o19x6366,
    o19x4069, o19x6131, o19x3870, o19x3667, o19x3642,
   o19x6375, o19x6257, o19x6378] q19x10f3_part_0221 q19x10f3_part_0222 q19x10f3_part_0223
    q19x10f3_part_0224)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0226 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0227 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0228 : Tree := (.split [o19x3621, o19x6243, o19x3914,
    o19x3495, o19x6195, o19x3650, o19x3663, o19x6246,
   o19x6130, o19x3941, o19x6108, o19x6061, o19x6357, o19x4070, o19x3844, o19x6137, o19x3725,
   o19x6363, o19x4123, o19x6364, o19x4125] q19x10f3_part_0220 q19x10f3_part_0225 q19x10f3_part_0226
    q19x10f3_part_0227)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0229 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0230 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0231 : Tree := (.split [o19x3856, o19x6206, o19x3913,
    o19x3566, o19x6068, o19x6087, o19x3612, o19x3938,
   o19x3734, o19x3853, o19x4105, o19x3836, o19x4181, o19x6083, o19x4114, o19x6404, o19x3774,
   o19x6390, o19x6374, o19x6348, o19x6397, o19x6398, o19x6405, o19x6406, o19x6193, o19x4116,
   o19x6407, o19x6391, o19x6482, o19x4117, o19x6532, o19x6408, o19x6305] q19x10f3_part_0215
    q19x10f3_part_0228 q19x10f3_part_0229 q19x10f3_part_0230)
/-- Generated certificate helper. -/
noncomputable def q19x10f3_part_0232 : Tree := (.split [] q19x10f3_part_0072
    q19x10f3_part_0157 q19x10f3_part_0202 q19x10f3_part_0231)

/-- Generated certificate tree. -/
noncomputable def q19x10f3 : Tree := q19x10f3_part_0232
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
