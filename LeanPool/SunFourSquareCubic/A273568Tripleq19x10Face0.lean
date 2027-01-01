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


/-- Subdivision tree `q19x10f0` for the tripleq19x10face0 case. -/
noncomputable def q19x10f0_part_0000 : Tree := (.leaf [o19x3739, o19x3445, o19x6244,
    o19x6472])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0001 : Tree := (.leaf [o19x6057,o19x3682,o19x6351])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0002 : Tree := (.leaf [o19x3739,o19x3445,o19x6244])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0003 : Tree := (.leaf [o19x3450,o19x3739])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0004 : Tree := (.split [o19x6071, o19x3452, o19x3489,
    o19x3455, o19x3966, o19x6471, o19x6410,
    o19x4067, o19x6420, o19x3438, o19x3440] q19x10f0_part_0000 q19x10f0_part_0001 q19x10f0_part_0002
    q19x10f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0005 : Tree := (.leaf [o19x6049,
   o19x6410, o19x3438])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0006 : Tree := (.leaf [o19x6049,o19x6410])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0007 : Tree := (.leaf [o19x6049,o19x3445,o19x3438])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0008 : Tree := (.leaf [o19x6049,o19x3462,o19x6410])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0009 : Tree := (.split [o19x6050, o19x6057, o19x6071,
    o19x3452, o19x3447, o19x4135, o19x6351] q19x10f0_part_0005 q19x10f0_part_0006 q19x10f0_part_0007
    q19x10f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0010 : Tree := (.leaf [o19x3966, o19x6471, o19x6410,
    o19x6244, o19x3987])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0011 : Tree := (.leaf [o19x6074,o19x3987])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0012 : Tree := (.leaf [o19x3461,o19x3987])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0013 : Tree := (.leaf [o19x3447,o19x6471])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0014 : Tree := (.split [o19x6071, o19x3452, o19x3489,
    o19x3682, o19x6076, o19x6473, o19x3445, o19x6078,
   o19x3438] q19x10f0_part_0010 q19x10f0_part_0011 q19x10f0_part_0012 q19x10f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0015 : Tree := (.leaf
    [o19x3450,o19x6057,o19x3462,o19x3455,o19x4119,o19x3440])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0016 : Tree := (.split [o19x6044, o19x3400, o19x6161,
    o19x6063, o19x6045, o19x3404, o19x6086, o19x6046, o19x3405, o19x3406, o19x3407, o19x6047,
    o19x3408, o19x3411, o19x3412, o19x3413, o19x6328, o19x4118, o19x4127, o19x3520, o19x6358,
    o19x6469, o19x3424, o19x6048, o19x3427, o19x3526, o19x6066, o19x6470, o19x3430, o19x3737,
    o19x6313] q19x10f0_part_0004 q19x10f0_part_0009 q19x10f0_part_0014 q19x10f0_part_0015)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0017 : Tree := (.leaf [o19x6045, o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0018 : Tree := (.leaf [o19x3499,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0019 : Tree := (.leaf [o19x3499,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0020 : Tree := (.leaf [o19x6045,o19x3462,o19x3499])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0021 : Tree := (.split [o19x6044, o19x6161,
   o19x6063, o19x6057, o19x3406, o19x3452, o19x3447, o19x4118, o19x4119, o19x3492, o19x6048,
   o19x6313] q19x10f0_part_0017 q19x10f0_part_0018 q19x10f0_part_0019 q19x10f0_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0022 : Tree := (.leaf [o19x3404, o19x3447, o19x4118,
   o19x4119, o19x6149, o19x6048, o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0023 : Tree := (.leaf
    [o19x6098,o19x6141,o19x6448,o19x3509,o19x3510,o19x6069,o19x6062,o19x4090])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0024 : Tree := (.leaf
    [o19x6098,o19x6141,o19x6475,o19x3509,o19x3510,o19x6149,o19x6048,o19x6069,o19x4090])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0025 : Tree := (.leaf
    [o19x6199,o19x3455,o19x3447,o19x4118,o19x4119,o19x6149,o19x6069,o19x6062])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0026 : Tree := (.split [o19x6057, o19x6099, o19x3452,
    o19x6059, o19x3576, o19x3499, o19x3580, o19x6143,
   o19x3506, o19x3492, o19x3422, o19x6351, o19x3559] q19x10f0_part_0022 q19x10f0_part_0023
    q19x10f0_part_0024 q19x10f0_part_0025)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0027 : Tree := (.leaf [o19x6044, o19x6161, o19x3406,
    o19x3506, o19x6351, o19x3657, o19x6313])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0028 : Tree := (.leaf
    [o19x6141,o19x3509,o19x3506,o19x3510,o19x3422,o19x6351,o19x3559])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0029 : Tree := (.leaf
    [o19x6044,o19x6161,o19x6141,o19x3445,o19x6313])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0030 : Tree := (.leaf
    [o19x6067,o19x3406,o19x4118,o19x4119,o19x3506,o19x3422,o19x3559,o19x6313])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0031 : Tree := (.split [o19x6063, o19x3404, o19x6099,
    o19x3452, o19x3489, o19x6072, o19x6065, o19x3499,
   o19x3580, o19x6143, o19x3539, o19x6475, o19x6149, o19x6048, o19x6069, o19x4090, o19x3430]
    q19x10f0_part_0027 q19x10f0_part_0028 q19x10f0_part_0029 q19x10f0_part_0030)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0032 : Tree := (.leaf [o19x6045, o19x6067, o19x3406,
    o19x6143])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0033 : Tree := (.leaf [o19x6143,o19x6069])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0034 : Tree := (.leaf [o19x6067,o19x3406,o19x3452,o19x6143])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0035 : Tree := (.leaf [o19x6045])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0036 : Tree := (.split [o19x6057, o19x3404, o19x6199,
    o19x3462, o19x3455, o19x3447, o19x6059, o19x6065,
   o19x3412, o19x6061, o19x4118, o19x4119, o19x3499, o19x3580, o19x3581, o19x3492, o19x6149,
   o19x3559, o19x6062] q19x10f0_part_0032 q19x10f0_part_0033 q19x10f0_part_0034 q19x10f0_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0037 : Tree := (.split [o19x6050, o19x6051, o19x6049,
    o19x6052, o19x6086, o19x6053, o19x3679, o19x3405,
   o19x6100, o19x3407, o19x6054, o19x6105, o19x6327, o19x6055, o19x3413, o19x3475, o19x3682,
   o19x3456, o19x3476, o19x6434, o19x6474, o19x3485, o19x3458] q19x10f0_part_0021 q19x10f0_part_0026
    q19x10f0_part_0031 q19x10f0_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0039 : Tree := (.leaf [o19x6050])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0040 : Tree := (.leaf [o19x6142])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0041 : Tree := (.leaf [o19x6469,o19x6470])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0042 : Tree := (.split [o19x3400, o19x3461,
   o19x6086, o19x3520, o19x3445, o19x3657, o19x3438, o19x6474, o19x3737] q19x10f0_part_0038
    q19x10f0_part_0039 q19x10f0_part_0040 q19x10f0_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0043 : Tree := (.leaf [o19x3400, o19x3461, o19x6050,
    o19x6086])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0044 : Tree := (.leaf [o19x3545,o19x6141])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0045 : Tree := (.leaf [o19x3400,o19x3545,o19x3461,o19x6141])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0046 : Tree := (.leaf [o19x6050,o19x6049,o19x6272,o19x6086])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0047 : Tree := (.split [o19x6052, o19x6053, o19x6142,
    o19x3499, o19x3445, o19x3657, o19x6476, o19x4090,
   o19x6474] q19x10f0_part_0043 q19x10f0_part_0044 q19x10f0_part_0045 q19x10f0_part_0046)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0048 : Tree := (.leaf [o19x3550])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0049 : Tree := (.leaf [o19x3545,o19x6141])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0050 : Tree := (.leaf [o19x3545,o19x6141])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0052 : Tree := (.split [o19x3400, o19x3461, o19x6052,
    o19x6053, o19x6142, o19x3445, o19x3657, o19x3542] q19x10f0_part_0048 q19x10f0_part_0049
    q19x10f0_part_0050 q19x10f0_part_0051)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0053 : Tree := (.leaf [o19x3400, o19x4118, o19x3445,
   o19x3438, o19x6470])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0054 : Tree := (.leaf
    [o19x6049,o19x6272,o19x6053,o19x4118,o19x3499,o19x3445,o19x6351,o19x4090,o19x6470])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0055 : Tree := (.leaf
    [o19x3400,o19x6053,o19x3445,o19x3657,o19x4090])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0056 : Tree := (.leaf
    [o19x6049,o19x6272,o19x6045,o19x3447,o19x4118,o19x6351,o19x6470])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0057 : Tree := (.split [o19x6050, o19x6052, o19x6086,
    o19x3412, o19x6474] q19x10f0_part_0053 q19x10f0_part_0054 q19x10f0_part_0055 q19x10f0_part_0056)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0058 : Tree := (.split [o19x6044, o19x6161, o19x6063,
    o19x3404, o19x3679, o19x6046, o19x3405, o19x6071,
   o19x3406, o19x3452, o19x3489, o19x3407, o19x3494, o19x3411, o19x6055, o19x6065, o19x3413,
   o19x4145, o19x6433, o19x4127, o19x6074, o19x3682, o19x3456, o19x4014, o19x6076, o19x6048,
   o19x6069, o19x6078, o19x3430, o19x3987, o19x3541, o19x6313] q19x10f0_part_0042 q19x10f0_part_0047
    q19x10f0_part_0052 q19x10f0_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0059 : Tree := (.leaf [o19x6044, o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0060 : Tree := (.leaf [o19x6044, o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0061 : Tree := (.leaf [o19x6052,o19x6053,o19x3499])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0062 : Tree := (.leaf [o19x6052,o19x6053,o19x3499])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0063 : Tree := (.leaf [o19x3450,o19x6052,o19x3923])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0064 : Tree := (.split [o19x3563, o19x3406, o19x3501,
    o19x3529, o19x3411, o19x3580, o19x6437, o19x6434,
   o19x6062] q19x10f0_part_0060 q19x10f0_part_0061 q19x10f0_part_0062 q19x10f0_part_0063)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0065 : Tree := (.leaf [o19x3452,
   o19x6410])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0066 : Tree := (.leaf [o19x3452])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0067 : Tree := (.leaf [o19x3452,o19x6410])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0068 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0069 : Tree := (.split [o19x6044, o19x6161, o19x6071,
    o19x3406, o19x3411, o19x3425, o19x6434] q19x10f0_part_0065 q19x10f0_part_0066 q19x10f0_part_0067
    q19x10f0_part_0068)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0070 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0071 : Tree := (.leaf [o19x6437,o19x3509])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0072 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0073 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0074 : Tree := (.split [o19x3450,o19x3561,o19x3529]
    q19x10f0_part_0070 q19x10f0_part_0071 q19x10f0_part_0072 q19x10f0_part_0073)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0075 : Tree := (.split [o19x6050, o19x6051, o19x6049,
    o19x6045, o19x6057, o19x3404, o19x6086, o19x3405,
   o19x3462, o19x6079, o19x3407, o19x6047, o19x3408, o19x3455, o19x3447, o19x6059, o19x6055,
   o19x3556, o19x3413, o19x3475, o19x4118, o19x3682, o19x4119, o19x3492, o19x6149, o19x3422,
   o19x3559, o19x3427, o19x6066, o19x3737] q19x10f0_part_0059 q19x10f0_part_0064 q19x10f0_part_0069
    q19x10f0_part_0074)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0076 : Tree := (.split [o19x3362, o19x6020, o19x3721,
    o19x6119, o19x6021, o19x6022, o19x3369,
    o19x6152, o19x6023, o19x3371, o19x6024, o19x3574, o19x6466, o19x6025, o19x6026, o19x3372,
    o19x3373, o19x3374, o19x6027, o19x6028, o19x6467, o19x6029, o19x6030, o19x3376, o19x3377,
    o19x6183, o19x3380, o19x3733, o19x6146, o19x3382, o19x6031, o19x3383, o19x6032, o19x6033,
    o19x3386, o19x6034, o19x6035, o19x6036, o19x6037, o19x3388, o19x3390, o19x6468, o19x6040,
    o19x3395, o19x6042, o19x3396, o19x3397, o19x6043] q19x10f0_part_0016 q19x10f0_part_0037
    q19x10f0_part_0058 q19x10f0_part_0075)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0077 : Tree := (.leaf [o19x6059, o19x6061, o19x3510,
    o19x3485])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0078 : Tree := (.leaf
    [o19x6106,o19x6059,o19x6108,o19x3841,o19x6061,o19x6194,o19x6477,o19x3617,o19x3618])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0079 : Tree := (.leaf [o19x3545,o19x3510,o19x6149,o19x3618])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0080 : Tree := (.leaf [o19x3621,o19x3841,o19x6194])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0081 : Tree := (.split [o19x3602, o19x3495, o19x3405,
    o19x6119, o19x3489, o19x3407, o19x6152, o19x6055, o19x3682,
   o19x6040, o19x3395, o19x6346] q19x10f0_part_0077 q19x10f0_part_0078 q19x10f0_part_0079
    q19x10f0_part_0080)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0082 : Tree := (.leaf [o19x6119, o19x6152, o19x6055,
    o19x3644, o19x3682])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0083 : Tree := (.leaf
    [o19x3647,o19x3634,o19x3635,o19x3636,o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0084 : Tree := (.leaf [o19x3647,o19x6055,o19x3682,o19x3636])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0085 : Tree := (.leaf
    [o19x3621,o19x3663,o19x6152,o19x6055,o19x3644])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0086 : Tree := (.split [o19x3602, o19x6106, o19x3649,
    o19x3666, o19x6108, o19x3652, o19x6061, o19x6194,
   o19x3642, o19x4229, o19x6477, o19x3617, o19x3388, o19x3631, o19x3618, o19x3541]
    q19x10f0_part_0082 q19x10f0_part_0083 q19x10f0_part_0084 q19x10f0_part_0085)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0087 : Tree := (.leaf [o19x3602, o19x3495,
   o19x6119, o19x3639, o19x6040])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0088 : Tree := (.leaf
    [o19x3602,o19x3670,o19x3639,o19x3667,o19x6194,o19x3642,o19x6477,o19x3631])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0089 : Tree := (.leaf
    [o19x3670,o19x3639,o19x3667,o19x3642,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0090 : Tree := (.leaf
    [o19x3602,o19x6119,o19x6194,o19x3642,o19x6477])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0091 : Tree := (.split [o19x3545, o19x6106, o19x3405,
    o19x6107, o19x6165, o19x6108, o19x6055, o19x3682,
   o19x6116, o19x3510, o19x6427, o19x3617, o19x3618, o19x3541] q19x10f0_part_0087 q19x10f0_part_0088
    q19x10f0_part_0089 q19x10f0_part_0090)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0092 : Tree := (.leaf [o19x6057, o19x3663, o19x6059])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0093 : Tree := (.leaf
    [o19x6106,o19x3663,o19x4183,o19x6121,o19x3617,o19x3618,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0094 : Tree := (.leaf
    [o19x3495,o19x6106,o19x3617,o19x3618,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0095 : Tree := (.leaf [o19x6057,o19x3663,o19x6059,o19x6121])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0096 : Tree := (.split [o19x3621, o19x3602, o19x3407,
    o19x6152, o19x6055, o19x3841, o19x6111, o19x6061,
   o19x3644, o19x6194, o19x3682] q19x10f0_part_0092 q19x10f0_part_0093 q19x10f0_part_0094
    q19x10f0_part_0095)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0097 : Tree := (.split [o19x3362, o19x6049,
   o19x6020, o19x6098, o19x6052, o19x3679, o19x6099, o19x6100, o19x6054, o19x3536, o19x6101,
   o19x3413, o19x3456, o19x3499, o19x3683, o19x6365, o19x3383, o19x6033, o19x3559, o19x3482,
   o19x3599, o19x6474, o19x3601, o19x6138, o19x6103, o19x6104, o19x6169, o19x3978]
    q19x10f0_part_0081 q19x10f0_part_0086 q19x10f0_part_0091 q19x10f0_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0098 : Tree := (.leaf [o19x3679, o19x6026,
   o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0100 : Tree := (.leaf [o19x3670,o19x3639,o19x6026])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0101 : Tree := (.leaf [o19x3621,o19x3679,o19x3663,o19x3534])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0102 : Tree := (.split [o19x6049, o19x3602,
   o19x6100, o19x6071, o19x6054, o19x6130, o19x3413, o19x6061, o19x4206, o19x3957, o19x6365,
   o19x6033, o19x6376, o19x6138, o19x6103, o19x3978, o19x3541] q19x10f0_part_0098 q19x10f0_part_0099
    q19x10f0_part_0100 q19x10f0_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0103 : Tree := (.leaf [o19x3602, o19x3670, o19x6138,
    o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0104 : Tree := (.leaf [o19x6264,o19x3602,o19x3670,o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0105 : Tree := (.leaf [o19x6264,o19x3670,o19x6026])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0106 : Tree := (.leaf [o19x3621,o19x3602,o19x3663,o19x6138])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0107 : Tree := (.split [o19x6049, o19x6128, o19x6130,
    o19x6061, o19x4206, o19x6361, o19x6365, o19x6376,
   o19x3541] q19x10f0_part_0103 q19x10f0_part_0104 q19x10f0_part_0105 q19x10f0_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0108 : Tree := (.leaf [o19x3413, o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0109 : Tree := (.leaf [o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0110 : Tree := (.leaf [o19x3413,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0111 : Tree := (.leaf [o19x3602,o19x3413,o19x6061])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0112 : Tree := (.split [o19x6264, o19x3670, o19x3639,
    o19x3620, o19x6026, o19x4206, o19x3957, o19x6361,
   o19x6376, o19x6478, o19x3668, o19x3541] q19x10f0_part_0108 q19x10f0_part_0109 q19x10f0_part_0110
    q19x10f0_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0113 : Tree := (.leaf [o19x3679, o19x6054, o19x6152,
    o19x3413, o19x3644, o19x6103, o19x3978])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0114 : Tree := (.leaf [o19x3679,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0115 : Tree := (.leaf [o19x3413,o19x3644,o19x6103,o19x6169])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0116 : Tree := (.leaf
    [o19x3679,o19x6152,o19x3413,o19x3644,o19x6169])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0117 : Tree := (.split [o19x3621, o19x3602, o19x3663,
    o19x6130, o19x6061, o19x4206, o19x6376, o19x6138] q19x10f0_part_0113 q19x10f0_part_0114
    q19x10f0_part_0115 q19x10f0_part_0116)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0118 : Tree := (.split [o19x3647, o19x3634, o19x6020,
    o19x6112, o19x6098, o19x3635, o19x6106, o19x3650,
   o19x3666, o19x6113, o19x6023, o19x6108, o19x3667, o19x4109, o19x3652, o19x6118, o19x3653,
   o19x6122, o19x6194, o19x3642, o19x3499, o19x6135, o19x6439, o19x6437, o19x3969, o19x3598,
   o19x3617, o19x6115, o19x6038, o19x3482, o19x4122, o19x3600, o19x3631, o19x3636, o19x3601,
   o19x6125, o19x6110, o19x3618, o19x6104, o19x6435, o19x6180] q19x10f0_part_0102 q19x10f0_part_0107
    q19x10f0_part_0112 q19x10f0_part_0117)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0119 : Tree := (.leaf [o19x6055, o19x6385,
   o19x6033, o19x3445])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0120 : Tree := (.leaf
    [o19x3647,o19x3635,o19x6385,o19x6194,o19x6477,o19x3631])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0121 : Tree := (.leaf
    [o19x3635,o19x6079,o19x6055,o19x6385,o19x3445,o19x3631,o19x6134])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0122 : Tree := (.leaf
    [o19x3647,o19x3635,o19x6194,o19x6033,o19x6477,o19x3631])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0123 : Tree := (.split [o19x3545, o19x6052, o19x3679,
    o19x3670,
   o19x3682, o19x6116, o19x6365, o19x3643, o19x6474, o19x6169] q19x10f0_part_0119 q19x10f0_part_0120
    q19x10f0_part_0121 q19x10f0_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0124 : Tree := (.leaf [o19x3545, o19x3682])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0125 : Tree := (.leaf [o19x3650,o19x6376,o19x6479])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0126 : Tree := (.leaf [o19x3545,o19x3682])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0127 : Tree := (.leaf [o19x4122,o19x6376,o19x6479,o19x3978])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0128 : Tree := (.split [o19x3647, o19x6264, o19x3634,
    o19x3635, o19x6126, o19x4023, o19x3670, o19x6132,
   o19x4109, o19x3653, o19x6194, o19x6361, o19x6477, o19x3598, o19x3643, o19x3600, o19x3631,
   o19x3601, o19x6435, o19x6180] q19x10f0_part_0124 q19x10f0_part_0125 q19x10f0_part_0126
    q19x10f0_part_0127)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0129 : Tree := (.leaf [o19x6079, o19x6116, o19x6474,
    o19x6040])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0130 : Tree := (.leaf
    [o19x4041,o19x6264,o19x6194,o19x6477,o19x6040,o19x6435])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0131 : Tree := (.leaf
    [o19x4041,o19x6264,o19x6079,o19x6040,o19x6435])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0132 : Tree := (.leaf
    [o19x6264,o19x6194,o19x6477,o19x6474,o19x6435])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0133 : Tree := (.split [o19x3545, o19x6052, o19x3679,
    o19x3635, o19x6113, o19x3670, o19x6385, o19x3682,
   o19x3445, o19x3643, o19x3631, o19x6134] q19x10f0_part_0129 q19x10f0_part_0130 q19x10f0_part_0131
    q19x10f0_part_0132)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0134 : Tree := (.leaf [o19x3545, o19x3670])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0135 : Tree := (.leaf
    [o19x6126,o19x3650,o19x3670,o19x4109,o19x6122,o19x6376,o19x6435])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0136 : Tree := (.leaf [o19x3545,o19x3670,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0137 : Tree := (.leaf
    [o19x3602,o19x3679,o19x6126,o19x3650,o19x3670,o19x4109,o19x6122,o19x6061])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0138 : Tree := (.split [o19x3647, o19x6049, o19x3634,
    o19x6052, o19x3635, o19x6113, o19x6132, o19x6194,
   o19x3969, o19x6365, o19x6033, o19x6477, o19x4122, o19x3631, o19x3636, o19x6474, o19x3601,
   o19x3978, o19x6180] q19x10f0_part_0134 q19x10f0_part_0135 q19x10f0_part_0136 q19x10f0_part_0137)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0139 : Tree := (.split [o19x6020, o19x6098, o19x6099,
    o19x6106, o19x3405, o19x6100, o19x6071, o19x3649,
   o19x3666, o19x6107, o19x6023, o19x3639, o19x3536, o19x3620, o19x6101, o19x3472, o19x6108,
   o19x3667, o19x3652, o19x3413, o19x6026, o19x3642, o19x3499, o19x4071, o19x4206, o19x6439,
   o19x6437, o19x3957, o19x3683, o19x3383, o19x6037, o19x3617, o19x6038, o19x3599, o19x3618,
   o19x3668, o19x6117, o19x6104, o19x3541] q19x10f0_part_0123 q19x10f0_part_0128 q19x10f0_part_0133
    q19x10f0_part_0138)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0140 : Tree := (.leaf [o19x6052, o19x3495, o19x6140,
   o19x6026])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0141 : Tree := (.leaf [o19x3653,o19x3617,o19x3618])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0142 : Tree := (.leaf [o19x6052,o19x3617,o19x3618])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0143 : Tree := (.leaf [o19x3495,o19x6140])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0144 : Tree := (.split [o19x6020,
   o19x6129, o19x3407, o19x6131, o19x6121, o19x6103] q19x10f0_part_0140 q19x10f0_part_0141
    q19x10f0_part_0142 q19x10f0_part_0143)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0145 : Tree := (.leaf [o19x3617, o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0146 : Tree := (.leaf [o19x4109,o19x4206,o19x3617,o19x6435])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0147 : Tree := (.leaf [o19x4109,o19x3617,o19x6103,o19x6435])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0148 : Tree := (.leaf [o19x4206])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0149 : Tree := (.split [o19x6127, o19x3650, o19x6131,
    o19x6070, o19x6101, o19x3667, o19x3653, o19x6376,
   o19x3618, o19x6481] q19x10f0_part_0145 q19x10f0_part_0146 q19x10f0_part_0147 q19x10f0_part_0148)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0150 : Tree := (.leaf [o19x6052, o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0151 : Tree := (.leaf [o19x6052,o19x4109,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0152 : Tree := (.leaf [o19x6052,o19x4109,o19x4206,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0153 : Tree := (.leaf [o19x6052,o19x6376])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0154 : Tree := (.split [o19x6020, o19x3635, o19x3650,
    o19x3653, o19x3499, o19x3617, o19x3636, o19x3618,
   o19x6103, o19x6104] q19x10f0_part_0150 q19x10f0_part_0151 q19x10f0_part_0152 q19x10f0_part_0153)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0155 : Tree := (.leaf [o19x6140, o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0156 : Tree := (.leaf [o19x6127,o19x6376,o19x3618])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0157 : Tree := (.leaf
    [o19x6020,o19x3407,o19x6376,o19x3618,o19x6103])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0158 : Tree := (.leaf
    [o19x6127,o19x6140,o19x4105,o19x3618,o19x3394])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0159 : Tree := (.split [o19x3650, o19x6131, o19x6139,
    o19x6070, o19x3667, o19x3653, o19x6121, o19x6482] q19x10f0_part_0155 q19x10f0_part_0156
    q19x10f0_part_0157 q19x10f0_part_0158)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0160 : Tree := (.split [o19x3621, o19x3602, o19x3679,
    o19x6106, o19x3649, o19x6054, o19x3663, o19x6130,
   o19x3666, o19x6152, o19x3536, o19x3472, o19x3613, o19x3841, o19x6111, o19x3413, o19x6122,
   o19x6061, o19x3644, o19x6194, o19x3642, o19x4183, o19x4229, o19x6480, o19x6477, o19x6405,
   o19x6115, o19x6137, o19x3482, o19x3601, o19x6138, o19x6169, o19x3978] q19x10f0_part_0144
    q19x10f0_part_0149 q19x10f0_part_0154 q19x10f0_part_0159)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0161 : Tree := (.split [o19x3567, o19x6084, o19x6086,
    o19x6053, o19x3563, o19x3570, o19x6087, o19x3572,
   o19x6141, o19x3471, o19x3574, o19x3575, o19x3576, o19x6056, o19x6029, o19x6089, o19x3581,
   o19x3509, o19x6090, o19x3583, o19x6091, o19x3585, o19x3524, o19x6069, o19x6093, o19x3589,
   o19x3591, o19x3593, o19x6096, o19x6097, o19x3396, o19x6438] q19x10f0_part_0097 q19x10f0_part_0118
    q19x10f0_part_0139 q19x10f0_part_0160)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0162 : Tree := (.leaf [o19x3400, o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0163 : Tree := (.leaf [o19x3567,o19x6101,o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0164 : Tree := (.leaf [o19x3400,o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0165 : Tree := (.leaf [o19x3400,o19x3567,o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0166 : Tree := (.split [o19x6044, o19x3461, o19x6021,
    o19x6030, o19x6164, o19x6308,
   o19x6468, o19x3430, o19x6312] q19x10f0_part_0162 q19x10f0_part_0163 q19x10f0_part_0164
    q19x10f0_part_0165)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0167 : Tree := (.leaf [o19x6044, o19x3461, o19x6474])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0168 : Tree := (.leaf [o19x3666,o19x3670,o19x3617,o19x6474])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0169 : Tree := (.leaf [o19x6044,o19x3461,o19x3666,o19x3670])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0170 : Tree := (.leaf [o19x3721,o19x3670,o19x6474])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0171 : Tree := (.split [o19x3567, o19x3694, o19x6086,
    o19x6100, o19x6107, o19x6101, o19x3499, o19x3703,
   o19x6308, o19x3692] q19x10f0_part_0167 q19x10f0_part_0168 q19x10f0_part_0169 q19x10f0_part_0170)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0172 : Tree := (.leaf [o19x3714])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0173 : Tree := (.leaf [o19x3714,o19x3670])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0174 : Tree := (.leaf [o19x3714,o19x3670])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0175 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0176 : Tree := (.split [o19x6044, o19x3461, o19x6101,
    o19x6164, o19x6308, o19x3692, o19x3693, o19x6468,
   o19x6312, o19x6167] q19x10f0_part_0172 q19x10f0_part_0173 q19x10f0_part_0174 q19x10f0_part_0175)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0177 : Tree := (.leaf [o19x6308, o19x3430])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0178 : Tree := (.leaf [o19x6086,o19x6308,o19x3692,o19x6484])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0179 : Tree := (.leaf [o19x6308,o19x3692,o19x3430])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0180 : Tree := (.leaf [o19x3430])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0181 : Tree := (.split [o19x6044, o19x3461, o19x3567,
    o19x3469, o19x6101, o19x6024, o19x6030, o19x6474] q19x10f0_part_0177 q19x10f0_part_0178
    q19x10f0_part_0179 q19x10f0_part_0180)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0182 : Tree := (.split [o19x3545, o19x3983, o19x6020,
    o19x6063, o19x6151, o19x3404,
   o19x6053, o19x6099, o19x6119, o19x3452, o19x3489, o19x3407, o19x3410, o19x6152, o19x3639,
   o19x3687, o19x6055, o19x3538, o19x6056, o19x4127, o19x6154, o19x3539, o19x6155, o19x3380,
   o19x6475, o19x6076, o19x6034, o19x3445, o19x6158, o19x3427, o19x3749, o19x6078, o19x6040,
   o19x6159, o19x6134] q19x10f0_part_0166 q19x10f0_part_0171 q19x10f0_part_0176 q19x10f0_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0183 : Tree := (.leaf [o19x3694, o19x6152, o19x3371,
    o19x3667, o19x6155, o19x6475, o19x3703, o19x6308])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0184 : Tree := (.leaf
    [o19x6084,o19x3694,o19x6108,o19x6090,o19x3585])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0185 : Tree := (.leaf
    [o19x3694,o19x6152,o19x3667,o19x6155,o19x3703,o19x6308])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0186 : Tree := (.leaf
    [o19x6084,o19x3694,o19x6152,o19x3371,o19x3667,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0187 : Tree := (.split [o19x6063, o19x6151, o19x3452,
    o19x3489, o19x3410,
   o19x3687, o19x6055, o19x6427, o19x3631, o19x3427, o19x6474, o19x6159, o19x6134]
    q19x10f0_part_0183 q19x10f0_part_0184 q19x10f0_part_0185 q19x10f0_part_0186)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0188 : Tree := (.leaf [o19x6151, o19x3452, o19x6055,
    o19x6474])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0189 : Tree := (.leaf [o19x4041,o19x6264,o19x6151,o19x6435])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0190 : Tree := (.leaf [o19x4041,o19x6151,o19x3452,o19x3705])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0191 : Tree := (.leaf [o19x3635,o19x6474])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0192 : Tree := (.split [o19x6084, o19x6113, o19x6108,
    o19x3642, o19x6090, o19x3585, o19x4059, o19x3631,
   o19x3591, o19x3618, o19x6097, o19x6134] q19x10f0_part_0188 q19x10f0_part_0189 q19x10f0_part_0190
    q19x10f0_part_0191)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0193 : Tree := (.leaf [o19x3694, o19x6152, o19x6155,
   o19x3703, o19x6308])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0194 : Tree := (.leaf [o19x4041,o19x6252,o19x6308,o19x6097])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0195 : Tree := (.leaf
    [o19x6168,o19x3694,o19x6252,o19x6155,o19x4111])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0196 : Tree := (.leaf [o19x3694,o19x6252])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0197 : Tree := (.split [o19x6084, o19x6063, o19x6151,
    o19x3452, o19x6055, o19x3667, o19x6090, o19x4059,
   o19x6158, o19x3631, o19x3618, o19x3705, o19x6134] q19x10f0_part_0193 q19x10f0_part_0194
    q19x10f0_part_0195 q19x10f0_part_0196)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0198 : Tree := (.leaf [o19x3452, o19x4059, o19x6427,
    o19x3631, o19x6134])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0199 : Tree := (.leaf [o19x3642,o19x3631,o19x6134])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0200 : Tree := (.leaf
    [o19x6151,o19x3452,o19x4059,o19x3631,o19x6134])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0201 : Tree := (.leaf [o19x3452,o19x6439,o19x6427])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0202 : Tree := (.split [o19x6084, o19x6108, o19x6055,
    o19x6090, o19x3585, o19x3591, o19x6474, o19x3618,
   o19x6169, o19x6097] q19x10f0_part_0198 q19x10f0_part_0199 q19x10f0_part_0200 q19x10f0_part_0201)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0203 : Tree := (.split [o19x3545, o19x3567, o19x6020,
    o19x6086, o19x6053, o19x6099, o19x6106, o19x6100,
   o19x6079, o19x3666, o19x3670, o19x6107, o19x3639, o19x6165, o19x6101, o19x3471, o19x3372,
   o19x6029, o19x3499, o19x3680, o19x4010, o19x3445, o19x3617, o19x3643, o19x6172, o19x6040,
   o19x6041, o19x3396, o19x3700] q19x10f0_part_0187 q19x10f0_part_0192 q19x10f0_part_0197
    q19x10f0_part_0202)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0204 : Tree := (.leaf [o19x6044, o19x6168, o19x6312])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0205 : Tree := (.leaf
    [o19x6168,o19x3567,o19x6252,o19x6086,o19x6106])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0206 : Tree := (.leaf [o19x6044,o19x6168,o19x6252])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0207 : Tree := (.leaf [o19x6044,o19x6168,o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0208 : Tree := (.split [o19x3461,
   o19x3641, o19x3404, o19x3714, o19x3407] q19x10f0_part_0204 q19x10f0_part_0205 q19x10f0_part_0206
    q19x10f0_part_0207)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0209 : Tree := (.leaf [o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0210 : Tree := (.leaf [o19x4111,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0211 : Tree := (.leaf [o19x4111,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0212 : Tree := (.leaf [o19x3667,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0213 : Tree := (.split
    [o19x6168,o19x3567,o19x6252,o19x6020,o19x6086,o19x6106,o19x3705] q19x10f0_part_0209
    q19x10f0_part_0210 q19x10f0_part_0211 q19x10f0_part_0212)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0214 : Tree := (.leaf
    [o19x6168,o19x3461,o19x6252,o19x6020,o19x6086,o19x6106,o19x4111])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0215 : Tree := (.leaf [o19x3461, o19x3404])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0216 : Tree := (.leaf [o19x6252,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0217 : Tree := (.leaf [o19x6168,o19x3461,o19x6252])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0218 : Tree := (.leaf [o19x3714,o19x6474,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0219 : Tree := (.split [o19x3567, o19x6020, o19x6086,
    o19x6106, o19x3499, o19x6337, o19x6475, o19x3617] q19x10f0_part_0215 q19x10f0_part_0216
    q19x10f0_part_0217 q19x10f0_part_0218)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0220 : Tree := (.split [o19x3545, o19x3983, o19x3694,
    o19x6063, o19x6151, o19x6099, o19x6100, o19x3452,
   o19x3489, o19x3572, o19x3666, o19x3410, o19x3670, o19x6107, o19x6152, o19x6379, o19x3639,
   o19x6101, o19x3687, o19x3695, o19x6055, o19x3538, o19x3372, o19x6170, o19x3539, o19x6155,
   o19x3583, o19x6164, o19x3703, o19x6156, o19x6034, o19x3445, o19x6308, o19x3693, o19x3749,
   o19x6078, o19x6040, o19x6323, o19x6159, o19x6041, o19x4012, o19x6134] q19x10f0_part_0208
    q19x10f0_part_0213 q19x10f0_part_0214 q19x10f0_part_0219)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0221 : Tree := (.leaf [o19x3404, o19x3376])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0222 : Tree := (.leaf [o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0223 : Tree := (.leaf [o19x3404,o19x6155,o19x3703,o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0224 : Tree := (.leaf [o19x3404,o19x3376,o19x6351])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0225 : Tree := (.split [o19x3545, o19x3721, o19x6063,
    o19x6064, o19x3369, o19x6152, o19x3687, o19x6024, o19x6030,
   o19x3539, o19x3380, o19x6475, o19x6033, o19x3445] q19x10f0_part_0221 q19x10f0_part_0222
    q19x10f0_part_0223 q19x10f0_part_0224)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0226 : Tree := (.leaf [o19x6064, o19x3410, o19x3670,
    o19x6152, o19x3688,
   o19x3445, o19x6134])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0227 : Tree := (.leaf
    [o19x6084,o19x3649,o19x3670,o19x6108,o19x6090,o19x3445,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0228 : Tree := (.leaf
    [o19x6084,o19x6079,o19x3670,o19x3667,o19x6090,o19x4059,o19x3445,o19x3591,o19x6134])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0229 : Tree := (.leaf
    [o19x6084,o19x3572,o19x3670,o19x6090,o19x3591])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0230 : Tree := (.split [o19x3545, o19x6106, o19x6107,
    o19x3639, o19x6165, o19x3604, o19x6033, o19x3617,
   o19x6169, o19x6097, o19x6438] q19x10f0_part_0226 q19x10f0_part_0227 q19x10f0_part_0228
    q19x10f0_part_0229)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0231 : Tree := (.leaf [o19x3694, o19x6151, o19x6155,
    o19x3380, o19x6475])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0232 : Tree := (.leaf
    [o19x6151,o19x6106,o19x3667,o19x3617,o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0233 : Tree := (.leaf
    [o19x3694,o19x6151,o19x6106,o19x6155,o19x6475,o19x3617])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0234 : Tree := (.leaf
    [o19x6475,o19x6033,o19x3617,o19x6169,o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0235 : Tree := (.split [o19x3545, o19x6063, o19x6064,
    o19x3410, o19x3670, o19x6107, o19x6152, o19x3639,
   o19x6165, o19x3687, o19x3688, o19x3539, o19x3703, o19x3445, o19x6158, o19x3427, o19x6159,
   o19x6134] q19x10f0_part_0231 q19x10f0_part_0232 q19x10f0_part_0233 q19x10f0_part_0234)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0236 : Tree := (.leaf [o19x3545, o19x3721, o19x3369,
    o19x6152, o19x6030, o19x3376, o19x3539, o19x3380, o19x6475,
   o19x3506, o19x3559])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0237 : Tree := (.leaf
    [o19x3545,o19x6084,o19x6165,o19x3539,o19x6090,o19x3506,o19x3559,o19x3591,o19x6097])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0238 : Tree := (.leaf [o19x3545, o19x6064, o19x3410,
    o19x6152, o19x3639, o19x6165, o19x6030, o19x3688,
   o19x3539, o19x3380, o19x3445, o19x6158])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0239 : Tree := (.leaf [o19x3721, o19x6152, o19x6059,
    o19x6030, o19x3376, o19x6448, o19x3380, o19x3506,
   o19x6091, o19x3422, o19x3559, o19x3485])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0240 : Tree := (.split [o19x6049, o19x6024, o19x6033,
    o19x6351, o19x3482, o19x6096, o19x6346, o19x6169] q19x10f0_part_0236 q19x10f0_part_0237
    q19x10f0_part_0238 q19x10f0_part_0239)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0241 : Tree := (.split [o19x3567, o19x6020, o19x6086,
    o19x6053, o19x6099, o19x6100, o19x6119, o19x3452,
   o19x3489, o19x3407, o19x6105, o19x6101, o19x3371, o19x6055, o19x3576, o19x3413, o19x6056,
   o19x3499, o19x3580, o19x6484, o19x6427, o19x6474, o19x6040, o19x3458, o19x3593]
    q19x10f0_part_0225 q19x10f0_part_0230 q19x10f0_part_0235 q19x10f0_part_0240)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0242 : Tree := (.split [o19x3362, o19x6098, o19x6052,
    o19x3679, o19x3405, o19x6054, o19x6141, o19x3536,
   o19x3575, o19x3508, o19x6026, o19x4145, o19x6074, o19x6028, o19x6142, o19x3682, o19x3456,
   o19x6143, o19x6116, o19x3509, o19x3733, o19x6144, o19x6146, o19x6147, o19x6148, o19x3683,
   o19x3510, o19x6031, o19x3383, o19x6149, o19x3524, o19x6187, o19x3587, o19x6048, o19x3388,
   o19x6069, o19x6093, o19x6060, o19x3599, o19x4090, o19x6483, o19x3668, o19x3395, o19x6104,
   o19x3987, o19x3541] q19x10f0_part_0182 q19x10f0_part_0203 q19x10f0_part_0220 q19x10f0_part_0241)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0243 : Tree := (.leaf [o19x3450, o19x6051, o19x6022])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0244 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0245 : Tree := (.leaf [o19x6084])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0246 : Tree := (.leaf [o19x3595])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0247 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0248 : Tree := (.split [o19x3739, o19x3663, o19x6175,
    o19x6131, o19x3917, o19x3536, o19x3734, o19x3371,
   o19x6194, o19x3735, o19x3589, o19x6082] q19x10f0_part_0244 q19x10f0_part_0245 q19x10f0_part_0246
    q19x10f0_part_0247)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0249 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0250 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0251 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0252 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0253 : Tree := (.split [o19x6051,o19x6020,o19x6175,o19x6327]
    q19x10f0_part_0249 q19x10f0_part_0250 q19x10f0_part_0251 q19x10f0_part_0252)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0254 : Tree := (.leaf [o19x3450,o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0255 : Tree := (.split [o19x3621,
   o19x3362, o19x3721, o19x6045, o19x6057, o19x4069, o19x3408, o19x3455, o19x3529, o19x3369,
   o19x6070, o19x3447, o19x6059, o19x6024, o19x3413, o19x3372, o19x4119, o19x3730, o19x6183,
   o19x3380, o19x6148, o19x6184, o19x6185, o19x6190, o19x6202, o19x6378, o19x6043]
    q19x10f0_part_0243 q19x10f0_part_0248 q19x10f0_part_0253 q19x10f0_part_0254)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0256 : Tree := (.leaf [o19x3721, o19x6247, o19x3455])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0257 : Tree := (.leaf [o19x3667,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0258 : Tree := (.leaf [o19x3721])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0259 : Tree := (.leaf [o19x3721,o19x6247,o19x3455])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0260 : Tree := (.split [o19x6045, o19x6059, o19x6026,
   o19x6029, o19x6184, o19x6202, o19x3744, o19x6043] q19x10f0_part_0256 q19x10f0_part_0257
    q19x10f0_part_0258 q19x10f0_part_0259)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0261 : Tree := (.leaf [o19x3581])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0262 : Tree := (.leaf [o19x6127,o19x6139,o19x6376])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0263 : Tree := (.leaf [o19x6056,o19x3581])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0264 : Tree := (.leaf [o19x6127])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0265 : Tree := (.split [o19x3649, o19x3613, o19x3667,
    o19x4105, o19x3582, o19x6090, o19x3583, o19x4125] q19x10f0_part_0261 q19x10f0_part_0262
    q19x10f0_part_0263 q19x10f0_part_0264)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0266 : Tree := (.leaf [o19x6020, o19x6052,
   o19x6059, o19x6184])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0267 : Tree := (.leaf [o19x3613,o19x3667,o19x4105])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0268 : Tree := (.leaf [o19x6020,o19x6052,o19x6059])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0269 : Tree := (.leaf [o19x6059,o19x3613,o19x3667,o19x4105])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0270 : Tree := (.split [o19x3841, o19x6056, o19x6029,
    o19x3581, o19x6090, o19x3583] q19x10f0_part_0266 q19x10f0_part_0267 q19x10f0_part_0268
    q19x10f0_part_0269)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0271 : Tree := (.leaf [o19x3721,
   o19x6247])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0272 : Tree := (.leaf [o19x6247])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0273 : Tree := (.leaf [o19x6247,o19x6045])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0274 : Tree := (.leaf [o19x6247,o19x6045])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0275 : Tree := (.split [o19x3649, o19x3667, o19x4105,
    o19x6202, o19x3744, o19x6482, o19x4125] q19x10f0_part_0271 q19x10f0_part_0272 q19x10f0_part_0273
    q19x10f0_part_0274)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0276 : Tree := (.split [o19x3621, o19x6084, o19x3362,
    o19x3602, o19x3739, o19x6129, o19x6087, o19x3663,
   o19x6175, o19x6131, o19x6140, o19x3612, o19x3529, o19x3536, o19x3734, o19x3644, o19x6194,
   o19x6121, o19x6093, o19x3589, o19x4140, o19x3700] q19x10f0_part_0260 q19x10f0_part_0265
    q19x10f0_part_0270 q19x10f0_part_0275)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0277 : Tree := (.leaf [o19x3408])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0278 : Tree := (.leaf [o19x3412,o19x3730,o19x3595])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0279 : Tree := (.leaf [o19x6099,o19x3412,o19x6143])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0280 : Tree := (.leaf [o19x3408,o19x3730,o19x3595])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0281 : Tree := (.split [o19x6051,
   o19x3721, o19x3455, o19x3529, o19x3369, o19x3447, o19x3376, o19x3380, o19x6190, o19x6202]
    q19x10f0_part_0277 q19x10f0_part_0278 q19x10f0_part_0279 q19x10f0_part_0280)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0282 : Tree := (.leaf [o19x3721, o19x6487, o19x6184])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0283 : Tree := (.leaf [o19x6129,o19x6131,o19x3644])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0284 : Tree := (.leaf [o19x3529])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0285 : Tree := (.leaf [o19x6129,o19x6131,o19x3644,o19x6184])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0286 : Tree := (.split [o19x6084, o19x3602, o19x6053,
    o19x6087, o19x3663, o19x6194, o19x6090, o19x6121,
   o19x4099, o19x3552, o19x3591] q19x10f0_part_0282 q19x10f0_part_0283 q19x10f0_part_0284
    q19x10f0_part_0285)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0287 : Tree := (.leaf [o19x6051, o19x3455, o19x3447,
    o19x6190])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0288 : Tree := (.leaf
    [o19x6098,o19x3602,o19x6194,o19x6090,o19x3591])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0289 : Tree := (.leaf [o19x6098,o19x3602,o19x3380,o19x6090])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0290 : Tree := (.leaf
    [o19x3602,o19x6087,o19x6194,o19x3380,o19x3420,o19x6190,o19x3591])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0291 : Tree := (.split [o19x3721, o19x6053, o19x6099,
    o19x6105, o19x3376, o19x6143, o19x3595, o19x6487,
   o19x6093] q19x10f0_part_0287 q19x10f0_part_0288 q19x10f0_part_0289 q19x10f0_part_0290)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0292 : Tree := (.leaf [o19x3369])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0293 : Tree := (.leaf [o19x6084])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0294 : Tree := (.leaf [o19x6084])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0295 : Tree := (.leaf [o19x6084])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0296 : Tree := (.split [o19x3721, o19x6045, o19x3602,
    o19x6087, o19x3663, o19x6131, o19x3612, o19x3455,
   o19x3529, o19x6194, o19x3595, o19x3380, o19x6184, o19x6093] q19x10f0_part_0292 q19x10f0_part_0293
    q19x10f0_part_0294 q19x10f0_part_0295)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0297 : Tree := (.split [o19x3621, o19x3362, o19x6020,
    o19x6057, o19x6052, o19x6175, o19x6059, o19x3536,
   o19x6024, o19x3413, o19x6466, o19x6026, o19x6056, o19x3456, o19x6029, o19x4119, o19x3499,
   o19x6183, o19x6069, o19x6434, o19x6485, o19x6474, o19x6486, o19x3396] q19x10f0_part_0281
    q19x10f0_part_0286 q19x10f0_part_0291 q19x10f0_part_0296)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0298 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0299 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0300 : Tree := (.leaf [o19x3874])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0301 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0302 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0303 : Tree := (.split [o19x6084,o19x6175]
    q19x10f0_part_0299 q19x10f0_part_0300 q19x10f0_part_0301 q19x10f0_part_0302)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0304 : Tree := (.leaf [o19x3400,o19x6084])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0305 : Tree := (.leaf [o19x3450])
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0306 : Tree := (.split [o19x3621, o19x3362, o19x3721,
    o19x6247, o19x6045, o19x6057, o19x3602, o19x3739,
   o19x3649, o19x3663, o19x6131, o19x3612, o19x3455, o19x3529, o19x6059, o19x3536, o19x3734,
   o19x6194, o19x3688, o19x3735, o19x6121, o19x6148, o19x6184, o19x6203, o19x6362, o19x6202]
    q19x10f0_part_0298 q19x10f0_part_0303 q19x10f0_part_0304 q19x10f0_part_0305)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0307 : Tree := (.split [o19x6050, o19x6049, o19x6086,
    o19x3679, o19x3563, o19x3495, o19x6119, o19x3407,
   o19x6054, o19x3501, o19x6152, o19x3472, o19x3473, o19x3556, o19x6061, o19x3475, o19x3682,
   o19x3680, o19x3580, o19x3509, o19x3722, o19x6033, o19x3559, o19x3482, o19x6062, o19x3601,
   o19x3485, o19x3726, o19x3394, o19x6138, o19x3395, o19x6169, o19x6097] q19x10f0_part_0255
    q19x10f0_part_0276 q19x10f0_part_0297 q19x10f0_part_0306)
/-- Generated certificate helper. -/
noncomputable def q19x10f0_part_0308 : Tree := (.split [] q19x10f0_part_0076
    q19x10f0_part_0161 q19x10f0_part_0242 q19x10f0_part_0307)

/-- Generated certificate tree. -/
noncomputable def q19x10f0 : Tree := q19x10f0_part_0308
theorem okq19x10f0 : (covered 19 dirs19 (5, 2, 5) (1, 0, 0) (0, 1, 1) q19x10f0 |||
  (sunMask% [
      "2z14/3004z61/50az11/42c0001400000000801z62/4024z12/9z15/2z54/4000000020az12/20",
      "0580000000004cz96/64z190/8f040000000001e08z10/38230401008z103/1z60/40008z29/4z",
      "64/9z29/8z64/2z15/1z85/1z21/11z23/2z94/14z21/4z48/2141000000000128200000410000",
      "0004100002z174/8400000200001z88/4z80/2804z20/4z102/2z24/8z94/1z77/81001005f080",
      "0000800003823044100801z71/1z29/1z31/8020082z14/2141400000e0a000100120080020700",
      "002000000014z62/a0bz13/1058000a000000019z189/1z31/8882200000008z84/8z61/218140",
      "0000000038b8z13/cdc2702800008404z34/4002z95/8z14/1514z16/82c2208581042020000c0",
      "8z45/4z17/8z12/a2155600024010000024z394/e08z10/28a31441028000002z40/8z18/6z47/",
      "2200000004z18/2z15/1418z21/1070000800000002z14/4z40/41000000202000200000000030",
      "580408000000019z189/1z10/2z10/602000001z89/4z12/28z62/400000002828000040000000",
      "04140002c00000004000000081z25/41008000002000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
