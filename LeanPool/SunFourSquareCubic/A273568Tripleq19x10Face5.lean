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


/-- Subdivision tree `q19x10f5` for the tripleq19x10face5 case. -/
noncomputable def q19x10f5_part_0000 : Tree := (.leaf [o19x3461, o19x3489, o19x4145])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0001 : Tree := (.leaf [o19x3694,o19x3489,o19x4145])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0002 : Tree := (.leaf [o19x3461,o19x6272,o19x4145])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0003 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0004 : Tree := (.leaf [o19x3694])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0005 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0007 : Tree := (.split [o19x6272,o19x3635,o19x4145,o19x3548]
    q19x10f5_part_0003 q19x10f5_part_0004 q19x10f5_part_0005 q19x10f5_part_0006)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0008 : Tree := (.split [o19x6168,
    o19x3545, o19x3983, o19x6252, o19x6063, o19x6098, o19x6052, o19x6054, o19x6141, o19x3410,
    o19x6379, o19x3639, o19x6101, o19x3687, o19x3538, o19x6170, o19x6142, o19x3456, o19x6029,
    o19x3491, o19x6183, o19x3693, o19x6093, o19x4038, o19x3749, o19x6041, o19x6465]
    q19x10f5_part_0000 q19x10f5_part_0001 q19x10f5_part_0002 q19x10f5_part_0007)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0009 : Tree := (.leaf [o19x3694])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0010 : Tree := (.leaf [o19x6097])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0012 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0013 : Tree := (.split [o19x6168, o19x3567, o19x6252,
   o19x6063] q19x10f5_part_0009 q19x10f5_part_0010 q19x10f5_part_0011 q19x10f5_part_0012)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0014 : Tree := (.leaf [o19x3452])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0016 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0017 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0018 : Tree := (.split [o19x3567, o19x6264, o19x6252,
    o19x6052, o19x3405, o19x6079, o19x3499, o19x6097] q19x10f5_part_0014 q19x10f5_part_0015
    q19x10f5_part_0016 q19x10f5_part_0017)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0019 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0020 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0021 : Tree := (.leaf [o19x6054])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0022 : Tree := (.leaf [o19x3567])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0023 : Tree := (.split
    [o19x6168,o19x6272,o19x6252,o19x6063,o19x3560] q19x10f5_part_0019 q19x10f5_part_0020
    q19x10f5_part_0021 q19x10f5_part_0022)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0024 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0025 : Tree := (.leaf [o19x6079])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0026 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0027 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0028 : Tree := (.split [o19x6168,o19x3567,o19x6252,o19x6097]
    q19x10f5_part_0024 q19x10f5_part_0025 q19x10f5_part_0026 q19x10f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0029 : Tree := (.split [o19x3545, o19x3983, o19x6098,
    o19x6086, o19x3679, o19x3635, o19x6106, o19x6100,
   o19x6175, o19x6141, o19x3666, o19x6113, o19x6379, o19x3639, o19x6101, o19x6108, o19x3667,
   o19x6385, o19x6056, o19x6170, o19x4202, o19x6393, o19x6029, o19x3680, o19x3522, o19x6143,
   o19x6183, o19x6437, o19x6156, o19x3445, o19x6038, o19x3636, o19x4038, o19x6172, o19x3591,
   o19x6040, o19x3618, o19x3610, o19x3866, o19x3700] q19x10f5_part_0013 q19x10f5_part_0018
    q19x10f5_part_0023 q19x10f5_part_0028)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0030 : Tree := (.leaf [o19x6029,
   o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0031 : Tree := (.leaf [o19x6029,o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0032 : Tree := (.leaf [o19x6233,o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0033 : Tree := (.leaf [o19x6233,o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0034 : Tree := (.split [o19x6054] q19x10f5_part_0030
    q19x10f5_part_0031 q19x10f5_part_0032 q19x10f5_part_0033)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0035 : Tree := (.leaf [o19x6054,o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0038 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0039 : Tree := (.split [o19x6029] q19x10f5_part_0035
    q19x10f5_part_0036 q19x10f5_part_0037 q19x10f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0040 : Tree := (.leaf [o19x6208])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0041 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0042 : Tree := (.leaf [o19x6208])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0043 : Tree := (.leaf [o19x6208])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0044 : Tree := (.split [o19x6233] q19x10f5_part_0040
    q19x10f5_part_0041 q19x10f5_part_0042 q19x10f5_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0046 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0047 : Tree := (.leaf [o19x6382])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0048 : Tree := (.leaf [o19x6382])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0049 : Tree := (.split [o19x6443] q19x10f5_part_0045
    q19x10f5_part_0046 q19x10f5_part_0047 q19x10f5_part_0048)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0050 : Tree := (.split [o19x6168, o19x3545, o19x3461,
    o19x3983, o19x6272, o19x3997, o19x6063, o19x6236,
   o19x3489, o19x6142, o19x4006, o19x3456, o19x4085] q19x10f5_part_0034 q19x10f5_part_0039
    q19x10f5_part_0044 q19x10f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0051 : Tree := (.leaf [o19x6175, o19x6113, o19x3956])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0052 : Tree := (.leaf [o19x6053,o19x6113,o19x6143])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0053 : Tree := (.leaf [o19x3956,o19x3981])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0054 : Tree := (.leaf [o19x6053,o19x6113,o19x3509])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0055 : Tree := (.split [o19x3545, o19x3983, o19x6063,
    o19x6141, o19x4202, o19x3642, o19x3693,
   o19x3610, o19x3560] q19x10f5_part_0051 q19x10f5_part_0052 q19x10f5_part_0053 q19x10f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0056 : Tree := (.leaf [o19x3567, o19x6097])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0057 : Tree := (.leaf [o19x3567,o19x6097])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0058 : Tree := (.leaf [o19x6382,o19x3947])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0059 : Tree := (.leaf [o19x6112,o19x6382,o19x6539])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0060 : Tree := (.split [o19x3545, o19x3983, o19x6053,
    o19x3469, o19x6113, o19x4202, o19x3642, o19x4201,
   o19x6143, o19x3610] q19x10f5_part_0056 q19x10f5_part_0057 q19x10f5_part_0058 q19x10f5_part_0059)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0061 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0062 : Tree := (.leaf [o19x6053,o19x6113,o19x3642])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0063 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0064 : Tree := (.leaf [o19x6053,o19x6113,o19x3642])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0065 : Tree := (.split [o19x3545, o19x3983, o19x6236,
    o19x6382, o19x3947, o19x4202, o19x3456, o19x3693,
   o19x3610, o19x3981] q19x10f5_part_0061 q19x10f5_part_0062 q19x10f5_part_0063 q19x10f5_part_0064)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0066 : Tree := (.leaf [o19x3983, o19x3469, o19x3610])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0067 : Tree := (.leaf [o19x3469,o19x3610,o19x6097])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0068 : Tree := (.leaf [o19x6155,o19x3693,o19x3610,o19x3981])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0069 : Tree := (.leaf [o19x3469,o19x4220,o19x3981])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0070 : Tree := (.split [o19x3545, o19x3828, o19x6053,
    o19x6382, o19x6113, o19x3947, o19x4202, o19x3642,
   o19x4201, o19x6460, o19x3748] q19x10f5_part_0066 q19x10f5_part_0067 q19x10f5_part_0068
    q19x10f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0071 : Tree := (.split [o19x6168, o19x6272, o19x6252,
    o19x6285, o19x3635, o19x6106, o19x3489, o19x6273,
   o19x3666, o19x6379, o19x3639, o19x6385, o19x6393, o19x3498, o19x4194, o19x6145, o19x4107,
   o19x4200, o19x4101, o19x6444, o19x6445, o19x3636, o19x4085, o19x4043, o19x6436, o19x6465,
   o19x3866] q19x10f5_part_0055 q19x10f5_part_0060 q19x10f5_part_0065 q19x10f5_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0072 : Tree := (.split [o19x4041, o19x3550, o19x3641,
    o19x6151, o19x6058, o19x6287, o19x3572,
    o19x3818, o19x4023, o19x6072, o19x3670, o19x6107, o19x3695, o19x6111, o19x6433, o19x4185,
    o19x3661, o19x6116, o19x4187, o19x3581, o19x4209, o19x3510, o19x4010, o19x4024, o19x6434,
    o19x3552, o19x6060, o19x6291, o19x6158, o19x3643, o19x3631, o19x6176, o19x4193, o19x6538,
    o19x3458, o19x3609, o19x3705, o19x6173, o19x4012, o19x6286, o19x6134] q19x10f5_part_0008
    q19x10f5_part_0029 q19x10f5_part_0050 q19x10f5_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0073 : Tree := (.leaf [o19x6052])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0074 : Tree := (.leaf [o19x6194,o19x6477])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0075 : Tree := (.leaf [o19x6151,o19x6287])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0076 : Tree := (.leaf [o19x6287,o19x6194,o19x6477])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0077 : Tree := (.split [o19x3545, o19x3679, o19x6100,
    o19x6071, o19x3682, o19x6069, o19x6093, o19x6040,
   o19x3610] q19x10f5_part_0073 q19x10f5_part_0074 q19x10f5_part_0075 q19x10f5_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0078 : Tree := (.leaf [o19x3545, o19x3682, o19x6040,
   o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0079 : Tree := (.leaf [o19x6376,o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0080 : Tree := (.leaf [o19x3550,o19x4214,o19x6040])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0081 : Tree := (.leaf [o19x6376,o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0082 : Tree := (.split [o19x3647, o19x3634, o19x6126,
    o19x6100, o19x3650, o19x4109, o19x6282, o19x3957,
   o19x3598, o19x3600, o19x3601, o19x3668, o19x6479] q19x10f5_part_0078 q19x10f5_part_0079
    q19x10f5_part_0080 q19x10f5_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0083 : Tree := (.leaf [o19x6168, o19x3545, o19x6252,
    o19x6151])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0084 : Tree := (.leaf
    [o19x3679,o19x6126,o19x3650,o19x6194,o19x3682])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0085 : Tree := (.leaf [o19x6168,o19x3545,o19x6252,o19x6151])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0086 : Tree := (.leaf [o19x6168,o19x6252,o19x6151,o19x6128])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0087 : Tree := (.split [o19x3550, o19x6100, o19x6287,
    o19x6071, o19x6282, o19x3957, o19x4107, o19x4214,
   o19x6040, o19x3668, o19x3610] q19x10f5_part_0083 q19x10f5_part_0084 q19x10f5_part_0085
    q19x10f5_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0088 : Tree := (.leaf [o19x3647, o19x3550, o19x3634,
    o19x6040,
   o19x3668, o19x3610])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0089 : Tree := (.leaf
    [o19x3647,o19x3634,o19x3598,o19x4097,o19x6376,o19x3600,o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0090 : Tree := (.leaf
    [o19x3550,o19x6287,o19x6071,o19x6064,o19x4097,o19x6376,o19x6040,o19x3610])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0091 : Tree := (.leaf
    [o19x3647,o19x3634,o19x6064,o19x3598,o19x4097,o19x6376,o19x3600,o19x6040])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0092 : Tree := (.split [o19x6128, o19x3650, o19x4109,
    o19x3659, o19x3767, o19x6282, o19x4195, o19x3585,
   o19x4214, o19x3601, o19x6479, o19x6436] q19x10f5_part_0088 q19x10f5_part_0089 q19x10f5_part_0090
    q19x10f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0093 : Tree := (.split [o19x3567, o19x6084, o19x4041,
    o19x6020,
   o19x6112, o19x6098, o19x6086, o19x6106, o19x6141, o19x3670, o19x6107, o19x6101, o19x3471,
   o19x3574, o19x3575, o19x6132, o19x6026, o19x6385, o19x6029, o19x3499, o19x6031, o19x6038,
   o19x3643, o19x3636, o19x3618, o19x6486, o19x6104, o19x6097, o19x3396, o19x3541, o19x6134]
    q19x10f5_part_0077 q19x10f5_part_0082 q19x10f5_part_0087 q19x10f5_part_0092)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0094 : Tree := (.leaf [o19x3957, o19x4122, o19x3668])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0095 : Tree := (.leaf [o19x4122,o19x3668])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0096 : Tree := (.leaf [o19x4041,o19x3668])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0097 : Tree := (.leaf [o19x4097,o19x4122,o19x6346])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0098 : Tree := (.split [o19x3670, o19x6132, o19x6026,
    o19x6029, o19x6115, o19x6284, o19x6125] q19x10f5_part_0094 q19x10f5_part_0095 q19x10f5_part_0096
    q19x10f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0099 : Tree := (.leaf [o19x3670,o19x6132,o19x6284])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0100 : Tree := (.leaf [o19x3856])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0101 : Tree := (.leaf [o19x3856,o19x6284])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0102 : Tree := (.leaf [o19x3856,o19x6284])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0103 : Tree := (.split
    [o19x6026,o19x6061,o19x6029,o19x4183,o19x6125] q19x10f5_part_0099 q19x10f5_part_0100
    q19x10f5_part_0101 q19x10f5_part_0102)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0104 : Tree := (.leaf [o19x4041, o19x3670, o19x6436])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0105 : Tree := (.leaf [o19x3856,o19x6346])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0106 : Tree := (.leaf
    [o19x3856,o19x4041,o19x4219,o19x4214,o19x6436])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0107 : Tree := (.leaf [o19x3856,o19x3752,o19x6436])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0108 : Tree := (.split [o19x6026, o19x6385, o19x6029,
    o19x4111, o19x4097, o19x6038, o19x6289, o19x6284] q19x10f5_part_0104 q19x10f5_part_0105
    q19x10f5_part_0106 q19x10f5_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0110 : Tree := (.leaf [o19x6243])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0111 : Tree := (.leaf [o19x6243])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0112 : Tree := (.leaf [o19x6243])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0113 : Tree := (.split
    [o19x3856,o19x6382,o19x6061,o19x6115,o19x6284,o19x6386,o19x4103] q19x10f5_part_0109
    q19x10f5_part_0110 q19x10f5_part_0111 q19x10f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0114 : Tree := (.split [o19x3567, o19x6084, o19x3647,
    o19x3634, o19x6020, o19x6112, o19x6098, o19x6126,
   o19x6106, o19x3650, o19x6141, o19x6273, o19x3471, o19x3575, o19x3576, o19x4109, o19x6122,
   o19x3659, o19x3767, o19x3499, o19x6089, o19x6282, o19x3509, o19x6147, o19x6090, o19x4195,
   o19x3598, o19x6376, o19x3600, o19x3601, o19x3618, o19x6478, o19x6104, o19x6097, o19x6180]
    q19x10f5_part_0098 q19x10f5_part_0103 q19x10f5_part_0108 q19x10f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0115 : Tree := (.leaf [o19x6098, o19x3679, o19x6060,
    o19x3668])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0116 : Tree := (.leaf [o19x6098,o19x3650,o19x3668])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0117 : Tree := (.leaf [o19x3679,o19x6060,o19x3668])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0118 : Tree := (.leaf [o19x4103])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0119 : Tree := (.split [o19x6168, o19x6050, o19x6252,
    o19x6112, o19x6058,
   o19x6101, o19x6038, o19x3610] q19x10f5_part_0115 q19x10f5_part_0116 q19x10f5_part_0117
    q19x10f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0120 : Tree := (.leaf [o19x6168, o19x6038, o19x3610])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0121 : Tree := (.leaf [o19x3647,o19x3634,o19x6038,o19x4219])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0122 : Tree := (.leaf [o19x6168,o19x6038])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0123 : Tree := (.leaf [o19x6168,o19x6528,o19x6386])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0124 : Tree := (.split [o19x3856, o19x6050, o19x6112,
    o19x3650, o19x6101, o19x3471, o19x3574, o19x3575,
   o19x6026, o19x3659, o19x6527, o19x6031, o19x4225, o19x6376, o19x6486, o19x4103]
    q19x10f5_part_0120 q19x10f5_part_0121 q19x10f5_part_0122 q19x10f5_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0125 : Tree := (.leaf [o19x6112,o19x3610])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0126 : Tree := (.leaf [o19x6050])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0127 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0128 : Tree := (.leaf [o19x6112])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0129 : Tree := (.split
    [o19x6168,o19x3856,o19x3545,o19x6285,o19x3941,o19x6539] q19x10f5_part_0125 q19x10f5_part_0126
    q19x10f5_part_0127 q19x10f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0130 : Tree := (.leaf [o19x6527])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0131 : Tree := (.leaf [o19x6243,o19x6527])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0132 : Tree := (.leaf [o19x3545,o19x6386])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0133 : Tree := (.leaf [o19x3545,o19x6243])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0134 : Tree := (.split [o19x6168, o19x3856, o19x6112,
    o19x6285, o19x3650, o19x3659, o19x4216, o19x6528,
   o19x6376, o19x3889] q19x10f5_part_0130 q19x10f5_part_0131 q19x10f5_part_0132 q19x10f5_part_0133)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0135 : Tree := (.split [o19x3747, o19x4041, o19x6020,
    o19x6128, o19x6106, o19x6287, o19x6064, o19x6382,
   o19x6273, o19x6072, o19x4109, o19x6357, o19x6385, o19x6433, o19x6392, o19x4028, o19x3767,
   o19x6282, o19x4194, o19x6145, o19x3748, o19x4195, o19x3692, o19x4097, o19x6120, o19x6434,
   o19x3552, o19x6284, o19x4214, o19x4044, o19x3591, o19x6478, o19x3609, o19x6436, o19x6097,
   o19x4012, o19x6443, o19x6134] q19x10f5_part_0119 q19x10f5_part_0124 q19x10f5_part_0129
    q19x10f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0136 : Tree := (.leaf [o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0137 : Tree := (.leaf [o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0138 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0139 : Tree := (.leaf [o19x6180])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0140 : Tree := (.split [o19x4041, o19x6020, o19x6064,
    o19x6141, o19x6273,
   o19x6385] q19x10f5_part_0136 q19x10f5_part_0137 q19x10f5_part_0138 q19x10f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0141 : Tree := (.leaf [o19x4041,
   o19x6020])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0142 : Tree := (.leaf [o19x3566,o19x3574,o19x6089])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0143 : Tree := (.leaf [o19x4041,o19x3566,o19x3574])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0144 : Tree := (.leaf [o19x3566,o19x3909])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0145 : Tree := (.split [o19x6243, o19x6141, o19x6101,
    o19x3471, o19x6061, o19x6147, o19x4152] q19x10f5_part_0141 q19x10f5_part_0142 q19x10f5_part_0143
    q19x10f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0146 : Tree := (.leaf [o19x6020,o19x6141])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0147 : Tree := (.leaf [o19x6141,o19x3909])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0148 : Tree := (.leaf [o19x3836,o19x3909])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0149 : Tree := (.leaf [o19x6141,o19x3836,o19x3909])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0150 : Tree := (.split
    [o19x4041,o19x6243,o19x6064,o19x6273,o19x6443] q19x10f5_part_0146 q19x10f5_part_0147
    q19x10f5_part_0148 q19x10f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0151 : Tree := (.leaf [o19x3471])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0152 : Tree := (.leaf [o19x3471,o19x3836])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0153 : Tree := (.leaf [o19x3835,o19x3836])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0154 : Tree := (.leaf [o19x3835,o19x3836])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0155 : Tree := (.split
    [o19x4041,o19x6243,o19x3566,o19x6141,o19x3752,o19x3909,o19x4152] q19x10f5_part_0151
    q19x10f5_part_0152 q19x10f5_part_0153 q19x10f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0156 : Tree := (.split [o19x3856, o19x6050, o19x3647,
    o19x3634, o19x6112, o19x6128, o19x6106, o19x3650,
   o19x6382, o19x3870, o19x3575, o19x3576, o19x4109, o19x3659, o19x3767, o19x3943, o19x6116,
   o19x6527, o19x6282, o19x6090, o19x4111, o19x6203, o19x6528, o19x6284, o19x6386, o19x6376,
   o19x4103, o19x6436, o19x6097] q19x10f5_part_0140 q19x10f5_part_0145 q19x10f5_part_0150
    q19x10f5_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0157 : Tree := (.split [o19x6264, o19x6270, o19x6053,
    o19x3635, o19x3572, o19x3469, o19x4023, o19x3666,
   o19x6113, o19x6023, o19x3639, o19x3620, o19x6108, o19x3667, o19x6111, o19x6118, o19x3653,
   o19x6056, o19x4202, o19x3498, o19x3642, o19x4185, o19x3680, o19x6448, o19x4204, o19x4206,
   o19x6439, o19x6437, o19x6460, o19x6368, o19x6361, o19x3683, o19x6444, o19x3631, o19x4112,
   o19x3619, o19x6435, o19x6402, o19x3866] q19x10f5_part_0093 q19x10f5_part_0114 q19x10f5_part_0135
    q19x10f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0158 : Tree := (.leaf [o19x3983, o19x6208, o19x6233])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0159 : Tree := (.leaf [o19x6233])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0160 : Tree := (.leaf [o19x6233])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0161 : Tree := (.leaf [o19x6233])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0162 : Tree := (.leaf [o19x6233])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0163 : Tree := (.split [o19x3983] q19x10f5_part_0159
    q19x10f5_part_0160 q19x10f5_part_0161 q19x10f5_part_0162)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0164 : Tree := (.leaf [o19x3983,o19x6208,o19x6233])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0165 : Tree := (.leaf [o19x3983])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0166 : Tree := (.leaf [o19x3983])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0167 : Tree := (.leaf [o19x3983])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0169 : Tree := (.split [o19x6233,o19x3840]
    q19x10f5_part_0165 q19x10f5_part_0166 q19x10f5_part_0167 q19x10f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0170 : Tree := (.split [o19x6168, o19x3461, o19x4041,
    o19x6272, o19x3641,
   o19x6098, o19x6452, o19x3489, o19x3818, o19x6317, o19x6256, o19x6283, o19x4044, o19x4085,
   o19x3989, o19x6160] q19x10f5_part_0158 q19x10f5_part_0163 q19x10f5_part_0164 q19x10f5_part_0169)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0171 : Tree := (.leaf [o19x3461, o19x3983])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0172 : Tree := (.leaf [o19x3983,o19x3693,o19x4103,o19x3840])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0173 : Tree := (.leaf [o19x3461,o19x3983,o19x3840])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0174 : Tree := (.leaf [o19x3461,o19x3840])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0175 : Tree := (.split [o19x3641, o19x6098, o19x6053,
    o19x3572,
   o19x3818, o19x3666, o19x6357, o19x3456, o19x3975, o19x3661, o19x6541, o19x3609]
    q19x10f5_part_0171 q19x10f5_part_0172 q19x10f5_part_0173 q19x10f5_part_0174)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0176 : Tree := (.leaf [o19x3818, o19x3975])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0177 : Tree := (.leaf [o19x3469,o19x3818])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0178 : Tree := (.leaf [o19x3694,o19x3818])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0179 : Tree := (.leaf [o19x3856,o19x3975])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0180 : Tree := (.split [o19x3641, o19x6053, o19x3666,
    o19x6113, o19x6276, o19x6357, o19x6433, o19x4201,
   o19x4110, o19x3609, o19x4103, o19x3840] q19x10f5_part_0176 q19x10f5_part_0177 q19x10f5_part_0178
    q19x10f5_part_0179)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0181 : Tree := (.leaf [o19x3641,o19x3456])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0182 : Tree := (.leaf [o19x3641])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0183 : Tree := (.leaf [o19x3793])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0184 : Tree := (.leaf [o19x3793,o19x6116])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0185 : Tree := (.split
    [o19x3461,o19x6226,o19x6229,o19x6310,o19x3840] q19x10f5_part_0181 q19x10f5_part_0182
    q19x10f5_part_0183 q19x10f5_part_0184)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0186 : Tree := (.leaf [o19x3856, o19x6053])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0187 : Tree := (.leaf [o19x3856,o19x6053,o19x4229])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0188 : Tree := (.leaf [o19x3856,o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0189 : Tree := (.leaf [o19x3856,o19x4229])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0190 : Tree := (.split [o19x3694, o19x6226, o19x6229,
    o19x6357, o19x4223, o19x6116, o19x6288, o19x6542,
   o19x3840] q19x10f5_part_0186 q19x10f5_part_0187 q19x10f5_part_0188 q19x10f5_part_0189)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0191 : Tree := (.split [o19x6168, o19x4041, o19x6272,
    o19x3828, o19x6128, o19x3635, o19x6072, o19x6385,
   o19x4028, o19x3498, o19x6256, o19x6155, o19x6283, o19x6158, o19x4044, o19x4085, o19x6224,
   o19x6321, o19x4012, o19x6443, o19x6438] q19x10f5_part_0175 q19x10f5_part_0180 q19x10f5_part_0185
    q19x10f5_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0192 : Tree := (.leaf [o19x3983])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0193 : Tree := (.leaf [o19x3983])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0194 : Tree := (.leaf [o19x3983])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0196 : Tree := (.split [o19x6168,
   o19x6208, o19x4231, o19x4085] q19x10f5_part_0192 q19x10f5_part_0193 q19x10f5_part_0194
    q19x10f5_part_0195)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0197 : Tree := (.leaf [o19x4231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0198 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0199 : Tree := (.leaf [o19x4231,o19x6489])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0201 : Tree := (.split [o19x6168,o19x4085]
    q19x10f5_part_0197 q19x10f5_part_0198 q19x10f5_part_0199 q19x10f5_part_0200)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0202 : Tree := (.leaf [o19x3983])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0204 : Tree := (.leaf [o19x3894])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0206 : Tree := (.split
    [o19x6208,o19x3877,o19x3548,o19x3958,o19x6308] q19x10f5_part_0202 q19x10f5_part_0203
    q19x10f5_part_0204 q19x10f5_part_0205)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0207 : Tree := (.leaf [o19x6308])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0208 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0210 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0211 : Tree := (.split [o19x6232,o19x3877,o19x6489,o19x4085]
    q19x10f5_part_0207 q19x10f5_part_0208 q19x10f5_part_0209 q19x10f5_part_0210)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0212 : Tree := (.split [o19x3461, o19x4041, o19x6272,
    o19x6098, o19x3828, o19x6226, o19x6128, o19x3793,
   o19x6254, o19x6452, o19x6238, o19x3833, o19x6276, o19x6229, o19x6101, o19x6233, o19x3835,
   o19x6317, o19x6256, o19x6288, o19x4044, o19x6321, o19x3840, o19x6160] q19x10f5_part_0196
    q19x10f5_part_0201 q19x10f5_part_0206 q19x10f5_part_0211)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0213 : Tree := (.leaf [o19x6452])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0215 : Tree := (.leaf [o19x6452])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0216 : Tree := (.leaf [o19x6452])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0217 : Tree := (.split [o19x3461, o19x4041, o19x6272,
    o19x6098, o19x3793] q19x10f5_part_0213 q19x10f5_part_0214 q19x10f5_part_0215 q19x10f5_part_0216)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0218 : Tree := (.leaf [o19x3461, o19x4041,
   o19x3793])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0219 : Tree := (.leaf [o19x4041,o19x6116,o19x6391])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0220 : Tree := (.leaf [o19x3461,o19x4041,o19x3793])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0221 : Tree := (.leaf [o19x3793,o19x3773,o19x6407,o19x6391])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0222 : Tree := (.split [o19x3856, o19x6272, o19x3635,
    o19x3498, o19x6288, o19x6321] q19x10f5_part_0218 q19x10f5_part_0219 q19x10f5_part_0220
    q19x10f5_part_0221)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0223 : Tree := (.leaf [o19x6489])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0225 : Tree := (.leaf [o19x6489])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0226 : Tree := (.leaf [o19x6489])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0227 : Tree := (.split
    [o19x3461,o19x4041,o19x6272,o19x3793,o19x6452,o19x3802] q19x10f5_part_0223 q19x10f5_part_0224
    q19x10f5_part_0225 q19x10f5_part_0226)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0228 : Tree := (.leaf [o19x4041, o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0229 : Tree := (.leaf [o19x6112,o19x3625,o19x6407])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0230 : Tree := (.leaf [o19x4041,o19x6112])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0231 : Tree := (.leaf [o19x4041,o19x6112])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0232 : Tree := (.split [o19x3856, o19x3461, o19x3793,
    o19x3877, o19x3690, o19x3773, o19x6391, o19x6464] q19x10f5_part_0228 q19x10f5_part_0229
    q19x10f5_part_0230 q19x10f5_part_0231)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0233 : Tree := (.split [o19x6168, o19x3694, o19x3828,
    o19x6226, o19x6128, o19x6254, o19x3833, o19x6276,
   o19x6229, o19x6506, o19x3941, o19x6279, o19x4223, o19x6214, o19x3835, o19x6543, o19x3975,
   o19x6317, o19x6396, o19x4044, o19x4085, o19x3782, o19x3638, o19x6457, o19x6516, o19x6544,
   o19x3840, o19x6286] q19x10f5_part_0217 q19x10f5_part_0222 q19x10f5_part_0227 q19x10f5_part_0232)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0234 : Tree := (.split [o19x3545, o19x6264, o19x6270,
    o19x3997, o19x6151, o19x6285, o19x6126, o19x3830,
   o19x6382, o19x6275, o19x6273, o19x3670, o19x6107, o19x6277, o19x6280, o19x3947, o19x4202,
   o19x6266, o19x4185, o19x6540, o19x6439, o19x4194, o19x6460, o19x6322, o19x4225, o19x6329,
   o19x4198, o19x3551, o19x4030, o19x4097, o19x6476, o19x4214, o19x4193, o19x6383, o19x6435,
   o19x6436, o19x3981, o19x3890] q19x10f5_part_0170 q19x10f5_part_0191 q19x10f5_part_0212
    q19x10f5_part_0233)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0235 : Tree := (.leaf [o19x6020, o19x3981])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0236 : Tree := (.leaf [o19x3641])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0237 : Tree := (.leaf [o19x6506,o19x6543])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0238 : Tree := (.leaf [o19x6506,o19x6543,o19x6376])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0239 : Tree := (.split [o19x3469, o19x4023, o19x3666,
    o19x6056, o19x6433, o19x3748,
   o19x6368, o19x6120, o19x6434, o19x3631, o19x6321, o19x6539] q19x10f5_part_0235 q19x10f5_part_0236
    q19x10f5_part_0237 q19x10f5_part_0238)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0240 : Tree := (.leaf [o19x3641])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0242 : Tree := (.leaf [o19x6321,o19x6539])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0244 : Tree := (.split [o19x3650, o19x3469, o19x4023,
    o19x3666, o19x6056, o19x6433, o19x3836, o19x6437,
   o19x3748, o19x6368, o19x6120, o19x6386, o19x6376, o19x3631] q19x10f5_part_0240 q19x10f5_part_0241
    q19x10f5_part_0242 q19x10f5_part_0243)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0245 : Tree := (.leaf [o19x3694, o19x3748, o19x6434])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0246 : Tree := (.leaf
    [o19x3694,o19x3469,o19x3748,o19x6368,o19x6391])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0247 : Tree := (.leaf [o19x3694,o19x6391])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0248 : Tree := (.leaf [o19x3694,o19x3748,o19x6368,o19x6391])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0249 : Tree := (.split [o19x3818, o19x6275, o19x6506,
    o19x6280, o19x3947, o19x6214, o19x6543, o19x6116,
   o19x6542, o19x3840] q19x10f5_part_0245 q19x10f5_part_0246 q19x10f5_part_0247 q19x10f5_part_0248)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0250 : Tree := (.leaf [o19x6542, o19x3840])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0251 : Tree := (.leaf [o19x3650,o19x6296])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0252 : Tree := (.leaf [o19x6226,o19x3947,o19x6296])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0253 : Tree := (.leaf [o19x3818,o19x6296,o19x3840])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0254 : Tree := (.split [o19x3469, o19x4023, o19x6506,
    o19x6280, o19x6214, o19x6543, o19x3748, o19x6368,
   o19x6386, o19x6376, o19x6391, o19x6531] q19x10f5_part_0250 q19x10f5_part_0251 q19x10f5_part_0252
    q19x10f5_part_0253)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0255 : Tree := (.split [o19x3545, o19x4041, o19x6151,
    o19x3828, o19x6053, o19x6128,
   o19x3635, o19x6382, o19x6273, o19x3941, o19x4028, o19x4202, o19x3498, o19x3642, o19x6540,
   o19x4229, o19x4194, o19x4110, o19x6545, o19x3904, o19x4214, o19x3532, o19x6436, o19x4012,
   o19x3890, o19x6438] q19x10f5_part_0239 q19x10f5_part_0244 q19x10f5_part_0249 q19x10f5_part_0254)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0256 : Tree := (.leaf [o19x6050])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0257 : Tree := (.leaf [o19x6050])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0258 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0259 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0260 : Tree := (.split [o19x3545, o19x4041, o19x6243,
    o19x3666,
   o19x3941, o19x4202, o19x3642, o19x6116, o19x6437] q19x10f5_part_0256 q19x10f5_part_0257
    q19x10f5_part_0258 q19x10f5_part_0259)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0261 : Tree := (.leaf [o19x6141])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0262 : Tree := (.leaf [o19x6141,o19x4152])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0263 : Tree := (.leaf [o19x3545])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0264 : Tree := (.leaf [o19x3545,o19x6181])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0265 : Tree := (.split
    [o19x6050,o19x4041,o19x6243,o19x3566,o19x3666,o19x3652,o19x3642] q19x10f5_part_0261
    q19x10f5_part_0262 q19x10f5_part_0263 q19x10f5_part_0264)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0266 : Tree := (.leaf [o19x4041, o19x3642, o19x4214])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0267 : Tree := (.leaf [o19x4041,o19x6243,o19x3642])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0268 : Tree := (.leaf [o19x4041,o19x3877,o19x3818,o19x3642])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0269 : Tree := (.leaf [o19x6243,o19x3877])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0270 : Tree := (.split [o19x3545, o19x6274, o19x6273,
    o19x3941, o19x6280, o19x6214, o19x4202, o19x4194,
   o19x3774, o19x3904, o19x4123, o19x6438] q19x10f5_part_0266 q19x10f5_part_0267 q19x10f5_part_0268
    q19x10f5_part_0269)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0271 : Tree := (.leaf [o19x4041, o19x4202, o19x6363,
    o19x3700, o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0272 : Tree := (.leaf [o19x4041,o19x6363,o19x3700,o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0273 : Tree := (.leaf [o19x3877,o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0274 : Tree := (.leaf [o19x3877,o19x6363,o19x3700])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0275 : Tree := (.split [o19x3545, o19x6243, o19x6274,
    o19x3566, o19x3941, o19x6214, o19x3774, o19x4123] q19x10f5_part_0271 q19x10f5_part_0272
    q19x10f5_part_0273 q19x10f5_part_0274)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0276 : Tree := (.split [o19x6053, o19x6128, o19x6127,
    o19x6366, o19x3650, o19x3469, o19x6382, o19x4023,
   o19x6506, o19x3667, o19x3576, o19x6118, o19x3653, o19x3763, o19x6122, o19x3752, o19x6392,
   o19x3498, o19x3767, o19x3836, o19x6507, o19x6296, o19x4110, o19x3748, o19x6368, o19x3844,
   o19x6545, o19x6120, o19x6406, o19x3865, o19x6386, o19x6376, o19x4116, o19x3532, o19x3909,
   o19x6391, o19x6355, o19x6529, o19x6531] q19x10f5_part_0260 q19x10f5_part_0265 q19x10f5_part_0270
    q19x10f5_part_0275)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0277 : Tree := (.leaf [o19x3635, o19x4229])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0278 : Tree := (.leaf [o19x6112,o19x3635,o19x4229,o19x6342])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0279 : Tree := (.leaf [o19x6112,o19x6516,o19x3787])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0280 : Tree := (.leaf [o19x6112,o19x6342,o19x6516])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0281 : Tree := (.split [o19x3694, o19x6254, o19x4028,
    o19x3498, o19x3975, o19x4185, o19x6546, o19x6406, o19x3532,
   o19x6544, o19x6438] q19x10f5_part_0277 q19x10f5_part_0278 q19x10f5_part_0279 q19x10f5_part_0280)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0282 : Tree := (.leaf [o19x3642, o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0283 : Tree := (.leaf [o19x6053,o19x6127,o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0284 : Tree := (.leaf [o19x3975,o19x6546])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0285 : Tree := (.leaf [o19x3887])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0286 : Tree := (.split [o19x6112, o19x6254, o19x4028,
    o19x3498, o19x6296, o19x6342, o19x6368, o19x6406,
   o19x6386, o19x6376, o19x3532, o19x6531] q19x10f5_part_0282 q19x10f5_part_0283 q19x10f5_part_0284
    q19x10f5_part_0285)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0287 : Tree := (.leaf [o19x3793, o19x6317])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0288 : Tree := (.leaf [o19x6342])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0289 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0290 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0291 : Tree := (.split [o19x3755, o19x3694, o19x6112,
    o19x6254, o19x3802, o19x4028, o19x3975, o19x6546,
   o19x6406, o19x6407, o19x6442] q19x10f5_part_0287 q19x10f5_part_0288 q19x10f5_part_0289
    q19x10f5_part_0290)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0292 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0293 : Tree := (.split [o19x3545, o19x3828, o19x6226,
    o19x6128, o19x6274, o19x3877, o19x6382, o19x6275,
   o19x6273, o19x6506, o19x3941, o19x6280, o19x6214, o19x4202, o19x6266, o19x6543, o19x3768,
   o19x4194, o19x3773, o19x3774, o19x3782, o19x6391, o19x3840, o19x6464, o19x3890]
    q19x10f5_part_0281 q19x10f5_part_0286 q19x10f5_part_0291 q19x10f5_part_0292)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0294 : Tree := (.leaf [o19x6053, o19x6127, o19x6273,
    o19x3748, o19x6464, o19x3890, o19x6438])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0295 : Tree := (.leaf
    [o19x6053,o19x3914,o19x6127,o19x3469,o19x6273,o19x3938,o19x3748,o19x4123])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0296 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0297 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0298 : Tree := (.split [o19x3545, o19x4202, o19x3498,
    o19x4194, o19x4110, o19x6545,
   o19x6531] q19x10f5_part_0294 q19x10f5_part_0295 q19x10f5_part_0296 q19x10f5_part_0297)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0299 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0300 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0301 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0302 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0303 : Tree := (.split [o19x3545, o19x6243, o19x3914,
    o19x6127, o19x3498, o19x4231, o19x4110, o19x3748,
   o19x4123, o19x6531] q19x10f5_part_0299 q19x10f5_part_0300 q19x10f5_part_0301 q19x10f5_part_0302)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0304 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0305 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0306 : Tree := (.split [o19x3757, o19x6112, o19x3828,
    o19x6274, o19x6366, o19x6126, o19x3877, o19x6129,
   o19x3818, o19x6382, o19x6275, o19x6506, o19x3941, o19x3763, o19x6280, o19x6214, o19x6393,
   o19x6543, o19x3768, o19x6508, o19x6296, o19x6342, o19x6368, o19x3844, o19x3774, o19x3887,
   o19x6406, o19x3865, o19x6291, o19x6386, o19x6376, o19x3782, o19x6407, o19x3822, o19x6391,
   o19x6465, o19x6529] q19x10f5_part_0298 q19x10f5_part_0303 q19x10f5_part_0304 q19x10f5_part_0305)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0307 : Tree := (.split [o19x6168, o19x3856, o19x6285,
    o19x3625, o19x3870, o19x6139, o19x3620, o19x3613,
   o19x3841, o19x4109, o19x6357, o19x6385, o19x4220, o19x4223, o19x3659, o19x3943, o19x4204,
   o19x3862, o19x4216, o19x6439, o19x6460, o19x6090, o19x4111, o19x6528, o19x6262, o19x6284,
   o19x4227, o19x4044, o19x4112, o19x3619, o19x3705, o19x3889, o19x4103, o19x6173, o19x3866,
   o19x6286, o19x6443] q19x10f5_part_0255 q19x10f5_part_0276 q19x10f5_part_0293 q19x10f5_part_0306)
/-- Generated certificate helper. -/
noncomputable def q19x10f5_part_0308 : Tree := (.split [] q19x10f5_part_0072
    q19x10f5_part_0157 q19x10f5_part_0234 q19x10f5_part_0307)

/-- Generated certificate tree. -/
noncomputable def q19x10f5 : Tree := q19x10f5_part_0308
theorem okq19x10f5 : (covered 19 dirs19 (5, 2, 5) (0, 0, -1) (1, 1, 0) q19x10f5 |||
  (sunMask% [
      "8z14/8z30/42z13/8z132/4z18/a04z16/428z15/4a00001000001z35/a8000000a0004z29/2z7",
      "9/8z79/4z14/8z31/1001z310/8z64/8c0003004z10/462z21/c4000001108z30/4200001z36/8",
      "z156/800000200000000081z26/102100000044z37/1z95/2z105/8105z10/20az20/a00000001",
      "z561/8z109/80000000008z177/1z398/4z14/2z16/4z94/610000003z20/108z88/8000000200",
      "0000000202z25/100001z41/4c08800000300004z21/100202000001z80/86z20/600000008z32",
      "/8z22/5z24/6040050880004z12/100101032z12/68z13/200"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
