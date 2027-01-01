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


/-- Subdivision tree `q19x10f2` for the tripleq19x10face2 case. -/
noncomputable def q19x10f2_part_0000 : Tree := (.leaf [o19x6316, o19x6472])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0001 : Tree := (.leaf [o19x3489])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0002 : Tree := (.leaf [o19x3461,o19x3881,o19x6316])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0003 : Tree := (.leaf [o19x3461,o19x6316,o19x6472])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0004 : Tree := (.split [o19x3739,
    o19x6071, o19x6359, o19x3520, o19x6471, o19x6410, o19x6034, o19x6035, o19x4067, o19x6040,
    o19x3440] q19x10f2_part_0000 q19x10f2_part_0001 q19x10f2_part_0002 q19x10f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0005 : Tree := (.leaf [o19x6471, o19x6470])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0006 : Tree := (.leaf [o19x6151,o19x6470])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0007 : Tree := (.leaf [o19x6151,o19x6470])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0008 : Tree := (.leaf [o19x3739,o19x3881,o19x6316,o19x6471])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0009 : Tree := (.split [o19x3461, o19x6052, o19x3489,
    o19x6023, o19x6076, o19x6473, o19x6034, o19x6040,
   o19x3987] q19x10f2_part_0005 q19x10f2_part_0006 q19x10f2_part_0007 q19x10f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0010 : Tree := (.leaf [o19x3739, o19x6471, o19x6076,
    o19x6040, o19x3987])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0011 : Tree := (.leaf [o19x6473,o19x6040,o19x3987])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0012 : Tree := (.leaf [o19x6317,o19x6473,o19x3987])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0013 : Tree := (.leaf [o19x3739,o19x6428,o19x6471])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0014 : Tree := (.split [o19x3461, o19x6052, o19x3714,
    o19x3881, o19x6316, o19x6034, o19x4067, o19x6420,
   o19x6268] q19x10f2_part_0010 q19x10f2_part_0011 q19x10f2_part_0012 q19x10f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0015 : Tree := (.leaf [o19x6034])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0016 : Tree := (.leaf [o19x6034])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0017 : Tree := (.leaf [o19x3796])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0018 : Tree := (.leaf [o19x3796])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0019 : Tree := (.split [o19x3461, o19x6052, o19x3739,
    o19x6359, o19x3881, o19x6316, o19x6428, o19x6471,
   o19x4067, o19x3974] q19x10f2_part_0015 q19x10f2_part_0016 q19x10f2_part_0017 q19x10f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0020 : Tree := (.split [o19x3721, o19x6045,
    o19x3404, o19x6086, o19x3405, o19x3452, o19x6047, o19x3369, o19x3410, o19x6152, o19x3412,
    o19x6328, o19x3372, o19x6233, o19x4127, o19x6027, o19x6467, o19x6358, o19x6030, o19x3966,
    o19x6033, o19x4042, o19x6469, o19x6244, o19x6468, o19x6066, o19x3438] q19x10f2_part_0004
    q19x10f2_part_0009 q19x10f2_part_0014 q19x10f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0021 : Tree := (.leaf [o19x6086, o19x6047])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0022 : Tree := (.leaf [o19x3570,o19x6021,o19x6074,o19x6142])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0023 : Tree := (.leaf [o19x6142,o19x3974])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0024 : Tree := (.leaf
    [o19x6086,o19x6047,o19x3966,o19x6469,o19x3974])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0025 : Tree := (.split [o19x6119, o19x6023, o19x6028]
    q19x10f2_part_0021 q19x10f2_part_0022 q19x10f2_part_0023 q19x10f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0026 : Tree := (.leaf [o19x6021])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0027 : Tree := (.leaf [o19x6141])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0028 : Tree := (.leaf [o19x6141])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0029 : Tree := (.leaf [o19x3974])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0030 : Tree := (.split
    [o19x3550,o19x6119,o19x3570,o19x6074,o19x6028,o19x6142] q19x10f2_part_0026 q19x10f2_part_0027
    q19x10f2_part_0028 q19x10f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0031 : Tree := (.leaf [o19x6469])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0033 : Tree := (.leaf [o19x3714,o19x3981])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0034 : Tree := (.leaf [o19x6266,o19x3981])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0035 : Tree := (.split
    [o19x3550,o19x3570,o19x6074,o19x6028,o19x6142,o19x3974,o19x6245] q19x10f2_part_0031
    q19x10f2_part_0032 q19x10f2_part_0033 q19x10f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0036 : Tree := (.leaf [o19x6045, o19x6086, o19x6023,
    o19x6316,
   o19x3966])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0037 : Tree := (.leaf [o19x6023,o19x6028,o19x6142,o19x6167])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0038 : Tree := (.leaf [o19x6199,o19x6023,o19x6074])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0039 : Tree := (.leaf
    [o19x6045,o19x6086,o19x3714,o19x6316,o19x6317,o19x3966])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0040 : Tree := (.split [o19x6119, o19x6047, o19x6469,
    o19x3974] q19x10f2_part_0036 q19x10f2_part_0037 q19x10f2_part_0038 q19x10f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0041 : Tree := (.split [o19x3461, o19x6151, o19x3404,
    o19x6052, o19x3405, o19x3452, o19x3489, o19x3410,
   o19x6152, o19x6065, o19x4145, o19x6433, o19x4127, o19x6467, o19x3456, o19x3548, o19x6030,
   o19x6510, o19x6076, o19x6473, o19x6034, o19x3657, o19x6511, o19x6314, o19x6468, o19x6040,
   o19x3987, o19x3541] q19x10f2_part_0025 q19x10f2_part_0030 q19x10f2_part_0035 q19x10f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0042 : Tree := (.leaf [o19x6467, o19x3966, o19x4067,
    o19x6066, o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0043 : Tree := (.leaf [o19x6467,o19x3456,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0044 : Tree := (.leaf [o19x3933,o19x4022,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0045 : Tree := (.leaf [o19x3933,o19x4022,o19x3966,o19x4067])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0046 : Tree := (.split [o19x6199, o19x3714, o19x3796,
    o19x6047, o19x3410,
   o19x6152, o19x4145, o19x6433, o19x4127, o19x6317, o19x6030, o19x6510, o19x6314, o19x6468]
    q19x10f2_part_0042 q19x10f2_part_0043 q19x10f2_part_0044 q19x10f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0047 : Tree := (.leaf [o19x3550, o19x6199,
   o19x3570, o19x6030, o19x6511, o19x6314, o19x4066, o19x6040])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0048 : Tree := (.leaf
    [o19x3550,o19x3570,o19x6030,o19x6314,o19x6102,o19x6040])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0049 : Tree := (.leaf
    [o19x3550,o19x6236,o19x6199,o19x3570,o19x4022,o19x6314,o19x6442])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0050 : Tree := (.leaf
    [o19x3550,o19x6199,o19x3570,o19x6047,o19x4022,o19x6317,o19x6442])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0051 : Tree := (.split [o19x3714, o19x3410, o19x6152,
    o19x6065, o19x4145, o19x6433, o19x4127, o19x6142,
   o19x4006, o19x6266, o19x3456, o19x6510, o19x3541, o19x6134] q19x10f2_part_0047 q19x10f2_part_0048
    q19x10f2_part_0049 q19x10f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0052 : Tree := (.leaf [o19x3410, o19x4145, o19x4127,
   o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0053 : Tree := (.leaf [o19x3410,o19x4145,o19x4127,o19x3541])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0054 : Tree := (.leaf [o19x3997,o19x6512])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0055 : Tree := (.leaf [o19x3997,o19x6512])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0056 : Tree := (.split [o19x6236, o19x6226, o19x6210,
    o19x6199, o19x3796, o19x4037, o19x4022, o19x6142,
   o19x6322, o19x3993, o19x4042, o19x6442, o19x3560] q19x10f2_part_0052 q19x10f2_part_0053
    q19x10f2_part_0054 q19x10f2_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0057 : Tree := (.leaf [o19x6030, o19x3966])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0059 : Tree := (.leaf [o19x3997])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0060 : Tree := (.leaf [o19x3966,o19x4067])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0061 : Tree := (.split [o19x6045, o19x6226, o19x6210,
    o19x3982, o19x3714, o19x3796, o19x4037, o19x4022,
   o19x4127, o19x6317, o19x6512, o19x6427, o19x6442] q19x10f2_part_0057 q19x10f2_part_0058
    q19x10f2_part_0059 q19x10f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0062 : Tree := (.split [o19x3461, o19x3404, o19x6052,
    o19x3369, o19x6213, o19x3881, o19x4040, o19x6233,
   o19x6316, o19x3548, o19x3596, o19x4210, o19x6473, o19x6469, o19x3974, o19x3657, o19x6268,
   o19x3987, o19x3989, o19x3981] q19x10f2_part_0046 q19x10f2_part_0051 q19x10f2_part_0056
    q19x10f2_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0063 : Tree := (.leaf [o19x3931])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0064 : Tree := (.leaf [o19x6152])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0065 : Tree := (.leaf [o19x4050,o19x6292])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0066 : Tree := (.leaf [o19x4004,o19x6292])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0067 : Tree := (.split [o19x3461, o19x6086, o19x3739,
    o19x6498, o19x3369, o19x6358, o19x6030,
   o19x3596, o19x6471, o19x6427, o19x3526, o19x6066] q19x10f2_part_0063 q19x10f2_part_0064
    q19x10f2_part_0065 q19x10f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0068 : Tree := (.leaf [o19x6152])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0069 : Tree := (.leaf [o19x4040])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0070 : Tree := (.leaf [o19x4040])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0071 : Tree := (.leaf [o19x4040])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0072 : Tree := (.split [o19x3461, o19x6086, o19x3369,
    o19x6358, o19x3548, o19x6317, o19x6030, o19x3596,
   o19x6471, o19x6427, o19x6066] q19x10f2_part_0068 q19x10f2_part_0069 q19x10f2_part_0070
    q19x10f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0073 : Tree := (.leaf [o19x6358, o19x6471, o19x6066])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0074 : Tree := (.leaf [o19x6210,o19x6471,o19x6513,o19x3981])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0075 : Tree := (.leaf [o19x4004,o19x6210])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0076 : Tree := (.leaf [o19x4004,o19x6210,o19x6513])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0077 : Tree := (.split [o19x3461, o19x4050, o19x6265,
    o19x6211, o19x3369, o19x4040, o19x4052, o19x3548,
   o19x3596, o19x6442] q19x10f2_part_0073 q19x10f2_part_0074 q19x10f2_part_0075 q19x10f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0078 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0079 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0080 : Tree := (.leaf [o19x3880,o19x6442])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0081 : Tree := (.leaf [o19x3880,o19x6442])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0082 : Tree := (.split [o19x4004, o19x4050, o19x3739,
    o19x4051, o19x6239, o19x4040, o19x6292, o19x4052,
   o19x6030, o19x6471, o19x3993, o19x6410, o19x6066, o19x6513] q19x10f2_part_0078 q19x10f2_part_0079
    q19x10f2_part_0080 q19x10f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0083 : Tree := (.split [o19x6045, o19x6052, o19x3982,
    o19x3714, o19x3796, o19x6047, o19x6022, o19x3933,
   o19x6213, o19x3412, o19x3372, o19x3881, o19x3374, o19x4127, o19x6215, o19x6316, o19x6428,
   o19x3966, o19x6469, o19x4067, o19x3974, o19x6420, o19x6268, o19x6244, o19x6468, o19x3485,
   o19x3446] q19x10f2_part_0067 q19x10f2_part_0072 q19x10f2_part_0077 q19x10f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0084 : Tree := (.split [o19x6044, o19x3400, o19x6161,
    o19x6063, o19x6046, o19x3406, o19x6228,
    o19x3702, o19x3408, o19x3494, o19x3411, o19x3413, o19x3956, o19x6278, o19x3373, o19x6307,
    o19x3959, o19x3445, o19x6048, o19x3427, o19x6077, o19x6078, o19x6172, o19x3430, o19x3963,
    o19x6311, o19x3542, o19x3737, o19x6177, o19x6043, o19x6313] q19x10f2_part_0020
    q19x10f2_part_0041 q19x10f2_part_0062 q19x10f2_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0085 : Tree := (.leaf [o19x6030, o19x6313])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0086 : Tree := (.leaf [o19x6030])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0087 : Tree := (.leaf [o19x3714])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0088 : Tree := (.leaf [o19x6213,o19x6030])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0089 : Tree := (.split [o19x3400, o19x3405, o19x6119,
    o19x3411,
   o19x3639, o19x3692, o19x6468] q19x10f2_part_0085 q19x10f2_part_0086 q19x10f2_part_0087
    q19x10f2_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0090 : Tree := (.leaf [o19x6468])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0091 : Tree := (.leaf [o19x3670,o19x6468])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0092 : Tree := (.leaf [o19x3670])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0093 : Tree := (.leaf [o19x6468])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0094 : Tree := (.split [o19x3405, o19x3714, o19x3639,
    o19x6101, o19x6170, o19x3692, o19x3693, o19x6093] q19x10f2_part_0090 q19x10f2_part_0091
    q19x10f2_part_0092 q19x10f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0095 : Tree := (.leaf [o19x3405, o19x6170,
   o19x3693, o19x6468])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0096 : Tree := (.leaf [o19x6168,o19x3693])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0097 : Tree := (.leaf [o19x6168,o19x6213])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0098 : Tree := (.leaf [o19x3693,o19x6468,o19x3981])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0099 : Tree := (.split [o19x6236, o19x3572, o19x3639,
    o19x6101, o19x3692, o19x6093] q19x10f2_part_0095 q19x10f2_part_0096 q19x10f2_part_0097
    q19x10f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0100 : Tree := (.leaf [o19x3405,o19x6030,o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0101 : Tree := (.leaf [o19x3405,o19x3692])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0102 : Tree := (.leaf [o19x3692,o19x3981])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0103 : Tree := (.leaf [o19x3405,o19x6030,o19x3981])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0104 : Tree := (.split
    [o19x3400,o19x3714,o19x3639,o19x6213,o19x6468] q19x10f2_part_0100 q19x10f2_part_0101
    q19x10f2_part_0102 q19x10f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0105 : Tree := (.split [o19x6044, o19x3550,
   o19x6161, o19x3570, o19x3452, o19x3407, o19x6141, o19x3410, o19x6152, o19x6023, o19x6055,
   o19x4145, o19x6028, o19x3722, o19x6149, o19x6076, o19x3445, o19x6077, o19x6078, o19x4015,
   o19x6040, o19x6312, o19x3541, o19x6134] q19x10f2_part_0089 q19x10f2_part_0094 q19x10f2_part_0099
    q19x10f2_part_0104)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0107 : Tree := (.leaf [o19x6252])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0108 : Tree := (.leaf [o19x6252])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0110 : Tree := (.split [o19x6044, o19x6168, o19x6028]
    q19x10f2_part_0106 q19x10f2_part_0107 q19x10f2_part_0108 q19x10f2_part_0109)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0111 : Tree := (.leaf [o19x6086,o19x6106])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0112 : Tree := (.leaf [o19x6086,o19x6106])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0113 : Tree := (.leaf [o19x4041])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0115 : Tree := (.split [o19x6168,o19x6252,o19x6028,o19x4111]
    q19x10f2_part_0111 q19x10f2_part_0112 q19x10f2_part_0113 q19x10f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0116 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0117 : Tree := (.leaf [o19x4041])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0118 : Tree := (.leaf [o19x4041])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0119 : Tree := (.leaf [o19x4041])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0120 : Tree := (.split [o19x6168,o19x6252,o19x4111,o19x4020]
    q19x10f2_part_0116 q19x10f2_part_0117 q19x10f2_part_0118 q19x10f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0121 : Tree := (.leaf [o19x6044,o19x6168,o19x6252,o19x6028])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0122 : Tree := (.split [o19x3545, o19x3983, o19x6236,
    o19x3679, o19x6099, o19x6100, o19x3452, o19x3572,
   o19x3410, o19x3670, o19x6107, o19x6152, o19x3639, o19x6101, o19x3695, o19x6055, o19x4145,
   o19x6170, o19x6143, o19x6116, o19x3539, o19x6149, o19x6156, o19x3693, o19x6093, o19x6078,
   o19x6040, o19x6312, o19x3541, o19x6134] q19x10f2_part_0110 q19x10f2_part_0115 q19x10f2_part_0120
    q19x10f2_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0123 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0124 : Tree := (.leaf [o19x4041])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0125 : Tree := (.leaf [o19x4041])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0126 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0127 : Tree := (.split [o19x6213, o19x3390, o19x6078]
    q19x10f2_part_0123 q19x10f2_part_0124 q19x10f2_part_0125 q19x10f2_part_0126)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0128 : Tree := (.leaf [o19x6078])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0129 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0130 : Tree := (.leaf [o19x6233])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0131 : Tree := (.leaf [o19x6233])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0132 : Tree := (.split [o19x4041,o19x3390]
    q19x10f2_part_0128 q19x10f2_part_0129 q19x10f2_part_0130 q19x10f2_part_0131)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0133 : Tree := (.leaf [o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0134 : Tree := (.leaf [o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0135 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0136 : Tree := (.leaf [o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0137 : Tree := (.split [o19x4041,o19x6233]
    q19x10f2_part_0133 q19x10f2_part_0134 q19x10f2_part_0135 q19x10f2_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0138 : Tree := (.leaf [o19x4041,o19x6233,o19x3390])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0139 : Tree := (.split [o19x6168, o19x3545, o19x3983,
    o19x6272, o19x3997, o19x6236, o19x3572, o19x3818,
   o19x6503, o19x6442, o19x6134] q19x10f2_part_0127 q19x10f2_part_0132 q19x10f2_part_0137
    q19x10f2_part_0138)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0140 : Tree := (.leaf [o19x3411, o19x3639, o19x6028,
    o19x6266])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0141 : Tree := (.leaf [o19x3639,o19x6028])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0142 : Tree := (.leaf [o19x6266,o19x6442,o19x6495])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0143 : Tree := (.leaf [o19x3411,o19x6266,o19x6442,o19x6043])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0144 : Tree := (.split [o19x3550, o19x3570, o19x3407,
    o19x3410,
   o19x6152, o19x4145, o19x3974, o19x6077, o19x6468, o19x4015, o19x6102, o19x6040, o19x6245,
   o19x3541, o19x6134] q19x10f2_part_0140 q19x10f2_part_0141 q19x10f2_part_0142 q19x10f2_part_0143)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0145 : Tree := (.leaf [o19x3407, o19x4015])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0146 : Tree := (.leaf [o19x6168,o19x6252])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0147 : Tree := (.leaf [o19x6168,o19x3997])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0148 : Tree := (.leaf [o19x6168,o19x3997])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0149 : Tree := (.split [o19x3545, o19x6287, o19x3570,
    o19x3818, o19x3410, o19x6152, o19x3639, o19x4145,
   o19x6156, o19x6442, o19x6495, o19x6040, o19x6134] q19x10f2_part_0145 q19x10f2_part_0146
    q19x10f2_part_0147 q19x10f2_part_0148)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0150 : Tree := (.leaf
    [o19x6168,o19x3997,o19x3818,o19x4037,o19x6233])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0151 : Tree := (.leaf [o19x3411, o19x4145, o19x4127])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0152 : Tree := (.leaf [o19x3550,o19x6240,o19x4030,o19x6077])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0153 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0154 : Tree := (.leaf [o19x6226,o19x3796,o19x3411,o19x6484])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0155 : Tree := (.split [o19x3997, o19x6210, o19x6287,
    o19x3407, o19x4037, o19x6266, o19x3993, o19x6442,
   o19x6245] q19x10f2_part_0151 q19x10f2_part_0152 q19x10f2_part_0153 q19x10f2_part_0154)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0156 : Tree := (.split [o19x6044, o19x6272, o19x6161,
    o19x6236, o19x6213, o19x6025, o19x6215, o19x3990,
   o19x6076, o19x3445, o19x6312, o19x3981] q19x10f2_part_0144 q19x10f2_part_0149 q19x10f2_part_0150
    q19x10f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0157 : Tree := (.split [o19x3461, o19x3641, o19x6063,
    o19x6151, o19x6098, o19x6208, o19x6052, o19x3489,
   o19x3687, o19x6074, o19x6142, o19x4006, o19x3456, o19x3548, o19x3522, o19x6154, o19x6337,
   o19x3973, o19x6514, o19x6322, o19x4009, o19x4010, o19x6164, o19x6163, o19x4210, o19x6515,
   o19x6308, o19x3657, o19x3425, o19x4012, o19x3987, o19x6167] q19x10f2_part_0105 q19x10f2_part_0122
    q19x10f2_part_0139 q19x10f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0158 : Tree := (.leaf [o19x3796, o19x3489, o19x6228,
    o19x3411, o19x4042])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0159 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0160 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0161 : Tree := (.leaf [o19x3796,o19x6228,o19x3411,o19x4042])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0162 : Tree := (.split [o19x6044,
   o19x3461, o19x3641, o19x6151, o19x6079, o19x3408, o19x4040, o19x6316, o19x3548]
    q19x10f2_part_0158 q19x10f2_part_0159 q19x10f2_part_0160 q19x10f2_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0163 : Tree := (.leaf [o19x6044,o19x6168,o19x6063])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0164 : Tree := (.leaf [o19x6079, o19x3489, o19x6316])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0165 : Tree := (.leaf [o19x6168,o19x6275,o19x3410])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0166 : Tree := (.leaf
    [o19x6253,o19x3489,o19x6275,o19x3410,o19x4109,o19x6060])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0167 : Tree := (.leaf [o19x6253,o19x6316,o19x6262])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0168 : Tree := (.split [o19x3461, o19x4041, o19x6270,
    o19x3641, o19x6098, o19x6493, o19x6227, o19x6277,
   o19x3661, o19x6256, o19x4008] q19x10f2_part_0164 q19x10f2_part_0165 q19x10f2_part_0166
    q19x10f2_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0169 : Tree := (.leaf [o19x3641,
   o19x6248, o19x6079, o19x6339])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0170 : Tree := (.leaf [o19x6270,o19x3641,o19x6098,o19x6079])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0171 : Tree := (.leaf [o19x3847,o19x6270,o19x6253,o19x6248])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0172 : Tree := (.leaf
    [o19x3847,o19x6270,o19x6253,o19x6248,o19x6339])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0173 : Tree := (.split [o19x3461, o19x4041, o19x6052,
    o19x6493, o19x6232, o19x3406, o19x3796, o19x6237,
   o19x3494, o19x4040, o19x6316, o19x6256, o19x6336, o19x4042, o19x6080] q19x10f2_part_0169
    q19x10f2_part_0170 q19x10f2_part_0171 q19x10f2_part_0172)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0174 : Tree := (.split [o19x6161, o19x6209, o19x3980,
    o19x6210, o19x6071, o19x4037, o19x6327, o19x3690,
   o19x3881, o19x6074, o19x6142, o19x6266, o19x3975, o19x3894, o19x3443, o19x6220, o19x6164,
   o19x3990, o19x3703, o19x4131, o19x6221, o19x6515, o19x3691, o19x3424, o19x6484, o19x6268,
   o19x6114, o19x4038, o19x6442, o19x6159, o19x3987, o19x3542, o19x6167] q19x10f2_part_0162
    q19x10f2_part_0163 q19x10f2_part_0168 q19x10f2_part_0173)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0175 : Tree := (.leaf [o19x6168, o19x3545, o19x3461,
    o19x4041, o19x6063, o19x6098, o19x6064, o19x3489,
   o19x6074, o19x6142, o19x3975, o19x4185, o19x4044])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0176 : Tree := (.leaf [o19x3877, o19x3489, o19x3691])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0177 : Tree := (.leaf [o19x6168,o19x3545])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0178 : Tree := (.leaf [o19x3545,o19x3489])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0179 : Tree := (.leaf [o19x3550,o19x3877,o19x6501])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0180 : Tree := (.split [o19x6098,
   o19x6253, o19x3980, o19x4109, o19x6074, o19x3835, o19x3990, o19x6060, o19x4038, o19x4062,
   o19x6455] q19x10f2_part_0176 q19x10f2_part_0177 q19x10f2_part_0178 q19x10f2_part_0179)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0181 : Tree := (.leaf
    [o19x3545,o19x6063,o19x3489,o19x3410,o19x6308])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0183 : Tree := (.leaf [o19x6063])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0184 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0185 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0186 : Tree := (.split [o19x3545,o19x3939,o19x3489,o19x3835]
    q19x10f2_part_0182 q19x10f2_part_0183 q19x10f2_part_0184 q19x10f2_part_0185)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0187 : Tree := (.leaf [o19x3847, o19x3980, o19x6493])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0188 : Tree := (.leaf [o19x3939])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0189 : Tree := (.leaf [o19x3847])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0190 : Tree := (.leaf [o19x3847,o19x6248])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0191 : Tree := (.split [o19x3550, o19x3877, o19x3835,
    o19x6501, o19x6060, o19x4062, o19x3931, o19x6225] q19x10f2_part_0187 q19x10f2_part_0188
    q19x10f2_part_0189 q19x10f2_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0192 : Tree := (.split [o19x3461, o19x4041, o19x6270,
    o19x6209, o19x6227, o19x6275, o19x6237, o19x6238,
   o19x6273, o19x4037, o19x3494, o19x3670, o19x6107, o19x6506, o19x6277, o19x3690, o19x3946,
   o19x3947, o19x3881, o19x6142, o19x3975, o19x6449, o19x6256, o19x4008, o19x6329, o19x4198,
   o19x6258, o19x6517, o19x6268, o19x4107, o19x4044, o19x4043, o19x3890] q19x10f2_part_0180
    q19x10f2_part_0181 q19x10f2_part_0186 q19x10f2_part_0191)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0193 : Tree := (.leaf [o19x6336])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0194 : Tree := (.leaf [o19x6107,o19x6277])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0195 : Tree := (.leaf [o19x6107,o19x6277,o19x3661])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0196 : Tree := (.leaf [o19x3797,o19x6336])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0197 : Tree := (.split [o19x3847,
   o19x6270, o19x6248, o19x3406, o19x6339] q19x10f2_part_0193 q19x10f2_part_0194 q19x10f2_part_0195
    q19x10f2_part_0196)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0198 : Tree := (.leaf [o19x3847, o19x6098,
   o19x6248])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0199 : Tree := (.leaf
    [o19x6098,o19x6275,o19x4109,o19x3691,o19x6060])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0200 : Tree := (.leaf [o19x3847,o19x6098,o19x4109,o19x6499])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0201 : Tree := (.leaf [o19x3847,o19x6248,o19x3406,o19x6499])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0202 : Tree := (.split [o19x6270, o19x3877, o19x6107,
    o19x6277, o19x3661, o19x4008] q19x10f2_part_0198 q19x10f2_part_0199 q19x10f2_part_0200
    q19x10f2_part_0201)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0205 : Tree := (.leaf [o19x3550])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0207 : Tree := (.split
    [o19x3847,o19x6270,o19x6248,o19x6107,o19x3799,o19x6277,o19x6499,o19x6505] q19x10f2_part_0203
    q19x10f2_part_0204 q19x10f2_part_0205 q19x10f2_part_0206)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0209 : Tree := (.leaf [o19x3661,o19x3779])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0210 : Tree := (.leaf [o19x3799])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0211 : Tree := (.leaf [o19x3799])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0212 : Tree := (.split
    [o19x3847,o19x6270,o19x6248,o19x3406,o19x3797,o19x6339] q19x10f2_part_0208 q19x10f2_part_0209
    q19x10f2_part_0210 q19x10f2_part_0211)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0213 : Tree := (.split [o19x3461, o19x4041, o19x6161,
    o19x6253, o19x6209, o19x3980, o19x6493, o19x6210,
   o19x6232, o19x3796, o19x6237, o19x6212, o19x4037, o19x3494, o19x3690, o19x3946, o19x3881,
   o19x3802, o19x6266, o19x6256, o19x4198, o19x3990, o19x6517, o19x6268, o19x6262, o19x4044,
   o19x6442, o19x4062, o19x3931, o19x6225, o19x6492, o19x3542, o19x3890] q19x10f2_part_0197
    q19x10f2_part_0202 q19x10f2_part_0207 q19x10f2_part_0212)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0214 : Tree := (.split [o19x3983, o19x6272, o19x3694,
    o19x3997, o19x6208, o19x6236, o19x6226, o19x6265,
   o19x6067, o19x6287, o19x6105, o19x4022, o19x6165, o19x3687, o19x6132, o19x6233, o19x4006,
   o19x6488, o19x4013, o19x3996, o19x3965, o19x6218, o19x3993, o19x4060, o19x6260, o19x3551,
   o19x6283, o19x3438, o19x3888, o19x3431, o19x6516, o19x6311, o19x6326, o19x6160, o19x3981]
    q19x10f2_part_0174 q19x10f2_part_0175 q19x10f2_part_0192 q19x10f2_part_0213)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0215 : Tree := (.leaf [o19x3372])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0216 : Tree := (.leaf [o19x3372])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0218 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0219 : Tree := (.split [o19x6044, o19x6471, o19x6513]
    q19x10f2_part_0215 q19x10f2_part_0216 q19x10f2_part_0217 q19x10f2_part_0218)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0220 : Tree := (.leaf [o19x6044,o19x3372,o19x3643,o19x6513])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0221 : Tree := (.leaf [o19x6044,o19x3372,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0222 : Tree := (.leaf [o19x3997,o19x6493,o19x6419,o19x3643])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0223 : Tree := (.leaf [o19x6044,o19x6419,o19x6513])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0224 : Tree := (.split [o19x6052,o19x6046,o19x6159]
    q19x10f2_part_0220 q19x10f2_part_0221 q19x10f2_part_0222 q19x10f2_part_0223)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0225 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0226 : Tree := (.leaf [o19x6052,o19x6236,o19x3808])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0227 : Tree := (.leaf [o19x3847,o19x6236,o19x4174,o19x3808])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0228 : Tree := (.leaf [o19x6044,o19x3847])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0229 : Tree := (.split [o19x3825,o19x6493,o19x6419]
    q19x10f2_part_0225 q19x10f2_part_0226 q19x10f2_part_0227 q19x10f2_part_0228)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0232 : Tree := (.leaf [o19x3847])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0233 : Tree := (.leaf [o19x3847])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0234 : Tree := (.split [o19x6044,o19x6419,o19x6513]
    q19x10f2_part_0230 q19x10f2_part_0231 q19x10f2_part_0232 q19x10f2_part_0233)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0235 : Tree := (.split [o19x3400, o19x4004, o19x4050,
    o19x6063, o19x6045, o19x6226, o19x3982, o19x6228,
   o19x3408, o19x6211, o19x6022, o19x6182, o19x6025, o19x3880, o19x3998, o19x4051, o19x4052,
   o19x3975, o19x6428, o19x4053, o19x3966, o19x3990, o19x6230, o19x4067, o19x6309, o19x6043]
    q19x10f2_part_0219 q19x10f2_part_0224 q19x10f2_part_0229 q19x10f2_part_0234)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0236 : Tree := (.leaf [o19x6044, o19x3966, o19x4067])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0237 : Tree := (.leaf [o19x6044,o19x6077,o19x6172])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0238 : Tree := (.leaf [o19x6044])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0239 : Tree := (.leaf [o19x4004,o19x4050,o19x3966])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0240 : Tree := (.split [o19x3694, o19x6063, o19x6045,
   o19x6052, o19x6046, o19x3982, o19x3408, o19x6211, o19x3373, o19x4052, o19x6512, o19x6048,
   o19x6309] q19x10f2_part_0236 q19x10f2_part_0237 q19x10f2_part_0238 q19x10f2_part_0239)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0241 : Tree := (.leaf [o19x6199, o19x6172])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0242 : Tree := (.leaf [o19x6484,o19x6172])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0243 : Tree := (.leaf [o19x6484])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0244 : Tree := (.leaf [o19x6199,o19x4052])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0245 : Tree := (.split [o19x6044, o19x3400, o19x3461,
    o19x6151, o19x6052, o19x6079, o19x3408, o19x6142,
   o19x6512, o19x6042, o19x3987] q19x10f2_part_0241 q19x10f2_part_0242 q19x10f2_part_0243
    q19x10f2_part_0244)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0246 : Tree := (.leaf [o19x3400, o19x6045, o19x6079,
    o19x6048])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0247 : Tree := (.leaf [o19x3641,o19x6209,o19x6079,o19x6048])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0248 : Tree := (.leaf [o19x3847,o19x6253,o19x6209,o19x3797])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0249 : Tree := (.leaf
    [o19x3847,o19x6253,o19x6209,o19x3954,o19x3982,o19x3797,o19x6048])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0250 : Tree := (.split [o19x3694, o19x3825, o19x6248,
    o19x6052, o19x6132, o19x4052, o19x3996, o19x4053,
   o19x6512, o19x6230] q19x10f2_part_0246 q19x10f2_part_0247 q19x10f2_part_0248 q19x10f2_part_0249)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0251 : Tree := (.leaf [o19x4004, o19x3694, o19x6052,
    o19x3966, o19x6419])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0252 : Tree := (.leaf [o19x3694,o19x6052,o19x6132])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0253 : Tree := (.leaf
    [o19x3847,o19x3694,o19x6052,o19x6419,o19x6518])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0254 : Tree := (.leaf [o19x3847,o19x4004,o19x6419,o19x3808])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0255 : Tree := (.split [o19x3825, o19x6045, o19x6248,
    o19x6236, o19x6493, o19x3954, o19x3982, o19x6182,
   o19x3880, o19x4051, o19x4052, o19x3996, o19x4053, o19x6230, o19x6048, o19x6077, o19x3821]
    q19x10f2_part_0251 q19x10f2_part_0252 q19x10f2_part_0253 q19x10f2_part_0254)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0256 : Tree := (.split [o19x3561, o19x6272, o19x3997,
    o19x6208, o19x6226, o19x6067, o19x6228, o19x6022,
   o19x6105, o19x6025, o19x3956, o19x6074, o19x6266, o19x3975, o19x3376, o19x4059, o19x3990,
   o19x6244, o19x4064, o19x6159, o19x4065, o19x3981] q19x10f2_part_0240 q19x10f2_part_0245
    q19x10f2_part_0250 q19x10f2_part_0255)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0257 : Tree := (.leaf [o19x4004, o19x4050])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0258 : Tree := (.leaf [o19x3694,o19x6045,o19x6074])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0259 : Tree := (.leaf [o19x4004,o19x3694,o19x4050])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0260 : Tree := (.leaf [o19x4004,o19x4050])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0261 : Tree := (.split [o19x3561, o19x6272, o19x3954,
    o19x3982, o19x6228, o19x6022, o19x6182,
   o19x6025, o19x3956, o19x6419, o19x6518, o19x6520, o19x3425, o19x3808, o19x6244, o19x4064]
    q19x10f2_part_0257 q19x10f2_part_0258 q19x10f2_part_0259 q19x10f2_part_0260)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0262 : Tree := (.leaf [o19x3954, o19x3982, o19x6182,
    o19x6419, o19x3425])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0263 : Tree := (.leaf [o19x3461,o19x3802,o19x6262])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0264 : Tree := (.leaf
    [o19x3461,o19x3877,o19x3946,o19x3802,o19x6262])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0265 : Tree := (.leaf
    [o19x3954,o19x3982,o19x6182,o19x3946,o19x6419,o19x6262])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0266 : Tree := (.split [o19x3561, o19x6272, o19x3694,
    o19x6209, o19x6232, o19x6237, o19x6105, o19x6132,
   o19x6074, o19x3703] q19x10f2_part_0262 q19x10f2_part_0263 q19x10f2_part_0264 q19x10f2_part_0265)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0267 : Tree := (.leaf [o19x6219])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0268 : Tree := (.leaf [o19x6499])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0269 : Tree := (.leaf [o19x6235,o19x6206])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0270 : Tree := (.leaf [o19x6206,o19x6207])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0271 : Tree := (.split [o19x3461, o19x6272, o19x6209,
    o19x3954, o19x6232, o19x3946, o19x3802, o19x6518,
   o19x6262] q19x10f2_part_0267 q19x10f2_part_0268 q19x10f2_part_0269 q19x10f2_part_0270)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0272 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0273 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0274 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0275 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0276 : Tree := (.split [o19x6206, o19x3561, o19x4004,
    o19x4050, o19x3954, o19x3982, o19x6232, o19x6237,
   o19x6022, o19x3956, o19x6234] q19x10f2_part_0272 q19x10f2_part_0273 q19x10f2_part_0274
    q19x10f2_part_0275)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0277 : Tree := (.split [o19x3847, o19x3997, o19x6208,
    o19x6253, o19x6248, o19x6236, o19x6226, o19x3814,
   o19x6254, o19x6493, o19x3797, o19x3880, o19x4052, o19x6266, o19x4013, o19x3996, o19x4198,
   o19x3990, o19x6230, o19x6036, o19x6339, o19x3821, o19x6224, o19x6159, o19x6519, o19x6491,
   o19x6225] q19x10f2_part_0261 q19x10f2_part_0266 q19x10f2_part_0271 q19x10f2_part_0276)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0278 : Tree := (.leaf [o19x6044, o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0279 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0280 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0281 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0282 : Tree := (.leaf [o19x3400])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0283 : Tree := (.split
    [o19x3561,o19x3997,o19x6253,o19x6236,o19x6025,o19x4009,o19x6159] q19x10f2_part_0279
    q19x10f2_part_0280 q19x10f2_part_0281 q19x10f2_part_0282)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0284 : Tree := (.leaf [o19x3917,o19x4009])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0285 : Tree := (.leaf [o19x6232,o19x3917])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0286 : Tree := (.leaf [o19x6232,o19x3917,o19x6234])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0287 : Tree := (.leaf [o19x3917])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0288 : Tree := (.split
    [o19x6206,o19x3561,o19x3997,o19x6191,o19x6159] q19x10f2_part_0284 q19x10f2_part_0285
    q19x10f2_part_0286 q19x10f2_part_0287)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0289 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0290 : Tree := (.split [o19x3847, o19x4004, o19x4050,
    o19x6045, o19x6208, o19x6248, o19x6226, o19x6493,
   o19x3954, o19x3982, o19x6228, o19x6022, o19x6182, o19x3547, o19x3880, o19x3998, o19x4051,
   o19x4052, o19x6521, o19x4013, o19x6522, o19x4053, o19x4173, o19x4174, o19x3990, o19x6419,
   o19x6230, o19x6494, o19x3808, o19x6302, o19x6224, o19x4064, o19x6263, o19x6225]
    q19x10f2_part_0278 q19x10f2_part_0283 q19x10f2_part_0288 q19x10f2_part_0289)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0291 : Tree := (.split [o19x6333, o19x6051, o19x6161,
    o19x6265, o19x3980, o19x6210, o19x6334, o19x4031,
   o19x3714, o19x3406, o19x3796, o19x6212, o19x4037, o19x3494, o19x3411, o19x6229, o19x3933,
   o19x4022, o19x6327, o19x3690, o19x6320, o19x6278, o19x3999, o19x3881, o19x4040, o19x6233,
   o19x4006, o19x6316, o19x3548, o19x6317, o19x6255, o19x6154, o19x6335, o19x3894, o19x4138,
   o19x6336, o19x3993, o19x6080, o19x6283, o19x6268, o19x6442, o19x3430, o19x3963, o19x3542]
    q19x10f2_part_0235 q19x10f2_part_0256 q19x10f2_part_0277 q19x10f2_part_0290)
/-- Generated certificate helper. -/
noncomputable def q19x10f2_part_0292 : Tree := (.split [] q19x10f2_part_0084
    q19x10f2_part_0157 q19x10f2_part_0214 q19x10f2_part_0291)

/-- Generated certificate tree. -/
noncomputable def q19x10f2 : Tree := q19x10f2_part_0292
theorem okq19x10f2 : (covered 19 dirs19 (5, 2, 5) (0, 1, 0) (1, 0, 1) q19x10f2 |||
  (sunMask% [
      "2z18/404z11/1z34/1z132/4z192/10008004z329/20500000000214140000008z111/1z214/4z",
      "49/5008z508/4904800004z493/b4440000000901000822888000000001z23/4z36/1042300000",
      "08000000001008000000002z14/88068910001400a004000488000000020004z70/22z167/808z",
      "11/dz18/2z13/248z10/2a055400800080100002az11/508z64/20008002z36/88001z18/21z16",
      "4/1z27/40004z11/102400000000010000000016000000018z27/204z10/1z37/4z72/1z19/1z1",
      "19/2z181/18z159/2040000000001z35/8z19/44000000014z59/808z25/180000000002z228/2",
      "z111/81000000002z10/80000005000000006000"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
