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


/-- Subdivision tree `q19x10f1` for the tripleq19x10face1 case. -/
noncomputable def q19x10f1_part_0000 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0001 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0002 : Tree := (.leaf [o19x6159])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0003 : Tree := (.leaf [o19x3690,o19x6159])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0004 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0005 : Tree := (.split [o19x6235, o19x6232, o19x6237,
    o19x4220, o19x6233, o19x4138, o19x4198, o19x6234] q19x10f1_part_0001 q19x10f1_part_0002
    q19x10f1_part_0003 q19x10f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0006 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0007 : Tree := (.leaf [o19x4220])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0008 : Tree := (.leaf [o19x4220])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0009 : Tree := (.leaf [o19x4220])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0010 : Tree := (.split
    [o19x6333,o19x3997,o19x6232,o19x6022,o19x3690,o19x4138,o19x6234,o19x6159] q19x10f1_part_0006
    q19x10f1_part_0007 q19x10f1_part_0008 q19x10f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0011 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0012 : Tree := (.split [o19x4050, o19x6248, o19x6226,
    o19x6265, o19x3980, o19x6493, o19x6452, o19x3954, o19x3982,
    o19x6191, o19x3406, o19x3917, o19x4037, o19x3411, o19x6229, o19x3547, o19x3956, o19x4051,
    o19x3999, o19x3881, o19x4040, o19x4052, o19x4006, o19x4173, o19x4014, o19x6230, o19x3900,
    o19x6494, o19x6495, o19x3846, o19x3963, o19x6263] q19x10f1_part_0000 q19x10f1_part_0005
    q19x10f1_part_0010 q19x10f1_part_0011)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0013 : Tree := (.leaf [o19x6242, o19x3924])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0014 : Tree := (.leaf [o19x6242,o19x3795,o19x3802])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0015 : Tree := (.leaf [o19x3461,o19x3802,o19x4006])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0016 : Tree := (.leaf [o19x3450,o19x3924])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0017 : Tree := (.split [o19x6253, o19x6191, o19x6232,
    o19x3406, o19x3917, o19x4037,
   o19x3881, o19x4040, o19x3554, o19x4198, o19x6461, o19x4132, o19x3963, o19x3989]
    q19x10f1_part_0013 q19x10f1_part_0014 q19x10f1_part_0015 q19x10f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0018 : Tree := (.leaf [o19x3924, o19x4198,
   o19x3989])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0019 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0020 : Tree := (.leaf [o19x4198,o19x3989])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0021 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0022 : Tree := (.split [o19x6242, o19x6243, o19x3795,
    o19x6232, o19x3802, o19x3554] q19x10f1_part_0018 q19x10f1_part_0019 q19x10f1_part_0020
    q19x10f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0023 : Tree := (.leaf [o19x4040, o19x4006,
   o19x6245, o19x6326])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0024 : Tree := (.leaf [o19x3795,o19x6246,o19x6245])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0025 : Tree := (.leaf [o19x4040,o19x6266,o19x6245])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0026 : Tree := (.leaf [o19x6242,o19x3795,o19x4040])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0027 : Tree := (.split [o19x3461, o19x6232, o19x3802,
    o19x3554, o19x4198, o19x3989] q19x10f1_part_0023 q19x10f1_part_0024 q19x10f1_part_0025
    q19x10f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0028 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0029 : Tree := (.leaf [o19x6277,o19x3989])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0030 : Tree := (.leaf [o19x3989])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0031 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0032 : Tree := (.split [o19x3450, o19x6243, o19x3795,
    o19x6191, o19x4037, o19x3802, o19x3924, o19x3909] q19x10f1_part_0028 q19x10f1_part_0029
    q19x10f1_part_0030 q19x10f1_part_0031)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0033 : Tree := (.split [o19x6235, o19x3755, o19x6236,
    o19x3793, o19x6237, o19x6238, o19x4220, o19x3947,
   o19x6292, o19x4052, o19x6240, o19x3894, o19x3885, o19x4173, o19x6496, o19x3900, o19x3904,
   o19x6497, o19x6234] q19x10f1_part_0017 q19x10f1_part_0022 q19x10f1_part_0027 q19x10f1_part_0032)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0034 : Tree := (.leaf [o19x6022])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0035 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0036 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0037 : Tree := (.leaf [o19x3917])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0038 : Tree := (.split [o19x4050, o19x3956,
   o19x3999, o19x4013, o19x6336, o19x6230] q19x10f1_part_0034 q19x10f1_part_0035 q19x10f1_part_0036
    q19x10f1_part_0037)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0039 : Tree := (.leaf [o19x4013])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0040 : Tree := (.leaf [o19x4013])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0041 : Tree := (.leaf [o19x4013])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0043 : Tree := (.split [o19x3461,o19x3802,o19x4173]
    q19x10f1_part_0039 q19x10f1_part_0040 q19x10f1_part_0041 q19x10f1_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0044 : Tree := (.leaf [o19x4173])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0045 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0046 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0047 : Tree := (.leaf [o19x4173])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0048 : Tree := (.split [o19x3461,o19x3802,o19x4013]
    q19x10f1_part_0044 q19x10f1_part_0045 q19x10f1_part_0046 q19x10f1_part_0047)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0049 : Tree := (.leaf [o19x3917,o19x3956])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0050 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0051 : Tree := (.leaf [o19x3461])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0052 : Tree := (.leaf [o19x6200,o19x3956])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0053 : Tree := (.split
    [o19x4050,o19x3999,o19x4173,o19x6230,o19x3900] q19x10f1_part_0049 q19x10f1_part_0050
    q19x10f1_part_0051 q19x10f1_part_0052)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0054 : Tree := (.split [o19x6235, o19x6253, o19x6248,
    o19x6236, o19x6226, o19x6254, o19x6493, o19x3954,
   o19x6232, o19x3406, o19x6498, o19x3877, o19x6237, o19x4037, o19x3690, o19x4220, o19x3947,
   o19x3881, o19x4040, o19x6233, o19x4052, o19x4006, o19x3894, o19x3554, o19x4137, o19x4138,
   o19x3885, o19x4198, o19x6461, o19x6234, o19x6323, o19x6159] q19x10f1_part_0038 q19x10f1_part_0043
    q19x10f1_part_0048 q19x10f1_part_0053)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0055 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0056 : Tree := (.split [o19x6206, o19x3847, o19x6207,
    o19x6208, o19x3814, o19x6209, o19x6210,
    o19x4031, o19x3796, o19x4126, o19x6211, o19x6212, o19x3797, o19x3762, o19x3880, o19x3998,
    o19x6214, o19x6215, o19x6216, o19x6488, o19x3895, o19x4168, o19x6489, o19x6217, o19x6219,
    o19x3926, o19x3821, o19x4062, o19x6224, o19x6490, o19x6491, o19x6225, o19x6492]
    q19x10f1_part_0012 q19x10f1_part_0033 q19x10f1_part_0054 q19x10f1_part_0055)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0057 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0058 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0059 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0060 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0062 : Tree := (.split [o19x6235, o19x6270,
   o19x6271, o19x6161, o19x4006, o19x3554] q19x10f1_part_0058 q19x10f1_part_0059 q19x10f1_part_0060
    q19x10f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0063 : Tree := (.leaf [o19x3550,
   o19x4006, o19x3554])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0064 : Tree := (.leaf [o19x3550,o19x6128])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0065 : Tree := (.leaf [o19x3550,o19x6272,o19x6128])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0066 : Tree := (.leaf [o19x3550,o19x6128,o19x3554])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0067 : Tree := (.split [o19x6235, o19x6270, o19x6271,
    o19x3939, o19x6506, o19x6507, o19x4168] q19x10f1_part_0063 q19x10f1_part_0064 q19x10f1_part_0065
    q19x10f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0068 : Tree := (.leaf [o19x3983, o19x6161, o19x3980])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0069 : Tree := (.leaf [o19x3550])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0070 : Tree := (.leaf [o19x3550,o19x6161,o19x3958])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0071 : Tree := (.leaf [o19x3550,o19x6271,o19x6161])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0072 : Tree := (.split [o19x6270, o19x6272, o19x4006,
    o19x6281, o19x6307, o19x4062, o19x6455, o19x3431] q19x10f1_part_0068 q19x10f1_part_0069
    q19x10f1_part_0070 q19x10f1_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0073 : Tree := (.leaf [o19x6206,o19x4040,o19x4006])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0074 : Tree := (.leaf [o19x6270,o19x6506])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0075 : Tree := (.leaf [o19x6270,o19x6506,o19x4006])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0076 : Tree := (.leaf [o19x6206,o19x4006])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0077 : Tree := (.split
    [o19x6235,o19x6271,o19x6161,o19x3406,o19x3554] q19x10f1_part_0073 q19x10f1_part_0074
    q19x10f1_part_0075 q19x10f1_part_0076)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0078 : Tree := (.split [o19x3461, o19x3847, o19x6208,
    o19x6248,
   o19x6236, o19x6209, o19x4037, o19x3797, o19x3494, o19x3690, o19x3946, o19x6233, o19x4052,
   o19x6266, o19x6503, o19x3894, o19x6288, o19x3996, o19x6504, o19x4008, o19x6505, o19x6268,
   o19x6431, o19x4043, o19x6491, o19x3931, o19x6225, o19x6492] q19x10f1_part_0062 q19x10f1_part_0067
    q19x10f1_part_0072 q19x10f1_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0079 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0080 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0081 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0082 : Tree := (.leaf [o19x4085])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0083 : Tree := (.leaf [o19x6272])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0084 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0085 : Tree := (.split [o19x3545, o19x6112, o19x6236,
    o19x3548, o19x6288, o19x6489, o19x4193, o19x6383] q19x10f1_part_0081 q19x10f1_part_0082
    q19x10f1_part_0083 q19x10f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0086 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0087 : Tree := (.split [o19x6168, o19x3461, o19x4041,
    o19x3828, o19x6128, o19x6366, o19x6275, o19x6273,
   o19x6229, o19x6506, o19x6277, o19x6320, o19x3975, o19x6317, o19x6281, o19x6507, o19x6508,
   o19x4171, o19x4187, o19x6460, o19x6291, o19x4029, o19x6455] q19x10f1_part_0079 q19x10f1_part_0080
    q19x10f1_part_0085 q19x10f1_part_0086)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0088 : Tree := (.leaf [o19x3958])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0089 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0090 : Tree := (.leaf [o19x3958])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0092 : Tree := (.split [o19x3847, o19x6248,
   o19x3894, o19x3996, o19x6225] q19x10f1_part_0088 q19x10f1_part_0089 q19x10f1_part_0090
    q19x10f1_part_0091)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0093 : Tree := (.leaf [o19x3847,o19x3894])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0094 : Tree := (.leaf [o19x6168])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0096 : Tree := (.leaf [o19x6168,o19x3894])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0097 : Tree := (.split [o19x3545,o19x3828,o19x6383]
    q19x10f1_part_0093 q19x10f1_part_0094 q19x10f1_part_0095 q19x10f1_part_0096)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0098 : Tree := (.leaf [o19x3847,o19x6225])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0099 : Tree := (.leaf [o19x3828,o19x6383])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0100 : Tree := (.leaf [o19x3828,o19x6383])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0101 : Tree := (.leaf [o19x3847,o19x6383])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0102 : Tree := (.split [o19x3545,o19x3894,o19x3958]
    q19x10f1_part_0098 q19x10f1_part_0099 q19x10f1_part_0100 q19x10f1_part_0101)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0103 : Tree := (.leaf [o19x4168,o19x6225])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0104 : Tree := (.leaf [o19x3545])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0105 : Tree := (.leaf [o19x3545])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0106 : Tree := (.leaf [o19x6271,o19x4168,o19x6225])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0107 : Tree := (.split
    [o19x3847,o19x6248,o19x3894,o19x3996,o19x6291] q19x10f1_part_0103 q19x10f1_part_0104
    q19x10f1_part_0105 q19x10f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0108 : Tree := (.split [o19x3461, o19x4041, o19x3550,
    o19x6270, o19x6272, o19x6236, o19x6128, o19x6209,
   o19x3939, o19x3830, o19x6287, o19x6275, o19x6273, o19x4037, o19x3494, o19x4022, o19x6277,
   o19x3690, o19x6320, o19x6233, o19x3975, o19x3548, o19x6281, o19x6288, o19x6489, o19x4008,
   o19x6289, o19x6268, o19x6455, o19x4043, o19x6492, o19x6160] q19x10f1_part_0092 q19x10f1_part_0097
    q19x10f1_part_0102 q19x10f1_part_0107)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0109 : Tree := (.leaf [o19x6266, o19x4173, o19x3931,
    o19x3989])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0110 : Tree := (.leaf
    [o19x6128,o19x6246,o19x6275,o19x6506,o19x6297])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0111 : Tree := (.leaf [o19x6275,o19x6506,o19x6233,o19x6288])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0112 : Tree := (.leaf [o19x6246,o19x6275,o19x4173,o19x6297])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0113 : Tree := (.split [o19x6206, o19x3461, o19x6208,
    o19x3554, o19x6245,
   o19x6225, o19x6492] q19x10f1_part_0109 q19x10f1_part_0110 q19x10f1_part_0111 q19x10f1_part_0112)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0114 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0115 : Tree := (.leaf [o19x6248, o19x6288, o19x6505,
    o19x6303,
   o19x6225])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0116 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0117 : Tree := (.leaf
    [o19x3550,o19x6248,o19x6288,o19x4187,o19x6225])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0118 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0119 : Tree := (.split [o19x3461, o19x6270, o19x6208,
    o19x6128, o19x3939, o19x6275, o19x6506, o19x3690,
   o19x6507, o19x6297, o19x4043, o19x6245] q19x10f1_part_0115 q19x10f1_part_0116 q19x10f1_part_0117
    q19x10f1_part_0118)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0120 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0121 : Tree := (.split [o19x6235, o19x3847, o19x6264,
    o19x6271, o19x6236, o19x6209, o19x6366, o19x3795,
   o19x3830, o19x3946, o19x3998, o19x4220, o19x6292, o19x4052, o19x3894, o19x3996, o19x6504,
   o19x6431, o19x6509, o19x6491] q19x10f1_part_0113 q19x10f1_part_0114 q19x10f1_part_0119
    q19x10f1_part_0120)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0122 : Tree := (.split [o19x3755, o19x6252, o19x6253,
    o19x6226, o19x3793, o19x3814, o19x6254, o19x6232,
   o19x6227, o19x3877, o19x6237, o19x3833, o19x3799, o19x3880, o19x4223, o19x3947, o19x3881,
   o19x3802, o19x3835, o19x6255, o19x6216, o19x6256, o19x3885, o19x6450, o19x3773, o19x3887,
   o19x3775, o19x4198, o19x6258, o19x6499, o19x6500, o19x6259, o19x6260, o19x6501, o19x3779,
   o19x6502, o19x6262, o19x3905, o19x6461, o19x6176, o19x3821, o19x6234, o19x3888, o19x3889,
   o19x6263, o19x3840, o19x6464, o19x3890] q19x10f1_part_0078 q19x10f1_part_0087 q19x10f1_part_0108
    q19x10f1_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0123 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0124 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0125 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0126 : Tree := (.leaf [o19x6231])
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0127 : Tree := (.split [o19x6242, o19x6206, o19x3793,
    o19x3814, o19x3815, o19x6299, o19x3795, o19x4134,
   o19x6300, o19x3799, o19x3800, o19x6279, o19x6239, o19x3802, o19x6216, o19x3894, o19x3895,
   o19x6293, o19x3897, o19x6219, o19x3900, o19x6301, o19x3908, o19x3785, o19x3846, o19x6303,
   o19x6234, o19x3909, o19x3910, o19x3787, o19x6304, o19x6306] q19x10f1_part_0123 q19x10f1_part_0124
    q19x10f1_part_0125 q19x10f1_part_0126)
/-- Generated certificate helper. -/
noncomputable def q19x10f1_part_0128 : Tree := (.split [] q19x10f1_part_0056
    q19x10f1_part_0057 q19x10f1_part_0122 q19x10f1_part_0127)

/-- Generated certificate tree. -/
noncomputable def q19x10f1 : Tree := q19x10f1_part_0128
theorem okq19x10f1 : (covered 19 dirs19 (5, 2, 5) (-1, 0, 0) (0, 1, 1) q19x10f1 |||
  (sunMask% [
      "4z382/8z276/8z51/1444000002000110008z109/54z21/280004z470/9200000048z61/44z13/",
      "100000000800000002z644/4z37/194000004a004000000008z607/1z83/20000001z29/1z649/",
      "80000002002z14/18114000008a04z16/az336/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
