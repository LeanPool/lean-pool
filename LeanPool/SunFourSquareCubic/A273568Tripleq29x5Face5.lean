/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x5f5` for the tripleq29x5face5 case. -/
noncomputable def q29x5f5_part_0000 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0001 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0002 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0003 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0004 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0005 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0006 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0007 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0008 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0009 : Tree := (.leaf
    [o29x6253,o29x6382,o29x6686,o29x6722,o29x4168,o29x6713,o29x6559])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0010 : Tree := (.split [o29x6552, o29x3770, o29x6257,
    o29x6854, o29x6423, o29x6583, o29x6438, o29x4152,
   o29x4281, o29x4153, o29x4342, o29x6250, o29x6239, o29x6440, o29x6358, o29x4240, o29x4266,
   o29x6724, o29x4176, o29x3904, o29x4688, o29x6762, o29x6784, o29x6855] q29x5f5_part_0006
    q29x5f5_part_0007 q29x5f5_part_0008 q29x5f5_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0011 : Tree := (.split [o29x3947, o29x3852, o29x3918,
    o29x4142, o29x3938, o29x6437, o29x3843, o29x6500,
   o29x3769, o29x6244, o29x6489, o29x6614, o29x3943, o29x3778, o29x6373, o29x4035, o29x6767,
   o29x6554, o29x6627, o29x4687, o29x3921, o29x6409, o29x6851, o29x4637, o29x4913, o29x6410,
   o29x6732, o29x3998, o29x6852, o29x4733, o29x6389, o29x4514, o29x6853, o29x6266, o29x6643,
   o29x4441, o29x6469, o29x6371, o29x4666] q29x5f5_part_0003 q29x5f5_part_0004 q29x5f5_part_0005
    q29x5f5_part_0010)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0012 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0013 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0014 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0015 : Tree := (.leaf
    [o29x6437,o29x6401,o29x6244,o29x4209,o29x3778,o29x6423,o29x6441])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0016 : Tree := (.leaf
    [o29x6437,o29x6401,o29x6244,o29x4209,o29x6423,o29x6441])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0017 : Tree := (.split [o29x6436, o29x6707, o29x6206,
    o29x4614, o29x4639, o29x4279, o29x6211, o29x6440,
   o29x6722, o29x4168, o29x3795, o29x6729, o29x6768, o29x4624, o29x4907, o29x4625, o29x6266,
   o29x6855] q29x5f5_part_0013 q29x5f5_part_0014 q29x5f5_part_0015 q29x5f5_part_0016)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0018 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0019 : Tree := (.leaf
    [o29x6436,o29x6235,o29x4614,o29x4209,o29x6729,o29x4625])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0020 : Tree := (.leaf
    [o29x6235,o29x6382,o29x6454,o29x4281,o29x4154,o29x6762])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0021 : Tree := (.leaf
    [o29x6235,o29x4614,o29x4281,o29x4154,o29x6729,o29x4660,o29x4180,o29x4625,o29x6762])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0022 : Tree := (.split [o29x6707, o29x6437, o29x6244,
    o29x4279, o29x6423, o29x6438, o29x4342, o29x6440,
   o29x6358, o29x6722, o29x4168, o29x6857, o29x6521, o29x4253, o29x6858, o29x6389, o29x4907,
   o29x6859, o29x6371, o29x6855] q29x5f5_part_0018 q29x5f5_part_0019 q29x5f5_part_0020
    q29x5f5_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0023 : Tree := (.leaf [o29x6436, o29x4154])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0024 : Tree := (.leaf
    [o29x6448,o29x6436,o29x4277,o29x4154,o29x6266])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0025 : Tree := (.leaf
    [o29x6448,o29x4277,o29x3816,o29x4154,o29x6762])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0026 : Tree := (.leaf [o29x6448,o29x6436,o29x4277,o29x4154])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0027 : Tree := (.split [o29x6235, o29x6707, o29x6437,
    o29x6401, o29x4614, o29x6244, o29x4209, o29x4279,
   o29x6423, o29x6438, o29x4342, o29x6440, o29x6441, o29x6358, o29x6722, o29x4168, o29x6857,
   o29x6729, o29x6521, o29x6858, o29x4660, o29x4179, o29x4180, o29x6389, o29x4907] q29x5f5_part_0023
    q29x5f5_part_0024 q29x5f5_part_0025 q29x5f5_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0028 : Tree := (.split [o29x3947, o29x6253, o29x6254,
    o29x3938, o29x3843, o29x3769, o29x6721, o29x3770,
   o29x6257, o29x4043, o29x6259, o29x6545, o29x4686, o29x6373, o29x4153, o29x6554, o29x4038,
   o29x4687, o29x6546, o29x4635, o29x6261, o29x6239, o29x3939, o29x4266, o29x6409, o29x4637,
   o29x6710, o29x6569, o29x6410, o29x6732, o29x6712, o29x6713, o29x6492, o29x6724, o29x4176,
   o29x3904, o29x4688, o29x4666, o29x6856, o29x3911, o29x3810] q29x5f5_part_0012 q29x5f5_part_0017
    q29x5f5_part_0022 q29x5f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0029 : Tree := (.split [o29x6430, o29x4033, o29x3829,
    o29x3830, o29x3853, o29x6427, o29x6668, o29x6255,
   o29x6236, o29x4642, o29x3844, o29x3836, o29x4547, o29x4899, o29x6472, o29x4892, o29x6210,
   o29x4537, o29x6845, o29x3893, o29x3785, o29x3846, o29x6260, o29x4581, o29x6728, o29x3860,
   o29x6846, o29x4058, o29x6730, o29x6847, o29x6848, o29x6280, o29x6412, o29x6723, o29x4641,
   o29x4901, o29x3876, o29x6220, o29x4902, o29x4640, o29x4895, o29x4529, o29x3901, o29x3974,
   o29x4897, o29x6749, o29x4903, o29x6746, o29x3857, o29x6849, o29x6718, o29x4878, o29x4517,
   o29x6850, o29x6269, o29x4557] q29x5f5_part_0001 q29x5f5_part_0002 q29x5f5_part_0011
    q29x5f5_part_0028)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0030 : Tree := (.leaf [o29x6206, o29x4507])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0031 : Tree := (.leaf [o29x4507,o29x6294])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0032 : Tree := (.leaf [o29x6298,o29x4140,o29x4507])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0033 : Tree := (.leaf [o29x6298,o29x4140,o29x4213,o29x6737])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0034 : Tree := (.split [o29x6231, o29x6201, o29x3978,
    o29x3829, o29x4087,
   o29x6205, o29x6460, o29x6646, o29x6867, o29x4889] q29x5f5_part_0030 q29x5f5_part_0031
    q29x5f5_part_0032 q29x5f5_part_0033)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0035 : Tree := (.leaf [o29x6231, o29x6201, o29x6298,
    o29x3829, o29x6294])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0036 : Tree := (.leaf [o29x4230,o29x4033,o29x3829])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0037 : Tree := (.leaf
    [o29x6201,o29x6298,o29x3829,o29x4140,o29x4213,o29x3958])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0038 : Tree := (.leaf [o29x4230,o29x4033,o29x6298])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0039 : Tree := (.split [o29x3978, o29x6232, o29x4087,
    o29x3767, o29x6205, o29x6661, o29x4656, o29x4896,
   o29x6868, o29x6737, o29x3739, o29x6412, o29x4889, o29x6869, o29x6371, o29x6870, o29x4002]
    q29x5f5_part_0035 q29x5f5_part_0036 q29x5f5_part_0037 q29x5f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0040 : Tree := (.leaf [o29x4301])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0041 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0042 : Tree := (.leaf [o29x4301,o29x6685])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0043 : Tree := (.leaf [o29x4301,o29x6685])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0044 : Tree := (.split [o29x6201, o29x6297, o29x6298,
    o29x3978, o29x3829, o29x4140, o29x4087, o29x6437,
   o29x4213, o29x6737, o29x4116] q29x5f5_part_0040 q29x5f5_part_0041 q29x5f5_part_0042
    q29x5f5_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0045 : Tree := (.leaf [o29x6201,
   o29x3978, o29x6661, o29x4116])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0046 : Tree := (.leaf [o29x4230,o29x4033])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0047 : Tree := (.leaf
    [o29x6347,o29x3978,o29x6661,o29x4301,o29x4116])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0048 : Tree := (.leaf [o29x4230,o29x4033])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0049 : Tree := (.split [o29x6298, o29x4140, o29x4087,
    o29x4213, o29x6460, o29x4656, o29x6644, o29x3962,
   o29x4921, o29x6737, o29x3739, o29x6744, o29x6762, o29x6371, o29x6330] q29x5f5_part_0045
    q29x5f5_part_0046 q29x5f5_part_0047 q29x5f5_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0050 : Tree := (.split [o29x3977, o29x3947, o29x3950,
    o29x4039,
   o29x3918, o29x3873, o29x6458, o29x3938, o29x6246, o29x6500, o29x6689, o29x4365, o29x4405,
   o29x4035, o29x6595, o29x6683, o29x4151, o29x6618, o29x4038, o29x3786, o29x4505, o29x3881,
   o29x4012, o29x6863, o29x6482, o29x6670, o29x4541, o29x6483, o29x6704, o29x4250, o29x6318,
   o29x3971, o29x6442, o29x3998, o29x6864, o29x4485, o29x4389, o29x6504, o29x6466, o29x4584,
   o29x6682, o29x6865, o29x6866] q29x5f5_part_0034 q29x5f5_part_0039 q29x5f5_part_0044
    q29x5f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0051 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0052 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0053 : Tree := (.leaf [o29x6298])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0055 : Tree := (.split [o29x6243, o29x3950, o29x3873,
   o29x6870] q29x5f5_part_0051 q29x5f5_part_0052 q29x5f5_part_0053 q29x5f5_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0056 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0057 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0058 : Tree := (.leaf [o29x6243,o29x3873])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0059 : Tree := (.leaf [o29x4140, o29x6421, o29x4504,
    o29x6618, o29x6409, o29x4925, o29x4901, o29x4176,
   o29x6326, o29x6329, o29x6874, o29x6447, o29x6762])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0060 : Tree := (.split [o29x3830, o29x3853, o29x6668,
    o29x6437, o29x3769, o29x4892, o29x4370, o29x6438,
   o29x6617, o29x3846, o29x6632, o29x3940, o29x6873, o29x6715, o29x4733] q29x5f5_part_0056
    q29x5f5_part_0057 q29x5f5_part_0058 q29x5f5_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0061 : Tree := (.leaf [o29x6243, o29x3950])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0062 : Tree := (.leaf [o29x3977,o29x3950])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0063 : Tree := (.leaf [o29x3977,o29x3950])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0064 : Tree := (.leaf
    [o29x6332,o29x3853,o29x3769,o29x6676,o29x4921,o29x4733])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0065 : Tree := (.split [o29x6298, o29x4140, o29x4087,
    o29x6437, o29x6484, o29x6421, o29x4370, o29x4504,
   o29x3940, o29x3971, o29x4485, o29x4389, o29x4901, o29x4873, o29x6329, o29x6682] q29x5f5_part_0061
    q29x5f5_part_0062 q29x5f5_part_0063 q29x5f5_part_0064)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0066 : Tree := (.leaf [o29x4087, o29x6617, o29x6632])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0067 : Tree := (.leaf
    [o29x6382,o29x6575,o29x6617,o29x3846,o29x6632,o29x6444,o29x4176,o29x6874])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0068 : Tree := (.leaf
    [o29x6332,o29x4087,o29x6617,o29x4485,o29x4176])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0069 : Tree := (.leaf
    [o29x4087,o29x6382,o29x4153,o29x3846,o29x6491,o29x6444,o29x4176,o29x4663,o29x4192])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0070 : Tree := (.split [o29x3830, o29x3853, o29x4140,
    o29x3769, o29x6484, o29x6421, o29x6210, o29x6438,
   o29x4504, o29x6618, o29x3940, o29x6873, o29x4901, o29x4733, o29x6326, o29x4902, o29x6329,
   o29x6447, o29x6762] q29x5f5_part_0066 q29x5f5_part_0067 q29x5f5_part_0068 q29x5f5_part_0069)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0071 : Tree := (.split [o29x4230, o29x3947, o29x4033,
    o29x3852, o29x4039, o29x3918, o29x6427, o29x3938,
   o29x6246, o29x6500, o29x6244, o29x6689, o29x4865, o29x3776, o29x4405, o29x4213, o29x4035,
   o29x6454, o29x6383, o29x6627, o29x3786, o29x3881, o29x4506, o29x6737, o29x4250, o29x3739,
   o29x6410, o29x3998, o29x6744, o29x6412, o29x6864, o29x4889, o29x6725, o29x6871, o29x4529,
   o29x6872, o29x6764, o29x3857, o29x6859, o29x6371] q29x5f5_part_0055 q29x5f5_part_0060
    q29x5f5_part_0065 q29x5f5_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0072 : Tree := (.leaf [o29x3829])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0076 : Tree := (.split [o29x3977, o29x6297, o29x6347,
    o29x3950, o29x4039, o29x4428, o29x6661, o29x4301,
   o29x4250, o29x4116, o29x3998, o29x4485, o29x4909] q29x5f5_part_0072 q29x5f5_part_0073
    q29x5f5_part_0074 q29x5f5_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0077 : Tree := (.leaf [o29x3739])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0078 : Tree := (.leaf [o29x4033])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0079 : Tree := (.leaf [o29x4934])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0080 : Tree := (.leaf [o29x4033])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0081 : Tree := (.split
    [o29x4230,o29x3977,o29x3950,o29x6427,o29x6859,o29x6682] q29x5f5_part_0077 q29x5f5_part_0078
    q29x5f5_part_0079 q29x5f5_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0082 : Tree := (.leaf [o29x4485])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0083 : Tree := (.leaf [o29x4039,o29x4250,o29x4485])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0084 : Tree := (.leaf [o29x4201])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0085 : Tree := (.leaf [o29x4201,o29x4039])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0086 : Tree := (.split [o29x3977, o29x6297, o29x6347,
    o29x3950, o29x4428, o29x4301, o29x4116, o29x3998,
   o29x4459, o29x4909] q29x5f5_part_0082 q29x5f5_part_0083 q29x5f5_part_0084 q29x5f5_part_0085)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0087 : Tree := (.leaf [o29x3950, o29x6859])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0088 : Tree := (.leaf [o29x6859,o29x4909])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0089 : Tree := (.leaf [o29x6347,o29x3950])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0090 : Tree := (.leaf [o29x6347,o29x6859])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0091 : Tree := (.split [o29x4230, o29x3977, o29x6427,
    o29x4169, o29x6410, o29x4934, o29x4459, o29x6480] q29x5f5_part_0087 q29x5f5_part_0088
    q29x5f5_part_0089 q29x5f5_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0092 : Tree := (.split [o29x6332, o29x4140, o29x6353,
    o29x3918, o29x4087, o29x4759, o29x6458, o29x3938,
   o29x6246, o29x6437, o29x6500, o29x6676, o29x6390, o29x6382, o29x6484, o29x4365, o29x4366,
   o29x4899, o29x4405, o29x4213, o29x6460, o29x6450, o29x4504, o29x4451, o29x4151, o29x4505,
   o29x6875, o29x4506, o29x4012, o29x4221, o29x6406, o29x6407, o29x4607, o29x4926, o29x6482,
   o29x4927, o29x6483, o29x3860, o29x6497, o29x4921, o29x6737, o29x4520, o29x6318, o29x4922,
   o29x6642, o29x6477, o29x6478, o29x6744, o29x6501, o29x4119, o29x4929, o29x6502, o29x6871,
   o29x6447, o29x4932, o29x4903, o29x6762, o29x6504, o29x6466, o29x6371, o29x4535, o29x6330]
    q29x5f5_part_0076 q29x5f5_part_0081 q29x5f5_part_0086 q29x5f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0093 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0094 : Tree := (.leaf
    [o29x3947,o29x3853,o29x6438,o29x4733,o29x4176])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0095 : Tree := (.leaf [o29x3977])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0096 : Tree := (.leaf
    [o29x3947,o29x3853,o29x6382,o29x4366,o29x6438,o29x4733,o29x4176,o29x4192])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0097 : Tree := (.split [o29x6353, o29x6676, o29x4035,
    o29x6497,
   o29x4921, o29x6318, o29x4922, o29x6642, o29x3739, o29x3998, o29x6478, o29x4119, o29x6871,
   o29x6504] q29x5f5_part_0093 q29x5f5_part_0094 q29x5f5_part_0095 q29x5f5_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0098 : Tree := (.leaf [o29x6353, o29x3769,
   o29x4921, o29x4922, o29x6642, o29x3998])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0099 : Tree := (.leaf [o29x3769,o29x3998,o29x4661,o29x4663])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0100 : Tree := (.leaf
    [o29x6353,o29x4094,o29x4921,o29x4922,o29x3998])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0101 : Tree := (.leaf
    [o29x4138,o29x4201,o29x6353,o29x3769,o29x4921,o29x4922,o29x4661])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0102 : Tree := (.split [o29x3947, o29x3830, o29x3853,
    o29x6382, o29x6438, o29x4035, o29x3739, o29x6322,
   o29x4733, o29x4176, o29x6858, o29x6871, o29x6504, o29x4192] q29x5f5_part_0098 q29x5f5_part_0099
    q29x5f5_part_0100 q29x5f5_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0103 : Tree := (.leaf [o29x4505, o29x6847,
   o29x3739, o29x3998, o29x6477, o29x4229])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0104 : Tree := (.leaf
    [o29x6305,o29x6438,o29x4035,o29x3739,o29x4192])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0105 : Tree := (.leaf
    [o29x6347,o29x6305,o29x4505,o29x4192,o29x4229])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0106 : Tree := (.leaf
    [o29x6347,o29x4138,o29x6305,o29x4192,o29x4229])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0107 : Tree := (.split [o29x4201, o29x6353, o29x6382,
    o29x4685, o29x4366, o29x3860, o29x4921, o29x4922,
   o29x6642, o29x6478, o29x4119, o29x4176, o29x6871, o29x6504] q29x5f5_part_0103 q29x5f5_part_0104
    q29x5f5_part_0105 q29x5f5_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0108 : Tree := (.leaf [o29x4921])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0109 : Tree := (.leaf [o29x6347,o29x4526,o29x4661])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0110 : Tree := (.leaf [o29x6347,o29x4526])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0111 : Tree := (.leaf [o29x6347,o29x6399])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0112 : Tree := (.split [o29x3947, o29x4138, o29x4201,
    o29x3830, o29x3853, o29x6353, o29x6382, o29x6305,
   o29x6438, o29x4035, o29x4922, o29x6642, o29x3739, o29x4192] q29x5f5_part_0108 q29x5f5_part_0109
    q29x5f5_part_0110 q29x5f5_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0113 : Tree := (.split [o29x4230, o29x6332, o29x4033,
    o29x4039, o29x4140, o29x4087, o29x6427, o29x3938,
   o29x6437, o29x4006, o29x6390, o29x6484, o29x6421, o29x6423, o29x6460, o29x6490, o29x6454,
   o29x6392, o29x4504, o29x3940, o29x4240, o29x6491, o29x4169, o29x6737, o29x4250, o29x6876,
   o29x6410, o29x6744, o29x6501, o29x6320, o29x4172, o29x4641, o29x4901, o29x6502, o29x6447,
   o29x4932, o29x6762, o29x6859, o29x6371] q29x5f5_part_0097 q29x5f5_part_0102 q29x5f5_part_0107
    q29x5f5_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0114 : Tree := (.split [o29x6249, o29x4273, o29x4052,
    o29x4141, o29x4142, o29x6339, o29x3943, o29x4547,
   o29x6472, o29x4655, o29x3985, o29x4527, o29x6686, o29x4486, o29x6373, o29x4537, o29x6311,
   o29x6860, o29x4152, o29x4645, o29x3893, o29x4342, o29x3992, o29x4106, o29x4581, o29x4635,
   o29x4867, o29x6485, o29x3963, o29x6675, o29x6408, o29x6861, o29x6645, o29x4551, o29x6278,
   o29x4519, o29x6476, o29x4260, o29x6411, o29x4914, o29x4447, o29x4562, o29x4546, o29x6452,
   o29x6413, o29x4252, o29x6415, o29x4481, o29x6577, o29x6573, o29x4227, o29x4640, o29x6498,
   o29x4916, o29x4895, o29x4917, o29x6455, o29x6862, o29x6503, o29x6386, o29x6505, o29x4286,
   o29x4193, o29x6470, o29x6763, o29x6681] q29x5f5_part_0050 q29x5f5_part_0071 q29x5f5_part_0092
    q29x5f5_part_0113)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0115 : Tree := (.leaf [o29x6200])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0116 : Tree := (.leaf [o29x6854, o29x6614, o29x6575,
    o29x4547, o29x4153, o29x6632, o29x3921, o29x4058,
   o29x6881, o29x4546, o29x6444, o29x4925, o29x4441, o29x4135, o29x6269, o29x6855])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0117 : Tree := (.leaf [o29x4273, o29x4140, o29x6575,
    o29x4547, o29x4528, o29x4153, o29x6632, o29x6485,
   o29x6411, o29x4914, o29x4546, o29x6444, o29x3972, o29x4925, o29x4184, o29x6329, o29x4193,
   o29x6420])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0118 : Tree := (.leaf [o29x4273, o29x4140, o29x4149,
    o29x3770, o29x6614, o29x6575, o29x4153, o29x4914,
   o29x6444, o29x3972, o29x4925, o29x4184, o29x3904, o29x4193, o29x6559, o29x6269, o29x6855])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0119 : Tree := (.split [o29x6451,
   o29x3918, o29x3843, o29x6500, o29x3836, o29x4527, o29x4892, o29x4486, o29x6450, o29x6260,
   o29x4867, o29x6239, o29x6409, o29x3998, o29x6688, o29x6853, o29x3857, o29x6880] q29x5f5_part_0115
    q29x5f5_part_0116 q29x5f5_part_0117 q29x5f5_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0120 : Tree := (.leaf [o29x3829, o29x3918, o29x6614,
    o29x4547, o29x6450, o29x4266,
   o29x4058, o29x6853, o29x4441])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0121 : Tree := (.leaf
    [o29x3829,o29x4547,o29x6722,o29x4168,o29x4266,o29x4058,o29x4441,o29x6856])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0122 : Tree := (.leaf [o29x4092,o29x6450,o29x4168])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0123 : Tree := (.leaf [o29x3829, o29x6235, o29x4092,
    o29x6450, o29x6722, o29x4168, o29x4266, o29x6411,
   o29x6724, o29x6856])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0124 : Tree := (.split [o29x6451, o29x6552, o29x3843,
    o29x6500, o29x6382, o29x4149, o29x3770, o29x3836,
   o29x6854, o29x4043, o29x6575, o29x4892, o29x4486, o29x6845, o29x4153, o29x6260, o29x6439,
   o29x6239, o29x6409, o29x3998, o29x6444, o29x4925, o29x4661, o29x3904, o29x3857, o29x4135,
   o29x6269, o29x6855] q29x5f5_part_0120 q29x5f5_part_0121 q29x5f5_part_0122 q29x5f5_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0125 : Tree := (.leaf [o29x6249, o29x3918, o29x3836,
    o29x4547, o29x4504,
   o29x6409, o29x6411, o29x4546])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0126 : Tree := (.leaf
    [o29x4149,o29x3770,o29x3836,o29x6845,o29x6239,o29x6441,o29x6409,o29x4661])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0127 : Tree := (.leaf
    [o29x6249,o29x6372,o29x4149,o29x4547,o29x6490,o29x6392,o29x4546,o29x6320,o29x4661])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0128 : Tree := (.leaf
    [o29x4138,o29x6372,o29x4149,o29x3836,o29x6490,o29x6392,o29x6441,o29x6409,o29x4661])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0129 : Tree := (.split [o29x4273, o29x6451, o29x4140,
    o29x6500, o29x6382, o29x6575, o29x4527, o29x4486,
   o29x6450, o29x6311, o29x4153, o29x6439, o29x6491, o29x3998, o29x4914, o29x6444, o29x6452,
   o29x4925, o29x6688, o29x6322, o29x6326, o29x6871, o29x4184, o29x6329, o29x6882, o29x4192,
   o29x4193, o29x4135, o29x6420] q29x5f5_part_0125 q29x5f5_part_0126 q29x5f5_part_0127
    q29x5f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0130 : Tree := (.leaf [o29x4138, o29x4527, o29x6845,
    o29x6260, o29x3998, o29x4184, o29x4193,
   o29x6269])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0131 : Tree := (.leaf
    [o29x6235,o29x6845,o29x6260,o29x6883,o29x6856])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0132 : Tree := (.leaf [o29x4138, o29x4527, o29x6490,
    o29x6392, o29x3998, o29x6326, o29x4184, o29x6883,
   o29x4193, o29x4196])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0133 : Tree := (.leaf
    [o29x4138,o29x4205,o29x6490,o29x6392,o29x6771,o29x6883,o29x4193,o29x6856,o29x4196])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0134 : Tree := (.split [o29x6451, o29x6372, o29x6552,
    o29x4092, o29x3843, o29x6382, o29x4149, o29x3770,
   o29x3836, o29x4892, o29x4486, o29x6450, o29x4153, o29x4106, o29x6439, o29x6239, o29x6441,
   o29x4168, o29x6409, o29x6411, o29x6444, o29x6452, o29x6322, o29x4661, o29x3904, o29x4190,
   o29x6559] q29x5f5_part_0130 q29x5f5_part_0131 q29x5f5_part_0132 q29x5f5_part_0133)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0135 : Tree := (.split [o29x4142, o29x6427, o29x6668,
    o29x6236, o29x3943,
   o29x6708, o29x6421, o29x3985, o29x4150, o29x6210, o29x6373, o29x4035, o29x6767, o29x6454,
   o29x6860, o29x3846, o29x3992, o29x6875, o29x3939, o29x3940, o29x4240, o29x4913, o29x3739,
   o29x6412, o29x4889, o29x6878, o29x6723, o29x4902, o29x4640, o29x4663, o29x4895, o29x3902,
   o29x6874, o29x6764, o29x6762, o29x6371, o29x6879, o29x4195, o29x6681] q29x5f5_part_0119
    q29x5f5_part_0124 q29x5f5_part_0129 q29x5f5_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0136 : Tree := (.leaf [o29x6575, o29x4279, o29x4058,
    o29x3857, o29x4557])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0137 : Tree := (.leaf
    [o29x6448,o29x4277,o29x4058,o29x6411,o29x4660,o29x4625,o29x3857,o29x4557])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0138 : Tree := (.leaf [o29x6575,o29x6403,o29x6450,o29x6411])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0139 : Tree := (.leaf
    [o29x6448,o29x6372,o29x4277,o29x6403,o29x6411,o29x4660,o29x4557])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0140 : Tree := (.split [o29x3829, o29x6500, o29x3816,
    o29x4043, o29x4547, o29x6454, o29x6845, o29x4266,
   o29x6412, o29x6724, o29x6784] q29x5f5_part_0136 q29x5f5_part_0137 q29x5f5_part_0138
    q29x5f5_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0141 : Tree := (.leaf [o29x6401,
   o29x4614, o29x3844, o29x4043, o29x4058, o29x6412])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0142 : Tree := (.leaf
    [o29x6401,o29x4614,o29x3844,o29x4058,o29x6412,o29x4194,o29x6267])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0143 : Tree := (.leaf
    [o29x6372,o29x4205,o29x4043,o29x6454,o29x6412,o29x4310])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0144 : Tree := (.leaf
    [o29x6436,o29x6372,o29x6401,o29x4614,o29x4310])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0145 : Tree := (.split [o29x6448, o29x6254, o29x4277,
    o29x3816, o29x6259, o29x6845, o29x4266, o29x6434,
   o29x6411, o29x6724, o29x4660, o29x4179, o29x4625, o29x3857, o29x4557] q29x5f5_part_0141
    q29x5f5_part_0142 q29x5f5_part_0143 q29x5f5_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0146 : Tree := (.leaf [o29x6451, o29x4205, o29x6500,
   o29x6490, o29x6845, o29x6875, o29x6724, o29x6842, o29x6773])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0147 : Tree := (.leaf [o29x6448, o29x4205, o29x4277,
    o29x6259, o29x6490, o29x6845, o29x4266, o29x6434,
   o29x4660, o29x6842])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0148 : Tree := (.leaf [o29x4138, o29x6451, o29x4205,
    o29x4006, o29x6490, o29x6392, o29x6434, o29x6452,
   o29x6771, o29x4310, o29x4193, o29x4196])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0149 : Tree := (.leaf [o29x6436, o29x4205, o29x4006,
    o29x4277, o29x4279, o29x6490, o29x6392, o29x6884,
   o29x6724, o29x6771, o29x4310, o29x4196])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0150 : Tree := (.split [o29x6372, o29x4092, o29x6403,
    o29x6743, o29x6450, o29x6454, o29x3992, o29x6411,
   o29x6412, o29x4238, o29x4187, o29x6371, o29x6879] q29x5f5_part_0146 q29x5f5_part_0147
    q29x5f5_part_0148 q29x5f5_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0151 : Tree := (.leaf [o29x3992,
   o29x6842])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0152 : Tree := (.leaf [o29x6401,o29x4614,o29x6306])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0153 : Tree := (.leaf [o29x6306,o29x6771])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0154 : Tree := (.leaf [o29x6401,o29x6306,o29x4313])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0155 : Tree := (.split [o29x6448, o29x6436, o29x6372,
    o29x4205, o29x4092, o29x4277, o29x6403, o29x4282,
   o29x4266, o29x6412, o29x4238, o29x4660, o29x4179, o29x4187, o29x4310] q29x5f5_part_0151
    q29x5f5_part_0152 q29x5f5_part_0153 q29x5f5_part_0154)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0156 : Tree := (.split [o29x6253, o29x6235, o29x6668,
    o29x6552, o29x3843, o29x6236, o29x6382, o29x6721,
   o29x3770, o29x3836, o29x6708, o29x6376, o29x4150, o29x4892, o29x6767, o29x6860, o29x3846,
   o29x6260, o29x6546, o29x4154, o29x6439, o29x6239, o29x6441, o29x3939, o29x6722, o29x3940,
   o29x4168, o29x6409, o29x6710, o29x6444, o29x6521, o29x6723, o29x4661, o29x4640, o29x4663,
   o29x4895, o29x3904, o29x4688, o29x6762, o29x6856, o29x4195, o29x6559, o29x6269, o29x6449]
    q29x5f5_part_0140 q29x5f5_part_0145 q29x5f5_part_0150 q29x5f5_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0157 : Tree := (.leaf [o29x6332, o29x6249, o29x3998])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0158 : Tree := (.leaf
    [o29x6668,o29x3836,o29x6441,o29x3998,o29x4185,o29x6883])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0159 : Tree := (.leaf [o29x6332,o29x6249,o29x6642])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0160 : Tree := (.leaf [o29x6332,o29x6249,o29x4188])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0161 : Tree := (.split [o29x4273, o29x4486, o29x6373,
    o29x4035, o29x6311, o29x6860, o29x3846, o29x6875, o29x3739,
   o29x4889, o29x6320, o29x6326, o29x4895] q29x5f5_part_0157 q29x5f5_part_0158 q29x5f5_part_0159
    q29x5f5_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0162 : Tree := (.leaf [o29x6875, o29x3939,
   o29x6409, o29x6326, o29x4179])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0163 : Tree := (.leaf [o29x3939,o29x6409,o29x6856])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0164 : Tree := (.leaf [o29x4273,o29x6370,o29x6312,o29x6326])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0165 : Tree := (.leaf
    [o29x6333,o29x6436,o29x6370,o29x6312,o29x4179])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0166 : Tree := (.split [o29x6668, o29x4205, o29x3836,
    o29x6310, o29x6373, o29x6860, o29x3846, o29x6441,
   o29x6847, o29x3739, o29x4889, o29x4895, o29x6874, o29x6883] q29x5f5_part_0162 q29x5f5_part_0163
    q29x5f5_part_0164 q29x5f5_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0167 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0171 : Tree := (.split
    [o29x6332,o29x6347,o29x6333,o29x6249,o29x4273,o29x6399,o29x6320,o29x4188] q29x5f5_part_0167
    q29x5f5_part_0168 q29x5f5_part_0169 q29x5f5_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0172 : Tree := (.leaf [o29x6332, o29x4273, o29x6320])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0173 : Tree := (.leaf [o29x3836,o29x4282])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0174 : Tree := (.leaf [o29x6332,o29x4201,o29x6320])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0175 : Tree := (.leaf [o29x6332,o29x4282])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0176 : Tree := (.split [o29x6347, o29x6333, o29x6436,
    o29x4205, o29x6310, o29x3846, o29x6409, o29x4185,
   o29x6883] q29x5f5_part_0172 q29x5f5_part_0173 q29x5f5_part_0174 q29x5f5_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0177 : Tree := (.split [o29x4138, o29x6451, o29x6254,
    o29x4140, o29x6372, o29x6427, o29x6354, o29x4006,
   o29x6236, o29x6382, o29x4149, o29x3770, o29x4527, o29x4150, o29x6490, o29x6450, o29x6454,
   o29x6392, o29x4153, o29x3992, o29x6439, o29x3940, o29x4240, o29x6491, o29x4169, o29x6411,
   o29x6444, o29x6412, o29x6452, o29x6640, o29x4578, o29x4661, o29x4640, o29x4663, o29x4184,
   o29x4190, o29x6371, o29x4192, o29x4193, o29x4196, o29x6681, o29x4055, o29x6420] q29x5f5_part_0161
    q29x5f5_part_0166 q29x5f5_part_0171 q29x5f5_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0178 : Tree := (.leaf [o29x4140, o29x6235, o29x3992,
    o29x3939])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0179 : Tree := (.leaf
    [o29x6235,o29x4277,o29x6743,o29x4282,o29x6260,o29x3992,o29x3939])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0180 : Tree := (.leaf
    [o29x6333,o29x6312,o29x4282,o29x3992,o29x4179])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0181 : Tree := (.leaf
    [o29x6333,o29x6235,o29x4277,o29x4282,o29x4179])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0182 : Tree := (.split [o29x4138, o29x6451, o29x3843,
    o29x6310, o29x6373,
   o29x6452, o29x6874, o29x6681] q29x5f5_part_0178 q29x5f5_part_0179 q29x5f5_part_0180
    q29x5f5_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0183 : Tree := (.leaf [o29x6260, o29x6452])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0184 : Tree := (.leaf [o29x6401,o29x6260])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0185 : Tree := (.leaf [o29x6452])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0186 : Tree := (.leaf [o29x6260,o29x6452])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0187 : Tree := (.split [o29x6448, o29x6253, o29x6235,
    o29x3843, o29x4277, o29x6306, o29x4313, o29x3939,
   o29x4660, o29x4179] q29x5f5_part_0183 q29x5f5_part_0184 q29x5f5_part_0185 q29x5f5_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0188 : Tree := (.leaf [o29x3843, o29x4527, o29x6373,
    o29x3992])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0189 : Tree := (.leaf [o29x3843,o29x6306,o29x6373])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0190 : Tree := (.leaf [o29x6347,o29x6399,o29x4527])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0191 : Tree := (.leaf [o29x6336,o29x6399])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0192 : Tree := (.split [o29x4138, o29x6333, o29x6451,
    o29x6312, o29x4282, o29x6452, o29x4117, o29x4179,
   o29x4185] q29x5f5_part_0188 q29x5f5_part_0189 q29x5f5_part_0190 q29x5f5_part_0191)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0193 : Tree := (.leaf [o29x6451, o29x6235])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0194 : Tree := (.leaf [o29x6235,o29x4660])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0195 : Tree := (.leaf [o29x6451])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0196 : Tree := (.leaf [o29x6235])
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0197 : Tree := (.split [o29x6448, o29x4138, o29x3843,
    o29x4277, o29x6306, o29x6452, o29x4117, o29x4179] q29x5f5_part_0193 q29x5f5_part_0194
    q29x5f5_part_0195 q29x5f5_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0198 : Tree := (.split [o29x6436, o29x6254, o29x6372,
    o29x6427, o29x4205, o29x4092, o29x4006, o29x6236,
   o29x6382, o29x4149, o29x6721, o29x3770, o29x3836, o29x6708, o29x6403, o29x4150, o29x6490,
   o29x6370, o29x6392, o29x4152, o29x4153, o29x3846, o29x6517, o29x6439, o29x6441, o29x3940,
   o29x4240, o29x4168, o29x6434, o29x4169, o29x6409, o29x6710, o29x6444, o29x6412, o29x4237,
   o29x6521, o29x6323, o29x4238, o29x4661, o29x6771, o29x4187, o29x3904, o29x6764, o29x6762,
   o29x4310, o29x4190, o29x4196] q29x5f5_part_0182 q29x5f5_part_0187 q29x5f5_part_0192
    q29x5f5_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0199 : Tree := (.split [o29x6430, o29x3947, o29x4033,
    o29x3852, o29x4039, o29x3830, o29x3853, o29x4141,
   o29x3938, o29x6437, o29x3769, o29x6244, o29x6257, o29x6472, o29x3776, o29x6423, o29x6583,
   o29x4936, o29x6438, o29x6383, o29x4281, o29x4342, o29x4038, o29x6440, o29x6462, o29x4637,
   o29x6442, o29x6410, o29x6732, o29x6443, o29x4577, o29x4253, o29x4901, o29x4733, o29x4176,
   o29x3876, o29x6858, o29x4662, o29x6498, o29x4897, o29x6877, o29x6447, o29x6859, o29x4629,
   o29x4666, o29x4545, o29x6456] q29x5f5_part_0135 q29x5f5_part_0156 q29x5f5_part_0177
    q29x5f5_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x5f5_part_0200 : Tree := (.split [] q29x5f5_part_0000 q29x5f5_part_0029
    q29x5f5_part_0114 q29x5f5_part_0199)

/-- Generated certificate tree. -/
noncomputable def q29x5f5 : Tree := q29x5f5_part_0200
theorem okq29x5f5 : (covered 29 dirs29 (2, 5, 5) (0, 0, -1) (1, 1, 0) q29x5f5 |||
  (sunMask% [
      "4z23/1z147/8z69/5z36/40004z502/8z145/4z1797/202z31/1z53/402z19/8z745/480000400",
      "00001000008z16/4z282/40810000102z39/1z343/40040000002z472/460402858000a0000000",
      "4000500000000400800014z49/4z37/80042z14/108001z17/42z22/2z21/100000011101z12/8",
      "000000004000400000002z17/808z43/2100014240005000000020002z16/az49/200001000000",
      "11z24/4100100000002000004004z25/2z41/a010000804z10/82z12/1z59/104z11/148002a12",
      "000a800000010005z15/15z46/28010000004z30/3081z16/400644z15/9100220000000004z19",
      "/180014z27/6001z13/8001000814z30/4z22/810000000a6020009808000000000cz22/1z125/",
      "2z482/2200000080005z198/c4000088z10/84z22/1z50/2z21/1000008000012z205/40000800",
      "00022z20/2z75/800010000005z314/410818004006z33/8z20/2z38/40020000308z53/100080",
      "001016z13/2142z241/1z60/24z19/4z26/18z71/20000000002z20/11310010444284z18/2180",
      "1z12/80104284z13/a1000800000000020004z128/4440b041100cz20/40b04z16/2c1z24/4002",
      "08z23/808014002005z42/4z162/233000208804z19/11000208001z12/4000004z48/40400800",
      "3002z38/800028z270/20a0110028044z29/1z11/44z28/2z10/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
