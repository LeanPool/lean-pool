/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x3 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x3f1` for the tripleq29x3face1 case. -/
noncomputable def q29x3f1_part_0000 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0001 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0002 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0003 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0004 : Tree := (.split [o29x4083, o29x4084, o29x4085,
    o29x4086, o29x4087, o29x4088, o29x4089,
    o29x4090, o29x4091, o29x4092, o29x4093, o29x4094, o29x4095, o29x4096, o29x4097, o29x4098,
    o29x4099, o29x4100, o29x4101, o29x4102, o29x4103, o29x4104, o29x4105, o29x4106, o29x4107,
    o29x4108, o29x4109, o29x4110, o29x4111, o29x4112, o29x4113, o29x4114, o29x4115, o29x4116,
    o29x4117, o29x4118, o29x4119, o29x4120, o29x4121, o29x4122, o29x4123, o29x4124, o29x4125,
    o29x4126, o29x4127, o29x4128, o29x4129, o29x4130, o29x4131, o29x4132, o29x4133, o29x4134,
    o29x4135] q29x3f1_part_0000 q29x3f1_part_0001 q29x3f1_part_0002 q29x3f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0005 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0006 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0007 : Tree := (.leaf
    [o29x4239,o29x4039,o29x4006,o29x3925,o29x4240,o29x4241,o29x4242])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0008 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0009 : Tree := (.leaf
    [o29x3937,o29x4095,o29x4243,o29x4097,o29x4240,o29x4241,o29x4242])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0010 : Tree := (.split [o29x4230, o29x4231, o29x4232,
    o29x4233, o29x4234, o29x4235, o29x4236, o29x4237,
   o29x4238, o29x3900] q29x3f1_part_0006 q29x3f1_part_0007 q29x3f1_part_0008 q29x3f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0011 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0012 : Tree := (.leaf [o29x4239, o29x4086])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0013 : Tree := (.leaf [o29x4245])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0014 : Tree := (.leaf [o29x4239,o29x4086])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0015 : Tree := (.leaf [o29x4086])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0016 : Tree := (.split [o29x4084, o29x4231, o29x3937,
    o29x4095, o29x4243, o29x4097, o29x4233, o29x4244] q29x3f1_part_0012 q29x3f1_part_0013
    q29x3f1_part_0014 q29x3f1_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0017 : Tree := (.split [o29x4198, o29x4199, o29x4200,
    o29x3887, o29x3941,
   o29x4201, o29x4202, o29x4203, o29x4204, o29x4205, o29x4206, o29x4207, o29x4208, o29x4209,
   o29x4210, o29x4211, o29x4212, o29x4213, o29x4214, o29x4215, o29x4216, o29x4217, o29x4218,
   o29x4219, o29x4220, o29x4221, o29x4222, o29x4223, o29x4224, o29x4225, o29x4226, o29x4227,
   o29x4228, o29x4229] q29x3f1_part_0005 q29x3f1_part_0010 q29x3f1_part_0011 q29x3f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0018 : Tree := (.leaf [o29x4203, o29x4215, o29x4227])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0019 : Tree := (.leaf [o29x3947,o29x3836,o29x4259,o29x4227])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0020 : Tree := (.leaf
    [o29x3947,o29x3836,o29x4215,o29x4260,o29x4227])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0021 : Tree := (.leaf [o29x3836])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0022 : Tree := (.split [o29x4199, o29x4201, o29x4206,
    o29x4232, o29x4214, o29x4223,
   o29x4242, o29x4258] q29x3f1_part_0018 q29x3f1_part_0019 q29x3f1_part_0020 q29x3f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0023 : Tree := (.leaf [o29x4264])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0025 : Tree := (.leaf [o29x4265])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0026 : Tree := (.leaf [o29x4266,o29x4264])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0027 : Tree := (.split [o29x3947, o29x4261, o29x4206,
    o29x3836, o29x4232, o29x3780, o29x4262, o29x4242,
   o29x4259, o29x4258, o29x4263] q29x3f1_part_0023 q29x3f1_part_0024 q29x3f1_part_0025
    q29x3f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0028 : Tree := (.leaf [o29x4201, o29x4262])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0029 : Tree := (.leaf [o29x4262,o29x4242,o29x4263])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0030 : Tree := (.leaf [o29x4201])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0031 : Tree := (.leaf [o29x4201,o29x4262,o29x4242,o29x4263])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0032 : Tree := (.split [o29x3947, o29x4267, o29x4206,
    o29x3836, o29x4232, o29x3780, o29x4268, o29x4260,
   o29x4259, o29x4258, o29x4227] q29x3f1_part_0028 q29x3f1_part_0029 q29x3f1_part_0030
    q29x3f1_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0033 : Tree := (.leaf [o29x4199, o29x4269, o29x4207,
    o29x4232])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0034 : Tree := (.leaf [o29x4269,o29x4232,o29x4258])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0035 : Tree := (.leaf [o29x4199,o29x4232,o29x4259,o29x4258])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0036 : Tree := (.leaf [o29x4199,o29x4269,o29x4207,o29x4097])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0037 : Tree := (.split [o29x4261, o29x4206, o29x3836,
    o29x3774, o29x4262, o29x4266, o29x4242, o29x4264,
   o29x4263] q29x3f1_part_0033 q29x3f1_part_0034 q29x3f1_part_0035 q29x3f1_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0038 : Tree := (.split [o29x4230, o29x4033, o29x4246,
    o29x3941, o29x4039, o29x4231, o29x4202, o29x4205,
   o29x3890, o29x4247, o29x3770, o29x4208, o29x4248, o29x4209, o29x4233, o29x4212, o29x4213,
   o29x4234, o29x4235, o29x4038, o29x3846, o29x4217, o29x4249, o29x3898, o29x4240, o29x4224,
   o29x4250, o29x4251, o29x4237, o29x4252, o29x4253, o29x4254, o29x4238, o29x4255, o29x4256,
   o29x4257, o29x3934] q29x3f1_part_0022 q29x3f1_part_0027 q29x3f1_part_0032 q29x3f1_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0039 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0040 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0041 : Tree := (.leaf [o29x4212])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0042 : Tree := (.leaf [o29x4273,o29x4274])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0043 : Tree := (.leaf [o29x4212])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0044 : Tree := (.split [o29x3947, o29x4205, o29x4235,
    o29x3846, o29x4250, o29x4251, o29x4254, o29x4256] q29x3f1_part_0040 q29x3f1_part_0041
    q29x3f1_part_0042 q29x3f1_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0045 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0046 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0047 : Tree := (.split [o29x4230, o29x3915, o29x3941,
    o29x4201, o29x3853, o29x4006, o29x4267, o29x4206,
   o29x3925, o29x3912, o29x4270, o29x4213, o29x4234, o29x4214, o29x4038, o29x4217, o29x4249,
   o29x3940, o29x4271, o29x4260, o29x4272, o29x4253, o29x4238, o29x4258, o29x4227] q29x3f1_part_0039
    q29x3f1_part_0044 q29x3f1_part_0045 q29x3f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0048 : Tree := (.leaf [o29x4084, o29x4291])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0049 : Tree := (.leaf [o29x4230,o29x4291])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0050 : Tree := (.leaf [o29x4084,o29x4245])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0051 : Tree := (.leaf [o29x4084,o29x4292,o29x4291])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0052 : Tree := (.split [o29x4198, o29x4200, o29x4288,
    o29x4289, o29x4203, o29x4269, o29x4290] q29x3f1_part_0048 q29x3f1_part_0049 q29x3f1_part_0050
    q29x3f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0053 : Tree := (.leaf [o29x4288, o29x4203, o29x4206,
   o29x4291])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0054 : Tree := (.leaf [o29x4288,o29x4294,o29x4291])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0055 : Tree := (.leaf [o29x4203,o29x4206,o29x4295])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0056 : Tree := (.leaf
    [o29x4288,o29x4203,o29x4294,o29x4291,o29x4290])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0057 : Tree := (.split [o29x4230, o29x4293, o29x4269,
    o29x3770, o29x4240] q29x3f1_part_0053 q29x3f1_part_0054 q29x3f1_part_0055 q29x3f1_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0058 : Tree := (.leaf [o29x4289,o29x4227])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0059 : Tree := (.leaf [o29x4289,o29x3770,o29x4232])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0060 : Tree := (.leaf [o29x3770,o29x4232,o29x4227])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0061 : Tree := (.leaf [o29x4289,o29x3770])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0062 : Tree := (.split
    [o29x4230,o29x4203,o29x4206,o29x4240,o29x4224] q29x3f1_part_0058 q29x3f1_part_0059
    q29x3f1_part_0060 q29x3f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0063 : Tree := (.leaf [o29x4084, o29x3828])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0064 : Tree := (.leaf [o29x3828])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0066 : Tree := (.leaf [o29x4084,o29x3828])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0067 : Tree := (.split [o29x4198, o29x4200, o29x4288,
    o29x4293, o29x4203, o29x4269, o29x4291, o29x4245,
   o29x4290] q29x3f1_part_0063 q29x3f1_part_0064 q29x3f1_part_0065 q29x3f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0068 : Tree := (.split [o29x4199, o29x3887, o29x4275,
    o29x3941, o29x4201, o29x4231, o29x4202, o29x3937,
   o29x4276, o29x4205, o29x4095, o29x4207, o29x4247, o29x4277, o29x4208, o29x4243, o29x4278,
   o29x4209, o29x4097, o29x4233, o29x4279, o29x4213, o29x4244, o29x4235, o29x4280, o29x4281,
   o29x4282, o29x4217, o29x4218, o29x4221, o29x4222, o29x4283, o29x4284, o29x4251, o29x4242,
   o29x4237, o29x4285, o29x4238, o29x4226, o29x4264, o29x4228, o29x4265, o29x4286, o29x4287]
    q29x3f1_part_0052 q29x3f1_part_0057 q29x3f1_part_0062 q29x3f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0069 : Tree := (.split [o29x4137, o29x4138, o29x4139,
    o29x4140, o29x4141, o29x4142, o29x4143, o29x4144,
   o29x4091, o29x4145, o29x4146, o29x4147, o29x4148, o29x4149, o29x4098, o29x4150, o29x4151,
   o29x4152, o29x4102, o29x4153, o29x4154, o29x4155, o29x4156, o29x4157, o29x4158, o29x4159,
   o29x4160, o29x4161, o29x4162, o29x4163, o29x4164, o29x4165, o29x4166, o29x4167, o29x4168,
   o29x4169, o29x4170, o29x4171, o29x4172, o29x4173, o29x4174, o29x4175, o29x4176, o29x4177,
   o29x4178, o29x4179, o29x4180, o29x4181, o29x4182, o29x4183, o29x4184, o29x4185, o29x4186,
   o29x4187, o29x4188, o29x4189, o29x4190, o29x4191, o29x4192, o29x3914, o29x4193, o29x4194,
   o29x4195, o29x4196, o29x4197] q29x3f1_part_0017 q29x3f1_part_0038 q29x3f1_part_0047
    q29x3f1_part_0068)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0070 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0071 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0072 : Tree := (.leaf [o29x4327, o29x3887, o29x4328,
    o29x4088])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0073 : Tree := (.leaf [o29x3887,o29x4328,o29x4233])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0074 : Tree := (.leaf
    [o29x3887,o29x4138,o29x4142,o29x4233,o29x4329])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0075 : Tree := (.leaf [o29x3887,o29x4328,o29x4330])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0076 : Tree := (.split [o29x4292, o29x4140, o29x4087,
    o29x4323, o29x4089, o29x4096, o29x4324, o29x4100,
   o29x4325, o29x4326] q29x3f1_part_0072 q29x3f1_part_0073 q29x3f1_part_0074 q29x3f1_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0077 : Tree := (.leaf
    [o29x3887,o29x3828,o29x3941,o29x4292,o29x4142,o29x4233,o29x4170,o29x4326])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0078 : Tree := (.leaf [o29x4326])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0081 : Tree := (.leaf [o29x3828])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0082 : Tree := (.split
    [o29x3887,o29x4138,o29x3941,o29x4292,o29x4142,o29x4233,o29x4170] q29x3f1_part_0078
    q29x3f1_part_0079 q29x3f1_part_0080 q29x3f1_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0083 : Tree := (.leaf [o29x4330])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0084 : Tree := (.leaf [o29x4233])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0085 : Tree := (.leaf [o29x4233])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0086 : Tree := (.leaf [o29x4233])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0087 : Tree := (.split
    [o29x3887,o29x4328,o29x3828,o29x4292,o29x4324,o29x4326] q29x3f1_part_0083 q29x3f1_part_0084
    q29x3f1_part_0085 q29x3f1_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0088 : Tree := (.split [o29x4198, o29x4139, o29x4289,
    o29x4231, o29x4202, o29x4141, o29x3937, o29x4276,
   o29x4269, o29x4144, o29x4091, o29x4261, o29x4146, o29x4149, o29x4247, o29x4208, o29x4243,
   o29x4278, o29x4209, o29x4313, o29x4279, o29x4314, o29x4213, o29x4153, o29x4216, o29x4291,
   o29x4218, o29x4160, o29x4315, o29x4284, o29x4316, o29x4168, o29x4317, o29x4318, o29x4171,
   o29x4172, o29x4319, o29x4226, o29x4320, o29x4184, o29x4122, o29x4321, o29x4190, o29x4322]
    q29x3f1_part_0076 q29x3f1_part_0077 q29x3f1_part_0082 q29x3f1_part_0087)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0089 : Tree := (.leaf [o29x4083, o29x4239, o29x4335,
    o29x4336, o29x4337, o29x4338,
   o29x4339, o29x4153, o29x4322])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0090 : Tree := (.leaf [o29x4083, o29x4291])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0091 : Tree := (.leaf [o29x4291])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0092 : Tree := (.leaf [o29x4239,o29x4170])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0093 : Tree := (.leaf [o29x4292,o29x4291])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0094 : Tree := (.split [o29x3887, o29x4139, o29x4231,
    o29x4202, o29x4142, o29x3937, o29x4340, o29x4269,
   o29x4146, o29x4206, o29x4149, o29x4233, o29x4213, o29x4153, o29x4160, o29x4171, o29x4226,
   o29x4191] q29x3f1_part_0090 q29x3f1_part_0091 q29x3f1_part_0092 q29x3f1_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0095 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0096 : Tree := (.leaf [o29x4202,o29x4341,o29x4145,o29x4342])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0097 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0098 : Tree := (.leaf [o29x4335,o29x4202])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0099 : Tree := (.split [o29x4083, o29x4239, o29x4336,
    o29x4142, o29x4340, o29x4090, o29x4146, o29x4206,
   o29x4149, o29x4338, o29x4153, o29x4106] q29x3f1_part_0095 q29x3f1_part_0096 q29x3f1_part_0097
    q29x3f1_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0100 : Tree := (.leaf [o29x4083, o29x4346])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0101 : Tree := (.leaf [o29x4292,o29x4142,o29x4090,o29x4233])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0102 : Tree := (.leaf [o29x4239])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0103 : Tree := (.leaf [o29x4083,o29x4346])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0104 : Tree := (.split [o29x4335, o29x4139, o29x4231,
    o29x4336, o29x4202, o29x4343, o29x4344, o29x4269,
   o29x4146, o29x4149, o29x4324, o29x4153, o29x4345, o29x4316, o29x4319, o29x4322] q29x3f1_part_0100
    q29x3f1_part_0101 q29x3f1_part_0102 q29x3f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0105 : Tree := (.split [o29x4198, o29x4138, o29x4086,
    o29x4140, o29x4141, o29x4087, o29x4091, o29x4331,
   o29x4148, o29x4247, o29x4243, o29x4096, o29x4278, o29x4210, o29x4100, o29x4212, o29x4150,
   o29x4101, o29x4103, o29x4332, o29x4218, o29x4315, o29x4333, o29x4167, o29x4334, o29x4172,
   o29x4184, o29x4135] q29x3f1_part_0089 q29x3f1_part_0094 q29x3f1_part_0099 q29x3f1_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0106 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0107 : Tree := (.leaf [o29x4198, o29x4327])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0108 : Tree := (.leaf [o29x3887,o29x4144])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0109 : Tree := (.leaf [o29x4198,o29x3887,o29x4144])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0110 : Tree := (.leaf [o29x4327,o29x4144])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0111 : Tree := (.split [o29x3937, o29x4091, o29x4146,
    o29x4209, o29x4314, o29x4160, o29x4284, o29x4172,
   o29x4226] q29x3f1_part_0107 q29x3f1_part_0108 q29x3f1_part_0109 q29x3f1_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0112 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0113 : Tree := (.leaf [o29x4144])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0114 : Tree := (.leaf [o29x4144])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0115 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0116 : Tree := (.split [o29x4198, o29x4327, o29x4336,
    o29x4088, o29x4091, o29x4146, o29x4209, o29x4360] q29x3f1_part_0112 q29x3f1_part_0113
    q29x3f1_part_0114 q29x3f1_part_0115)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0117 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0118 : Tree := (.split [o29x4328, o29x3828, o29x4139,
    o29x4289, o29x4292, o29x4202, o29x4276, o29x4323,
   o29x4344, o29x4347, o29x4089, o29x4269, o29x4092, o29x4348, o29x4261, o29x4247, o29x4349,
   o29x4337, o29x4350, o29x4243, o29x4096, o29x4351, o29x4324, o29x4100, o29x4352, o29x4353,
   o29x4345, o29x4218, o29x4354, o29x4325, o29x4355, o29x4317, o29x4356, o29x4357, o29x4358,
   o29x4237, o29x4318, o29x4319, o29x4359, o29x4330, o29x4326] q29x3f1_part_0106 q29x3f1_part_0111
    q29x3f1_part_0116 q29x3f1_part_0117)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0119 : Tree := (.split [o29x4084, o29x4199, o29x4296,
    o29x4275, o29x4203, o29x4297, o29x4143, o29x4205,
   o29x4095, o29x4207, o29x4277, o29x4298, o29x4299, o29x4300, o29x4097, o29x4211, o29x4301,
   o29x4244, o29x4280, o29x4302, o29x4282, o29x4154, o29x4161, o29x4303, o29x4221, o29x4222,
   o29x4283, o29x4304, o29x4165, o29x4305, o29x4169, o29x4117, o29x4306, o29x4238, o29x4307,
   o29x4308, o29x4309, o29x4310, o29x4290, o29x4228, o29x4311, o29x4287, o29x4131, o29x4132,
   o29x4312] q29x3f1_part_0071 q29x3f1_part_0088 q29x3f1_part_0105 q29x3f1_part_0118)
/-- Generated certificate helper. -/
noncomputable def q29x3f1_part_0120 : Tree := (.split [] q29x3f1_part_0004 q29x3f1_part_0069
    q29x3f1_part_0070 q29x3f1_part_0119)

/-- Generated certificate tree. -/
noncomputable def q29x3f1 : Tree := q29x3f1_part_0120
theorem okq29x3f1 : (covered 29 dirs29 (1, 2, 4) (-1, 0, 0) (0, 1, 1) q29x3f1 |||
  (sunMask% [
      "8z19/1z3201/2z1663/1z65/202z21/8z195/8z264/20000004z139/10000000001z98/2z11/4z",
      "227/4808z49/2z359/80000000008z349/8z322/100800004z524/6z16/800002z1120/4420000",
      "01z187/880004z24/4z264/22z59/2z445/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
