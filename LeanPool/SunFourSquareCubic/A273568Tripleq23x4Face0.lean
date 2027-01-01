/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x4 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x4f0` for the tripleq23x4face0 case. -/
noncomputable def q23x4f0_part_0000 : Tree := (.leaf [o23x4066, o23x4067, o23x4068,
    o23x4069, o23x4070])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0001 : Tree := (.leaf [o23x4068,o23x4071])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0002 : Tree := (.leaf [o23x4070,o23x4072])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0003 : Tree := (.leaf
    [o23x4073,o23x4067,o23x4074,o23x4068,o23x4069])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0004 : Tree := (.split [o23x4056,
    o23x4057, o23x4058, o23x4059, o23x4060, o23x4061, o23x4062, o23x4063, o23x4064, o23x4065]
    q23x4f0_part_0000 q23x4f0_part_0001 q23x4f0_part_0002 q23x4f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0005 : Tree := (.leaf [o23x4074, o23x4061, o23x4063])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0006 : Tree := (.leaf [o23x4077,o23x4074])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0007 : Tree := (.leaf [o23x4078,o23x4079,o23x4061])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0008 : Tree := (.leaf [o23x4077,o23x4074])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0009 : Tree := (.split [o23x4057, o23x4058, o23x4059,
    o23x4060, o23x4075, o23x4076, o23x4068, o23x4062,
   o23x4071] q23x4f0_part_0005 q23x4f0_part_0006 q23x4f0_part_0007 q23x4f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0010 : Tree := (.leaf [o23x4078, o23x4081, o23x4057,
    o23x4060])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0011 : Tree := (.leaf [o23x4078,o23x4081,o23x4060,o23x4071])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0012 : Tree := (.leaf [o23x4082,o23x4078,o23x4081])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0013 : Tree := (.leaf [o23x4057,o23x4058,o23x4060,o23x4071])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0014 : Tree := (.split [o23x4056, o23x4059, o23x4061,
    o23x4076, o23x4062, o23x4063, o23x4064, o23x4065,
   o23x4080] q23x4f0_part_0010 q23x4f0_part_0011 q23x4f0_part_0012 q23x4f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0015 : Tree := (.leaf [o23x4067])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0016 : Tree := (.leaf [o23x4076])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0017 : Tree := (.leaf [o23x4076])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0018 : Tree := (.leaf [o23x4067])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0019 : Tree := (.split
    [o23x4073,o23x4057,o23x4058,o23x4060,o23x4074,o23x4068,o23x4069] q23x4f0_part_0015
    q23x4f0_part_0016 q23x4f0_part_0017 q23x4f0_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0020 : Tree := (.split [o23x4015, o23x4016, o23x4017,
    o23x4018, o23x4019, o23x4020, o23x4021,
    o23x4022, o23x4023, o23x4024, o23x4025, o23x4026, o23x4027, o23x4028, o23x4029, o23x4030,
    o23x4031, o23x4032, o23x4033, o23x4034, o23x4035, o23x4036, o23x4037, o23x4038, o23x4039,
    o23x4040, o23x4041, o23x4042, o23x4043, o23x4044, o23x4045, o23x4046, o23x4047, o23x4048,
    o23x4049, o23x4050, o23x4051, o23x4052, o23x4053, o23x4054, o23x4055] q23x4f0_part_0004
    q23x4f0_part_0009 q23x4f0_part_0014 q23x4f0_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0021 : Tree := (.leaf [o23x4017, o23x4078, o23x4079,
    o23x4060, o23x4038, o23x4044, o23x4068, o23x4049,
   o23x4116])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0022 : Tree := (.leaf
    [o23x4078,o23x4117,o23x4118,o23x4119,o23x4120,o23x4121,o23x4122,o23x4123])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0023 : Tree := (.leaf [o23x4078, o23x4124, o23x4079,
    o23x4125, o23x4118, o23x4119, o23x4121, o23x4122,
   o23x4049, o23x4123])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0024 : Tree := (.leaf
    [o23x4126,o23x4117,o23x4060,o23x4120,o23x4122,o23x4049,o23x4123,o23x4127,o23x4116])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0025 : Tree := (.split [o23x4016, o23x4018,
   o23x4019, o23x4020, o23x4110, o23x4058, o23x4022, o23x4024, o23x4026, o23x4111, o23x4112,
   o23x4113, o23x4031, o23x4077, o23x4074, o23x4114, o23x4115, o23x4046, o23x4047, o23x4055]
    q23x4f0_part_0021 q23x4f0_part_0022 q23x4f0_part_0023 q23x4f0_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0026 : Tree := (.leaf [o23x4020, o23x4058,
   o23x4140, o23x4119, o23x4077, o23x4055])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0027 : Tree := (.leaf
    [o23x4141,o23x4142,o23x4143,o23x4144,o23x4145,o23x4146,o23x4147,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0028 : Tree := (.leaf
    [o23x4019,o23x4141,o23x4149,o23x4119,o23x4145,o23x4147,o23x4150])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0029 : Tree := (.leaf [o23x4141,o23x4143,o23x4077,o23x4055])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0030 : Tree := (.split [o23x4016, o23x4078, o23x4128,
    o23x4124, o23x4129, o23x4117, o23x4130, o23x4022,
   o23x4131, o23x4132, o23x4118, o23x4112, o23x4133, o23x4120, o23x4134, o23x4135, o23x4136,
   o23x4121, o23x4115, o23x4137, o23x4123, o23x4138, o23x4139] q23x4f0_part_0026 q23x4f0_part_0027
    q23x4f0_part_0028 q23x4f0_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0031 : Tree := (.leaf [o23x4024, o23x4079, o23x4114,
    o23x4046, o23x4153])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0032 : Tree := (.leaf
    [o23x4154,o23x4155,o23x4118,o23x4112,o23x4120,o23x4153,o23x4147,o23x4137,o23x4150])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0033 : Tree := (.leaf
    [o23x4154,o23x4155,o23x4079,o23x4114,o23x4153,o23x4147,o23x4137,o23x4150])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0034 : Tree := (.leaf [o23x4058, o23x4024, o23x4079,
    o23x4118, o23x4112, o23x4120, o23x4077, o23x4114,
   o23x4046, o23x4055])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0035 : Tree := (.split [o23x4016, o23x4018, o23x4078,
    o23x4019, o23x4124, o23x4129, o23x4149, o23x4022,
   o23x4151, o23x4026, o23x4125, o23x4111, o23x4031, o23x4119, o23x4152, o23x4037, o23x4121,
   o23x4122, o23x4123] q23x4f0_part_0031 q23x4f0_part_0032 q23x4f0_part_0033 q23x4f0_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0036 : Tree := (.leaf [o23x4016, o23x4047])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0037 : Tree := (.leaf
    [o23x4162,o23x4163,o23x4124,o23x4130,o23x4131])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0038 : Tree := (.leaf
    [o23x4016,o23x4078,o23x4124,o23x4131,o23x4111])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0039 : Tree := (.leaf
    [o23x4130,o23x4131,o23x4164,o23x4165,o23x4166])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0040 : Tree := (.split [o23x4018, o23x4020, o23x4058,
    o23x4117, o23x4024, o23x4156, o23x4140, o23x4143,
   o23x4060, o23x4118, o23x4112, o23x4120, o23x4157, o23x4158, o23x4077, o23x4037, o23x4134,
   o23x4135, o23x4074, o23x4115, o23x4046, o23x4159, o23x4123, o23x4055, o23x4160, o23x4161]
    q23x4f0_part_0036 q23x4f0_part_0037 q23x4f0_part_0038 q23x4f0_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0041 : Tree := (.split [o23x4083, o23x4084, o23x4057,
    o23x4021, o23x4085, o23x4086, o23x4087, o23x4023,
   o23x4075, o23x4027, o23x4088, o23x4028, o23x4089, o23x4090, o23x4091, o23x4033, o23x4092,
   o23x4093, o23x4094, o23x4095, o23x4096, o23x4097, o23x4040, o23x4045, o23x4098, o23x4099,
   o23x4076, o23x4100, o23x4101, o23x4102, o23x4071, o23x4103, o23x4104, o23x4105, o23x4106,
   o23x4050, o23x4107, o23x4051, o23x4108, o23x4080, o23x4109] q23x4f0_part_0025 q23x4f0_part_0030
    q23x4f0_part_0035 q23x4f0_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0042 : Tree := (.leaf [o23x4063, o23x4052])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0043 : Tree := (.leaf [o23x4075,o23x4173])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0044 : Tree := (.leaf [o23x4174,o23x4063])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0045 : Tree := (.leaf [o23x4075,o23x4173,o23x4063])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0046 : Tree := (.split [o23x4015, o23x4082, o23x4017,
    o23x4081, o23x4056,
   o23x4027, o23x4038, o23x4061, o23x4153, o23x4051, o23x4172] q23x4f0_part_0042 q23x4f0_part_0043
    q23x4f0_part_0044 q23x4f0_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0047 : Tree := (.leaf [o23x4015, o23x4082,
   o23x4154, o23x4017, o23x4081, o23x4061, o23x4177])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0048 : Tree := (.leaf
    [o23x4178,o23x4154,o23x4057,o23x4179,o23x4122,o23x4180])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0049 : Tree := (.leaf
    [o23x4015,o23x4178,o23x4082,o23x4081,o23x4179,o23x4180])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0050 : Tree := (.leaf
    [o23x4017,o23x4057,o23x4024,o23x4181,o23x4046,o23x4122])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0051 : Tree := (.split [o23x4084, o23x4124, o23x4075,
    o23x4027, o23x4028, o23x4092, o23x4175, o23x4097,
   o23x4176, o23x4121, o23x4153, o23x4103, o23x4051, o23x4123] q23x4f0_part_0047 q23x4f0_part_0048
    q23x4f0_part_0049 q23x4f0_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0052 : Tree := (.leaf [o23x4184, o23x4185, o23x4035,
    o23x4186])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0053 : Tree := (.leaf
    [o23x4178,o23x4187,o23x4185,o23x4035,o23x4123])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0054 : Tree := (.leaf
    [o23x4178,o23x4188,o23x4189,o23x4187,o23x4185])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0055 : Tree := (.leaf [o23x4027,o23x4051])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0056 : Tree := (.split [o23x4015, o23x4082, o23x4154,
    o23x4017, o23x4081, o23x4056, o23x4182, o23x4075,
   o23x4183, o23x4061, o23x4153, o23x4177] q23x4f0_part_0052 q23x4f0_part_0053 q23x4f0_part_0054
    q23x4f0_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0057 : Tree := (.leaf [o23x4015, o23x4081, o23x4059,
    o23x4039, o23x4121, o23x4061, o23x4190])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0058 : Tree := (.leaf
    [o23x4084,o23x4124,o23x4121,o23x4181,o23x4153,o23x4103,o23x4123])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0059 : Tree := (.leaf
    [o23x4015,o23x4084,o23x4081,o23x4124,o23x4175,o23x4121,o23x4061,o23x4153])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0060 : Tree := (.leaf
    [o23x4084,o23x4058,o23x4074,o23x4115,o23x4068,o23x4103])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0061 : Tree := (.split [o23x4017, o23x4057, o23x4024,
    o23x4075, o23x4027, o23x4028, o23x4113, o23x4092,
   o23x4173, o23x4038, o23x4097, o23x4044, o23x4046, o23x4049, o23x4051, o23x4055] q23x4f0_part_0057
    q23x4f0_part_0058 q23x4f0_part_0059 q23x4f0_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0062 : Tree := (.split [o23x4016, o23x4083, o23x4018,
    o23x4078, o23x4019, o23x4020, o23x4021, o23x4086,
   o23x4167, o23x4022, o23x4087, o23x4023, o23x4025, o23x4079, o23x4026, o23x4125, o23x4088,
   o23x4111, o23x4029, o23x4119, o23x4033, o23x4152, o23x4036, o23x4037, o23x4168, o23x4169,
   o23x4040, o23x4114, o23x4043, o23x4045, o23x4098, o23x4170, o23x4076, o23x4048, o23x4171,
   o23x4071, o23x4108, o23x4080] q23x4f0_part_0046 q23x4f0_part_0051 q23x4f0_part_0056
    q23x4f0_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0063 : Tree := (.leaf [o23x4067, o23x4206])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0064 : Tree := (.leaf [o23x4076,o23x4206])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0065 : Tree := (.leaf [o23x4041,o23x4076,o23x4108])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0066 : Tree := (.leaf [o23x4067,o23x4206])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0067 : Tree := (.split [o23x4073, o23x4201, o23x4202,
    o23x4203, o23x4022, o23x4204, o23x4033, o23x4205,
   o23x4038, o23x4044, o23x4068] q23x4f0_part_0063 q23x4f0_part_0064 q23x4f0_part_0065
    q23x4f0_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0068 : Tree := (.leaf [o23x4073, o23x4201, o23x4211,
    o23x4022, o23x4044, o23x4206, o23x4108])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0069 : Tree := (.leaf [o23x4083, o23x4131, o23x4212,
    o23x4118, o23x4213, o23x4135, o23x4165, o23x4206,
   o23x4166, o23x4123, o23x4108, o23x4080])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0070 : Tree := (.leaf
    [o23x4083,o23x4022,o23x4045,o23x4122,o23x4050,o23x4123,o23x4108,o23x4080])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0071 : Tree := (.leaf
    [o23x4073,o23x4211,o23x4212,o23x4213,o23x4165,o23x4122,o23x4206])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0072 : Tree := (.split [o23x4203, o23x4140, o23x4089,
    o23x4112, o23x4207, o23x4033, o23x4134, o23x4040,
   o23x4208, o23x4098, o23x4076, o23x4068, o23x4209, o23x4100, o23x4102, o23x4210, o23x4103,
   o23x4065] q23x4f0_part_0068 q23x4f0_part_0069 q23x4f0_part_0070 q23x4f0_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0073 : Tree := (.leaf [o23x4201,
   o23x4059, o23x4026, o23x4111, o23x4041, o23x4053])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0074 : Tree := (.leaf
    [o23x4203,o23x4140,o23x4026,o23x4111,o23x4112,o23x4210,o23x4103])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0075 : Tree := (.leaf
    [o23x4201,o23x4110,o23x4059,o23x4026,o23x4111,o23x4053])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0076 : Tree := (.leaf [o23x4073,o23x4201,o23x4117])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0077 : Tree := (.split [o23x4083, o23x4017, o23x4022,
    o23x4204, o23x4025, o23x4033, o23x4038, o23x4040,
   o23x4044, o23x4045, o23x4076, o23x4068, o23x4065, o23x4050, o23x4108] q23x4f0_part_0073
    q23x4f0_part_0074 q23x4f0_part_0075 q23x4f0_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0078 : Tree := (.leaf [o23x4067, o23x4215])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0079 : Tree := (.leaf [o23x4033,o23x4215])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0080 : Tree := (.leaf [o23x4033])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0081 : Tree := (.leaf [o23x4216,o23x4215])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0082 : Tree := (.split [o23x4073, o23x4201, o23x4117,
    o23x4211, o23x4212, o23x4205, o23x4214, o23x4044,
   o23x4076, o23x4206] q23x4f0_part_0078 q23x4f0_part_0079 q23x4f0_part_0080 q23x4f0_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0083 : Tree := (.split [o23x4016, o23x4126, o23x4018,
    o23x4020, o23x4057, o23x4021, o23x4128, o23x4058,
   o23x4085, o23x4086, o23x4087, o23x4023, o23x4060, o23x4075, o23x4191, o23x4028, o23x4090,
   o23x4192, o23x4093, o23x4173, o23x4077, o23x4037, o23x4193, o23x4194, o23x4097, o23x4074,
   o23x4115, o23x4046, o23x4047, o23x4062, o23x4195, o23x4196, o23x4101, o23x4197, o23x4071,
   o23x4049, o23x4107, o23x4051, o23x4127, o23x4116, o23x4198, o23x4199, o23x4200, o23x4055]
    q23x4f0_part_0067 q23x4f0_part_0072 q23x4f0_part_0077 q23x4f0_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0084 : Tree := (.split [o23x3953, o23x3954, o23x3955,
    o23x3956, o23x3957, o23x3958, o23x3959,
    o23x3960, o23x3961, o23x3962, o23x3963, o23x3964, o23x3965, o23x3966, o23x3967, o23x3968,
    o23x3969, o23x3970, o23x3971, o23x3972, o23x3973, o23x3974, o23x3975, o23x3976, o23x3977,
    o23x3978, o23x3979, o23x3980, o23x3981, o23x3982, o23x3983, o23x3984, o23x3985, o23x3986,
    o23x3987, o23x3988, o23x3989, o23x3990, o23x3991, o23x3992, o23x3993, o23x3994, o23x3995,
    o23x3996, o23x3997, o23x3998, o23x3999, o23x4000, o23x4001, o23x4002, o23x4003, o23x4004,
    o23x4005, o23x4006, o23x4007, o23x4008, o23x4009, o23x4010, o23x4011, o23x4012, o23x4013,
    o23x4014] q23x4f0_part_0020 q23x4f0_part_0041 q23x4f0_part_0062 q23x4f0_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0085 : Tree := (.leaf [o23x4261, o23x4128, o23x3958,
    o23x3959, o23x4262, o23x4096, o23x4263, o23x4004,
   o23x4264])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0086 : Tree := (.leaf
    [o23x4154,o23x4265,o23x4213,o23x4096,o23x4266,o23x4267,o23x4264])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0087 : Tree := (.leaf [o23x4178,o23x4154,o23x4096,o23x4107])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0088 : Tree := (.leaf [o23x4268,o23x4128,o23x4269,o23x4270])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0089 : Tree := (.split [o23x4057, o23x3956, o23x4124,
    o23x4086, o23x4087, o23x4174,
   o23x4143, o23x3966, o23x4075, o23x4027, o23x4028, o23x4207, o23x4093, o23x4254, o23x4045,
   o23x4255, o23x4256, o23x4257, o23x4258, o23x3992, o23x4099, o23x3999, o23x4259, o23x4260]
    q23x4f0_part_0085 q23x4f0_part_0086 q23x4f0_part_0087 q23x4f0_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0090 : Tree := (.leaf [o23x4178, o23x4154, o23x4086,
   o23x4279])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0091 : Tree := (.leaf [o23x4178,o23x4269,o23x4279])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0092 : Tree := (.leaf [o23x4178,o23x4154])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0093 : Tree := (.leaf [o23x4268,o23x4269,o23x4279])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0094 : Tree := (.split [o23x4271, o23x4272, o23x4273,
    o23x4124, o23x4274, o23x4275, o23x4276, o23x4277,
   o23x3985, o23x4256, o23x4257, o23x4266, o23x4278] q23x4f0_part_0090 q23x4f0_part_0091
    q23x4f0_part_0092 q23x4f0_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0095 : Tree := (.leaf [o23x4155])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0096 : Tree := (.leaf [o23x4283])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0097 : Tree := (.leaf [o23x4283])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0098 : Tree := (.leaf [o23x4264])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0099 : Tree := (.split [o23x4178, o23x4154, o23x4273,
    o23x4057, o23x3956, o23x4124, o23x4086, o23x4087,
   o23x4174, o23x4075, o23x4189, o23x4207, o23x4093, o23x4275, o23x4276, o23x4096, o23x4254,
   o23x4280, o23x4281, o23x4266, o23x4282] q23x4f0_part_0095 q23x4f0_part_0096 q23x4f0_part_0097
    q23x4f0_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0100 : Tree := (.leaf [o23x4270])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0101 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0102 : Tree := (.leaf [o23x4124,o23x4267])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0103 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0104 : Tree := (.split [o23x4268, o23x4265, o23x4057,
    o23x4086, o23x4284, o23x4075, o23x4269, o23x4279,
   o23x4278] q23x4f0_part_0100 q23x4f0_part_0101 q23x4f0_part_0102 q23x4f0_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0105 : Tree := (.split [o23x4083, o23x4243,
   o23x4084, o23x3957, o23x4085, o23x4142, o23x3960, o23x3965, o23x3967, o23x4118, o23x4112,
   o23x4144, o23x3972, o23x4033, o23x4092, o23x4034, o23x4244, o23x4245, o23x4246, o23x4247,
   o23x4248, o23x4249, o23x4250, o23x4122, o23x4076, o23x4103, o23x4001, o23x4123, o23x4251,
   o23x4252, o23x4253] q23x4f0_part_0089 q23x4f0_part_0094 q23x4f0_part_0099 q23x4f0_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0106 : Tree := (.leaf [o23x4265, o23x4075, o23x4269,
    o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0107 : Tree := (.leaf [o23x4295,o23x4265,o23x4269])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0108 : Tree := (.leaf [o23x4075,o23x4189,o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0109 : Tree := (.leaf [o23x4268,o23x4269,o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0110 : Tree := (.split [o23x4124, o23x4294, o23x4122,
    o23x4001,
   o23x4123] q23x4f0_part_0106 q23x4f0_part_0107 q23x4f0_part_0108 q23x4f0_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0111 : Tree := (.leaf [o23x4248,
   o23x4122])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0112 : Tree := (.leaf [o23x4300])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0113 : Tree := (.leaf [o23x4122])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0114 : Tree := (.leaf [o23x4268,o23x4248])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0115 : Tree := (.split [o23x4295, o23x4269, o23x4296,
    o23x4297, o23x4165, o23x4298, o23x4299] q23x4f0_part_0111 q23x4f0_part_0112 q23x4f0_part_0113
    q23x4f0_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0116 : Tree := (.leaf [o23x4155,o23x4123])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0117 : Tree := (.leaf
    [o23x4269,o23x4301,o23x4302,o23x4294,o23x4298])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0118 : Tree := (.leaf
    [o23x4155,o23x4269,o23x4301,o23x4303,o23x4123])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0119 : Tree := (.leaf
    [o23x4269,o23x4302,o23x4294,o23x4248,o23x4298])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0120 : Tree := (.split [o23x4124,o23x4075,o23x4189,o23x4122]
    q23x4f0_part_0116 q23x4f0_part_0117 q23x4f0_part_0118 q23x4f0_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0121 : Tree := (.leaf [o23x4304])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0122 : Tree := (.leaf [o23x4304])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0123 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0124 : Tree := (.leaf [o23x4304])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0125 : Tree := (.split [o23x4268,o23x4269,o23x4299,o23x4300]
    q23x4f0_part_0121 q23x4f0_part_0122 q23x4f0_part_0123 q23x4f0_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0126 : Tree := (.split [o23x4271, o23x4272, o23x4285,
    o23x4286, o23x4273, o23x3957, o23x4287, o23x4288,
   o23x4142, o23x4289, o23x4274, o23x4191, o23x4034, o23x4276, o23x4246, o23x4290, o23x4257,
   o23x4291, o23x4292, o23x4278, o23x4293] q23x4f0_part_0110 q23x4f0_part_0115 q23x4f0_part_0120
    q23x4f0_part_0125)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0127 : Tree := (.leaf [o23x4019, o23x3958, o23x4086,
    o23x4254])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0128 : Tree := (.leaf [o23x4285,o23x4301,o23x4311])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0129 : Tree := (.leaf [o23x4019,o23x3958,o23x4301])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0130 : Tree := (.leaf [o23x4285,o23x4085,o23x4244])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0131 : Tree := (.split [o23x4178, o23x4154, o23x4155,
    o23x3956,
   o23x3957, o23x4092, o23x4248, o23x4103] q23x4f0_part_0127 q23x4f0_part_0128 q23x4f0_part_0129
    q23x4f0_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0132 : Tree := (.leaf [o23x4178, o23x3956, o23x4274])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0133 : Tree := (.leaf [o23x4274,o23x4303,o23x4147])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0134 : Tree := (.leaf [o23x4178,o23x3956])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0135 : Tree := (.leaf [o23x4274,o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0136 : Tree := (.split [o23x4271, o23x4272, o23x4286,
    o23x4154, o23x4155, o23x3957, o23x4287, o23x4301,
   o23x4290, o23x4293] q23x4f0_part_0132 q23x4f0_part_0133 q23x4f0_part_0134 q23x4f0_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0137 : Tree := (.leaf [o23x4313, o23x4019])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0138 : Tree := (.leaf [o23x4272,o23x4313,o23x4019,o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0139 : Tree := (.leaf [o23x4313,o23x4019,o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0140 : Tree := (.leaf [o23x4272,o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0141 : Tree := (.split [o23x4178, o23x4154, o23x4155,
    o23x3956, o23x3958, o23x4118, o23x4301, o23x4092,
   o23x4312, o23x4311] q23x4f0_part_0137 q23x4f0_part_0138 q23x4f0_part_0139 q23x4f0_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0142 : Tree := (.leaf [o23x4178, o23x4154])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0143 : Tree := (.leaf [o23x4154,o23x4155,o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0144 : Tree := (.leaf [o23x4178,o23x4154,o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0145 : Tree := (.leaf [o23x4154,o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0146 : Tree := (.split [o23x4271, o23x4272, o23x4286,
    o23x3957, o23x4274, o23x4244, o23x4245, o23x4248,
   o23x4290, o23x4103, o23x4001] q23x4f0_part_0142 q23x4f0_part_0143 q23x4f0_part_0144
    q23x4f0_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0147 : Tree := (.split [o23x4083, o23x4283, o23x4243,
    o23x4273, o23x4124, o23x4305, o23x4288, o23x4204,
   o23x4289, o23x4174, o23x3965, o23x3967, o23x4212, o23x4075, o23x4189, o23x4213, o23x3972,
   o23x4034, o23x4275, o23x4173, o23x4276, o23x3979, o23x4280, o23x4306, o23x4249, o23x3985,
   o23x4307, o23x4308, o23x4250, o23x4257, o23x4309, o23x4122, o23x4266, o23x4170, o23x4267,
   o23x3999, o23x4123, o23x4310, o23x4252] q23x4f0_part_0131 q23x4f0_part_0136 q23x4f0_part_0141
    q23x4f0_part_0146)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0148 : Tree := (.leaf [o23x4034, o23x4193,
   o23x4245, o23x4315])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0149 : Tree := (.leaf [o23x4287,o23x4304,o23x4034,o23x4193])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0150 : Tree := (.leaf [o23x4193])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0151 : Tree := (.leaf [o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0152 : Tree := (.leaf [o23x4287])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0153 : Tree := (.leaf [o23x4287,o23x4193])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0154 : Tree := (.split [o23x4034,o23x4245] q23x4f0_part_0150
    q23x4f0_part_0151 q23x4f0_part_0152 q23x4f0_part_0153)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0155 : Tree := (.leaf [o23x4034])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0156 : Tree := (.leaf [o23x4034])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0157 : Tree := (.leaf [o23x4034])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0158 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0159 : Tree := (.split [o23x4193,o23x4245,o23x4315]
    q23x4f0_part_0155 q23x4f0_part_0156 q23x4f0_part_0157 q23x4f0_part_0158)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0160 : Tree := (.split [o23x4268, o23x4271, o23x4272,
    o23x4265, o23x4314, o23x3957, o23x4191, o23x4269,
   o23x4244, o23x4276, o23x4246, o23x4279, o23x4278, o23x4300] q23x4f0_part_0148 q23x4f0_part_0149
    q23x4f0_part_0154 q23x4f0_part_0159)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0161 : Tree := (.split [o23x4217, o23x4218, o23x4163,
    o23x4219, o23x4141, o23x4129, o23x4117, o23x4220,
   o23x4167, o23x4221, o23x4131, o23x3964, o23x4132, o23x4187, o23x4222, o23x4088, o23x4223,
   o23x4224, o23x3973, o23x4192, o23x4120, o23x4225, o23x4226, o23x4227, o23x4135, o23x4228,
   o23x4136, o23x4229, o23x4230, o23x4231, o23x4232, o23x4153, o23x4233, o23x4234, o23x4101,
   o23x4146, o23x4050, o23x4235, o23x4236, o23x4237, o23x4006, o23x4138, o23x4238, o23x4150,
   o23x4239, o23x4240, o23x4241, o23x4242, o23x4139, o23x4012] q23x4f0_part_0105 q23x4f0_part_0126
    q23x4f0_part_0147 q23x4f0_part_0160)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0162 : Tree := (.leaf [o23x4015,
   o23x3975])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0163 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0164 : Tree := (.leaf [o23x4015])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0165 : Tree := (.leaf [o23x4015,o23x3975])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0166 : Tree := (.split [o23x4082, o23x4283, o23x4081,
    o23x4056, o23x4327,
   o23x4188, o23x3959, o23x3967, o23x4328, o23x4185, o23x4036, o23x4329] q23x4f0_part_0162
    q23x4f0_part_0163 q23x4f0_part_0164 q23x4f0_part_0165)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0167 : Tree := (.leaf [o23x4082, o23x4283, o23x4327,
    o23x4036,
   o23x4329, o23x4181])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0168 : Tree := (.leaf [o23x4313,o23x4334,o23x4306,o23x4237])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0169 : Tree := (.leaf
    [o23x4082,o23x4313,o23x4283,o23x4334,o23x4036,o23x4181])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0170 : Tree := (.leaf [o23x3966,o23x4335,o23x4237])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0171 : Tree := (.split [o23x4330, o23x4155, o23x4188,
    o23x3959, o23x3967, o23x4328, o23x4284, o23x4223,
   o23x4331, o23x4332, o23x3976, o23x4333] q23x4f0_part_0167 q23x4f0_part_0168 q23x4f0_part_0169
    q23x4f0_part_0170)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0172 : Tree := (.leaf [o23x4313, o23x3959, o23x3967])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0173 : Tree := (.leaf [o23x4313,o23x3959,o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0174 : Tree := (.leaf [o23x4313,o23x3959,o23x4334])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0175 : Tree := (.leaf [o23x4313,o23x3959,o23x3967])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0176 : Tree := (.split [o23x4082, o23x4283, o23x4155,
    o23x4056, o23x4327, o23x4336, o23x4188, o23x4328,
   o23x4036, o23x4332, o23x4329] q23x4f0_part_0172 q23x4f0_part_0173 q23x4f0_part_0174
    q23x4f0_part_0175)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0177 : Tree := (.leaf [o23x4015, o23x4327, o23x3975,
    o23x4181])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0178 : Tree := (.leaf [o23x4332])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0179 : Tree := (.leaf
    [o23x4283,o23x4327,o23x4188,o23x4328,o23x4181])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0180 : Tree := (.leaf [o23x3970,o23x3975])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0181 : Tree := (.split [o23x4082, o23x4155, o23x3959,
    o23x4079, o23x3966, o23x3967, o23x4036, o23x3976,
   o23x4335, o23x4008] q23x4f0_part_0177 q23x4f0_part_0178 q23x4f0_part_0179 q23x4f0_part_0180)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0182 : Tree := (.split [o23x4178, o23x3955, o23x4084,
    o23x4019,
   o23x3957, o23x4086, o23x4305, o23x4023, o23x3960, o23x3963, o23x4324, o23x4189, o23x4179,
   o23x4033, o23x4175, o23x4168, o23x3978, o23x4096, o23x4280, o23x4176, o23x4045, o23x4098,
   o23x4190, o23x4266, o23x4099, o23x4076, o23x4263, o23x3995, o23x3999, o23x4102, o23x4325,
   o23x4107, o23x4180, o23x4326] q23x4f0_part_0166 q23x4f0_part_0171 q23x4f0_part_0176
    q23x4f0_part_0181)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0183 : Tree := (.leaf [o23x4313, o23x3955])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0184 : Tree := (.leaf [o23x4313,o23x4129,o23x4222])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0185 : Tree := (.leaf [o23x4313])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0186 : Tree := (.leaf [o23x4313,o23x4129])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0187 : Tree := (.split [o23x4343, o23x4188, o23x4023,
    o23x3960, o23x4328, o23x4344, o23x4168,
   o23x4263, o23x4345] q23x4f0_part_0183 q23x4f0_part_0184 q23x4f0_part_0185 q23x4f0_part_0186)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0188 : Tree := (.leaf [o23x4343,o23x4263])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0189 : Tree := (.leaf [o23x4343,o23x4273,o23x4249])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0190 : Tree := (.leaf [o23x4343,o23x4263])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0191 : Tree := (.leaf [o23x4343,o23x4273,o23x4249])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0192 : Tree := (.split
    [o23x4313,o23x4243,o23x4129,o23x4288,o23x4346,o23x4222] q23x4f0_part_0188 q23x4f0_part_0189
    q23x4f0_part_0190 q23x4f0_part_0191)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0193 : Tree := (.leaf [o23x4023, o23x4347])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0194 : Tree := (.leaf [o23x4347])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0195 : Tree := (.leaf [o23x4023,o23x4347])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0196 : Tree := (.leaf [o23x4023])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0197 : Tree := (.split [o23x4313, o23x4243, o23x4343,
    o23x4188, o23x4346, o23x4222, o23x4344, o23x4229,
   o23x4263] q23x4f0_part_0193 q23x4f0_part_0194 q23x4f0_part_0195 q23x4f0_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0198 : Tree := (.leaf [o23x4096,
   o23x4349, o23x4263])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0199 : Tree := (.leaf [o23x4273,o23x4249])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0200 : Tree := (.leaf [o23x4313,o23x4343,o23x4263])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0201 : Tree := (.leaf [o23x4273,o23x4096,o23x4349,o23x4249])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0202 : Tree := (.split [o23x4243, o23x4129, o23x4086,
    o23x3960, o23x4222, o23x4033, o23x4348] q23x4f0_part_0198 q23x4f0_part_0199 q23x4f0_part_0200
    q23x4f0_part_0201)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0203 : Tree := (.split [o23x4178, o23x4283, o23x4084,
    o23x4155, o23x4019, o23x4141, o23x4305, o23x4221,
   o23x4131, o23x3963, o23x4334, o23x3967, o23x4284, o23x4189, o23x4223, o23x4213, o23x4331,
   o23x4120, o23x4034, o23x4337, o23x4332, o23x4338, o23x4228, o23x4339, o23x4306, o23x4281,
   o23x4309, o23x4340, o23x4231, o23x4266, o23x4170, o23x3999, o23x4341, o23x4237, o23x4342,
   o23x4242] q23x4f0_part_0187 q23x4f0_part_0192 q23x4f0_part_0197 q23x4f0_part_0202)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0204 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0205 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0206 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0208 : Tree := (.split [o23x4082, o23x4283, o23x4084,
    o23x4350, o23x4336, o23x4223, o23x4036,
   o23x3995] q23x4f0_part_0204 q23x4f0_part_0205 q23x4f0_part_0206 q23x4f0_part_0207)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0210 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0211 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0213 : Tree := (.split [o23x4283, o23x4084, o23x4350,
    o23x4351, o23x4336, o23x4346, o23x4223, o23x4337,
   o23x4352, o23x4306, o23x4242] q23x4f0_part_0209 q23x4f0_part_0210 q23x4f0_part_0211
    q23x4f0_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0214 : Tree := (.leaf [o23x4223])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0215 : Tree := (.leaf [o23x4223])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0217 : Tree := (.leaf [o23x4223])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0218 : Tree := (.split
    [o23x4082,o23x4283,o23x4350,o23x4336,o23x3967,o23x4353,o23x3995] q23x4f0_part_0214
    q23x4f0_part_0215 q23x4f0_part_0216 q23x4f0_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0219 : Tree := (.leaf [o23x4336])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0220 : Tree := (.leaf [o23x4213])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0221 : Tree := (.leaf [o23x4350,o23x4336])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0222 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0223 : Tree := (.split [o23x4283, o23x3955, o23x4084,
    o23x3967, o23x4223, o23x4352, o23x4306, o23x4237] q23x4f0_part_0219 q23x4f0_part_0220
    q23x4f0_part_0221 q23x4f0_part_0222)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0224 : Tree := (.split [o23x4178, o23x4313, o23x4330,
    o23x4343, o23x4155, o23x4019, o23x4182, o23x4188,
   o23x4086, o23x4305, o23x4288, o23x4087, o23x4023, o23x4324, o23x4334, o23x4328, o23x4284,
   o23x4179, o23x4331, o23x4332, o23x4168, o23x4280, o23x4045, o23x4333, o23x4190, o23x4263,
   o23x4345] q23x4f0_part_0208 q23x4f0_part_0213 q23x4f0_part_0218 q23x4f0_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0225 : Tree := (.leaf [o23x4129, o23x4079, o23x4179,
    o23x3975, o23x4000, o23x4137])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0226 : Tree := (.leaf
    [o23x4141,o23x4129,o23x4305,o23x4120,o23x4244,o23x4306,o23x4145,o23x4232,o23x4237])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0227 : Tree := (.leaf
    [o23x4305,o23x4179,o23x4332,o23x4333,o23x4237])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0228 : Tree := (.leaf
    [o23x4129,o23x4120,o23x3975,o23x4145,o23x4137])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0229 : Tree := (.split [o23x4178, o23x3955, o23x4155,
    o23x4019, o23x3959, o23x3961, o23x4026,
   o23x3966, o23x4168, o23x3976, o23x4357, o23x4349, o23x4176, o23x3996, o23x4107, o23x4335,
   o23x4008] q23x4f0_part_0225 q23x4f0_part_0226 q23x4f0_part_0227 q23x4f0_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0230 : Tree := (.leaf [o23x3959, o23x4107, o23x4335,
    o23x4008])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0231 : Tree := (.leaf [o23x4273,o23x4222,o23x4213,o23x4249])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0232 : Tree := (.leaf [o23x4222,o23x4107])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0233 : Tree := (.leaf
    [o23x4273,o23x4222,o23x4112,o23x4249,o23x4107])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0234 : Tree := (.split [o23x4178, o23x4243, o23x4155,
    o23x4019, o23x4141, o23x4129, o23x4305, o23x4221,
   o23x4120, o23x4135, o23x4349, o23x4306, o23x4229, o23x4145, o23x4309, o23x4237, o23x4358,
   o23x4242] q23x4f0_part_0230 q23x4f0_part_0231 q23x4f0_part_0232 q23x4f0_part_0233)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0235 : Tree := (.leaf [o23x3955, o23x3959, o23x3966,
    o23x4328, o23x3976, o23x4335, o23x4008])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0236 : Tree := (.leaf
    [o23x4243,o23x4129,o23x4334,o23x4328,o23x4229])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0237 : Tree := (.leaf
    [o23x3955,o23x4188,o23x3959,o23x4334,o23x4328,o23x4345])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0238 : Tree := (.leaf [o23x3955, o23x4129, o23x3959,
    o23x3966, o23x3976, o23x4349, o23x4145, o23x4335,
   o23x4358, o23x4008])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0239 : Tree := (.split [o23x4178, o23x4155, o23x4019,
    o23x4141, o23x4305, o23x4131, o23x4331, o23x4120,
   o23x4275, o23x4332, o23x4168, o23x4359, o23x4306, o23x4190, o23x4325, o23x4107, o23x4237]
    q23x4f0_part_0235 q23x4f0_part_0236 q23x4f0_part_0237 q23x4f0_part_0238)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0240 : Tree := (.leaf [o23x4178, o23x3955, o23x4155,
    o23x4019, o23x4112, o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0241 : Tree := (.leaf
    [o23x4178,o23x4243,o23x4155,o23x4019,o23x4112])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0242 : Tree := (.leaf
    [o23x4178,o23x3955,o23x4155,o23x4019,o23x4054])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0243 : Tree := (.leaf
    [o23x4361,o23x3961,o23x3964,o23x4112,o23x4144,o23x4148,o23x4013])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0244 : Tree := (.split [o23x4141, o23x4129, o23x3959,
    o23x4131, o23x3966, o23x4118, o23x4028, o23x4120,
   o23x3974, o23x3975, o23x4134, o23x3976, o23x4135, o23x4306, o23x4145, o23x4360, o23x4101,
   o23x4146, o23x4137, o23x4325, o23x4107, o23x4335, o23x4237, o23x4006, o23x4008, o23x4242,
   o23x4139] q23x4f0_part_0240 q23x4f0_part_0241 q23x4f0_part_0242 q23x4f0_part_0243)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0245 : Tree := (.split [o23x4084, o23x4057, o23x4354,
    o23x4086, o23x4087, o23x3960, o23x3967, o23x4355,
   o23x4189, o23x3969, o23x4223, o23x4207, o23x3971, o23x3973, o23x4033, o23x4338, o23x4096,
   o23x4280, o23x4339, o23x4045, o23x3986, o23x3991, o23x4122, o23x4231, o23x4099, o23x4076,
   o23x4348, o23x4356, o23x4263, o23x3999, o23x4071, o23x4001, o23x4251, o23x4238, o23x4150,
   o23x4342] q23x4f0_part_0229 q23x4f0_part_0234 q23x4f0_part_0239 q23x4f0_part_0244)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0246 : Tree := (.split [o23x4016, o23x3953, o23x4083,
    o23x4154, o23x4078, o23x4219, o23x3956, o23x4124,
   o23x3958, o23x4316, o23x4022, o23x4289, o23x4174, o23x3965, o23x4075, o23x4187, o23x4317,
   o23x4224, o23x4318, o23x3972, o23x4092, o23x4093, o23x3979, o23x4312, o23x4040, o23x3981,
   o23x4311, o23x4136, o23x4121, o23x3985, o23x4307, o23x4308, o23x4319, o23x3992, o23x3993,
   o23x4153, o23x4103, o23x4002, o23x4147, o23x4320, o23x4123, o23x4138, o23x4240, o23x4241,
   o23x4252, o23x4321, o23x4322, o23x4323] q23x4f0_part_0182 q23x4f0_part_0203 q23x4f0_part_0224
    q23x4f0_part_0245)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0247 : Tree := (.leaf [o23x3956])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0248 : Tree := (.leaf [o23x4015,o23x4217,o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0249 : Tree := (.leaf [o23x3956])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0250 : Tree := (.leaf [o23x4015,o23x4217])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0251 : Tree := (.split [o23x4073, o23x4021, o23x4158,
    o23x4005, o23x4323] q23x4f0_part_0247 q23x4f0_part_0248 q23x4f0_part_0249 q23x4f0_part_0250)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0252 : Tree := (.leaf [o23x4073, o23x3968, o23x4005,
    o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0253 : Tree := (.leaf
    [o23x4389,o23x3960,o23x4269,o23x4390,o23x4254,o23x4135,o23x4315,o23x4196,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0254 : Tree := (.leaf
    [o23x4020,o23x4389,o23x3960,o23x4254,o23x4135,o23x3994,o23x4195])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0255 : Tree := (.leaf [o23x4073,o23x4015,o23x4390,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0256 : Tree := (.split [o23x4217, o23x4265, o23x4131,
    o23x4385, o23x4213, o23x4224, o23x4144, o23x4245,
   o23x4386, o23x4387, o23x4006, o23x4239] q23x4f0_part_0252 q23x4f0_part_0253 q23x4f0_part_0254
    q23x4f0_part_0255)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0257 : Tree := (.leaf [o23x4073, o23x3954, o23x3956])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0258 : Tree := (.leaf [o23x4162,o23x4265,o23x4156,o23x4239])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0259 : Tree := (.leaf
    [o23x3954,o23x4162,o23x3956,o23x4123,o23x4004])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0260 : Tree := (.leaf [o23x4073,o23x4217,o23x4393])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0261 : Tree := (.split [o23x4018, o23x4020, o23x4021,
    o23x3960, o23x4131, o23x3968, o23x4118, o23x4213,
   o23x4391, o23x4158, o23x4245, o23x3994, o23x4387, o23x4392, o23x4000, o23x4159, o23x4116,
   o23x4005, o23x4006] q23x4f0_part_0257 q23x4f0_part_0258 q23x4f0_part_0259 q23x4f0_part_0260)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0262 : Tree := (.leaf [o23x4005])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0263 : Tree := (.leaf [o23x4390])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0264 : Tree := (.leaf [o23x4005])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0265 : Tree := (.leaf [o23x4394])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0266 : Tree := (.split
    [o23x4073,o23x4015,o23x4217,o23x4245,o23x4388] q23x4f0_part_0262 q23x4f0_part_0263
    q23x4f0_part_0264 q23x4f0_part_0265)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0267 : Tree := (.split [o23x4268, o23x3953, o23x4361,
    o23x4126, o23x4378, o23x4128,
   o23x4058, o23x4117, o23x4086, o23x3962, o23x3963, o23x3965, o23x4379, o23x4060, o23x4212,
   o23x4380, o23x4028, o23x4262, o23x3972, o23x3973, o23x4091, o23x4094, o23x4381, o23x4157,
   o23x4382, o23x3975, o23x3979, o23x4383, o23x4166, o23x3995, o23x3997, o23x4384, o23x4106,
   o23x4320, o23x4107, o23x4007, o23x4215, o23x4200, o23x4055, o23x4010, o23x4013] q23x4f0_part_0251
    q23x4f0_part_0256 q23x4f0_part_0261 q23x4f0_part_0266)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0268 : Tree := (.leaf [o23x3972, o23x3979, o23x4196])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0269 : Tree := (.leaf [o23x4271,o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0270 : Tree := (.leaf [o23x4163,o23x4187,o23x3972])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0271 : Tree := (.leaf [o23x4271,o23x4196])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0272 : Tree := (.split [o23x4086, o23x3960, o23x4379,
    o23x4385, o23x4262, o23x4091, o23x4094, o23x4390,
   o23x4245, o23x4169, o23x4386, o23x4166, o23x3997, o23x4055, o23x4270, o23x4401] q23x4f0_part_0268
    q23x4f0_part_0269 q23x4f0_part_0270 q23x4f0_part_0271)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0273 : Tree := (.leaf [o23x4086,o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0274 : Tree := (.leaf [o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0275 : Tree := (.leaf [o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0276 : Tree := (.leaf [o23x4166])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0277 : Tree := (.split
    [o23x4271,o23x4272,o23x4314,o23x4385,o23x4402,o23x4299] q23x4f0_part_0273 q23x4f0_part_0274
    q23x4f0_part_0275 q23x4f0_part_0276)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0278 : Tree := (.leaf [o23x4128])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0279 : Tree := (.leaf [o23x4402])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0280 : Tree := (.leaf [o23x4402])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0281 : Tree := (.leaf [o23x4385])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0282 : Tree := (.split
    [o23x4271,o23x4272,o23x4086,o23x3960,o23x4245,o23x4146] q23x4f0_part_0278 q23x4f0_part_0279
    q23x4f0_part_0280 q23x4f0_part_0281)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0283 : Tree := (.leaf [o23x4403])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0284 : Tree := (.leaf [o23x4403])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0285 : Tree := (.leaf [o23x3960])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0286 : Tree := (.leaf [o23x4403])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0287 : Tree := (.split
    [o23x4271,o23x4272,o23x4086,o23x4385,o23x4386,o23x4166,o23x4299] q23x4f0_part_0283
    q23x4f0_part_0284 q23x4f0_part_0285 q23x4f0_part_0286)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0288 : Tree := (.split [o23x4268, o23x4217, o23x3953,
    o23x4378, o23x4265, o23x4141, o23x4117, o23x4131,
   o23x3962, o23x4060, o23x4212, o23x4284, o23x4027, o23x4118, o23x4269, o23x4088, o23x4028,
   o23x4223, o23x4213, o23x4224, o23x4133, o23x4144, o23x3975, o23x4254, o23x4279, o23x4135,
   o23x4315, o23x4387, o23x4234, o23x4278, o23x4395, o23x4103, o23x4396, o23x4397, o23x4398,
   o23x4050, o23x4137, o23x4006, o23x4239, o23x4399, o23x4252, o23x4388, o23x4148, o23x4400]
    q23x4f0_part_0272 q23x4f0_part_0277 q23x4f0_part_0282 q23x4f0_part_0287)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0289 : Tree := (.leaf [o23x4021, o23x3971, o23x4004])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0290 : Tree := (.leaf [o23x3954,o23x4265,o23x4224,o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0291 : Tree := (.leaf [o23x4021,o23x3971,o23x4100,o23x4050])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0292 : Tree := (.leaf [o23x4265,o23x4381,o23x4384])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0293 : Tree := (.split [o23x4083, o23x4361,
   o23x3956, o23x4128, o23x4058, o23x4156, o23x3963, o23x3966, o23x4060, o23x4213, o23x4405,
   o23x4037, o23x4406, o23x4166, o23x4000, o23x4104, o23x4107, o23x4123, o23x4003, o23x4005,
   o23x4055, o23x4013, o23x4014] q23x4f0_part_0289 q23x4f0_part_0290 q23x4f0_part_0291
    q23x4f0_part_0292)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0294 : Tree := (.leaf [o23x4361, o23x4128, o23x4379,
    o23x4107,
   o23x4055])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0295 : Tree := (.leaf [o23x4407,o23x4279,o23x4237])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0296 : Tree := (.leaf
    [o23x4128,o23x4124,o23x4107,o23x4237,o23x4055])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0297 : Tree := (.leaf
    [o23x4128,o23x4407,o23x4107,o23x4055,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0298 : Tree := (.split [o23x4217, o23x4083, o23x4163,
    o23x4265, o23x4212, o23x4284, o23x4269, o23x4213,
   o23x4224, o23x4262, o23x4034, o23x4234, o23x4146, o23x4397, o23x4050, o23x4123, o23x4003,
   o23x4009, o23x4252, o23x4148, o23x4014] q23x4f0_part_0294 q23x4f0_part_0295 q23x4f0_part_0296
    q23x4f0_part_0297)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0299 : Tree := (.leaf [o23x4021, o23x4060, o23x4080])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0300 : Tree := (.leaf [o23x4265,o23x4269,o23x4213])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0301 : Tree := (.leaf [o23x4261,o23x4263,o23x4080])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0302 : Tree := (.leaf [o23x4265,o23x4212,o23x4269,o23x4213])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0303 : Tree := (.split [o23x3954, o23x4083, o23x4361,
    o23x4163, o23x3956, o23x4128, o23x4124, o23x3966,
   o23x3971, o23x3974, o23x4166, o23x4050, o23x4107, o23x4123, o23x4251, o23x4003, o23x4138,
   o23x4009, o23x4055, o23x4014] q23x4f0_part_0299 q23x4f0_part_0300 q23x4f0_part_0301
    q23x4f0_part_0302)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0304 : Tree := (.leaf [o23x4156, o23x3965, o23x4384,
    o23x4003, o23x4014])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0305 : Tree := (.leaf
    [o23x4083,o23x4163,o23x4234,o23x4003,o23x4388,o23x4014])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0306 : Tree := (.leaf
    [o23x4083,o23x4163,o23x4234,o23x4003,o23x4148,o23x4014])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0307 : Tree := (.leaf
    [o23x3965,o23x4385,o23x4390,o23x4315,o23x4388])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0308 : Tree := (.split [o23x4217, o23x4361, o23x4265,
    o23x4128, o23x4379, o23x4060, o23x4212, o23x4269,
   o23x4213, o23x4224, o23x4262, o23x3974, o23x4077, o23x4254, o23x4386, o23x4166, o23x4050,
   o23x4107, o23x4055] q23x4f0_part_0304 q23x4f0_part_0305 q23x4f0_part_0306 q23x4f0_part_0307)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0309 : Tree := (.split [o23x4268, o23x3953, o23x4162,
    o23x4129, o23x4117, o23x4086, o23x3960, o23x4131,
   o23x3962, o23x3967, o23x3968, o23x4027, o23x4118, o23x4088, o23x4028, o23x4223, o23x4133,
   o23x4144, o23x3972, o23x3973, o23x4091, o23x4094, o23x4404, o23x3975, o23x4245, o23x4169,
   o23x3979, o23x4135, o23x3997, o23x4387, o23x3999, o23x4395, o23x4103, o23x4001, o23x4137,
   o23x4006, o23x4260, o23x4239, o23x4270, o23x4242, o23x4400] q23x4f0_part_0293 q23x4f0_part_0298
    q23x4f0_part_0303 q23x4f0_part_0308)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0310 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0311 : Tree := (.leaf [o23x4410])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0312 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0313 : Tree := (.leaf [o23x4410])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0314 : Tree := (.split [o23x4409,
   o23x4015, o23x4245] q23x4f0_part_0310 q23x4f0_part_0311 q23x4f0_part_0312 q23x4f0_part_0313)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0315 : Tree := (.leaf [o23x4409, o23x4245])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0316 : Tree := (.leaf [o23x4409,o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0317 : Tree := (.leaf [o23x4409,o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0318 : Tree := (.leaf [o23x4409,o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0319 : Tree := (.split [o23x4389, o23x4269, o23x4411,
    o23x4412, o23x4050, o23x4299, o23x4137, o23x4413,
   o23x4006, o23x4399] q23x4f0_part_0315 q23x4f0_part_0316 q23x4f0_part_0317 q23x4f0_part_0318)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0320 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0321 : Tree := (.leaf [o23x4073])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0322 : Tree := (.leaf [o23x3972,o23x4135,o23x4050,o23x4320])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0323 : Tree := (.leaf [o23x4409])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0324 : Tree := (.split [o23x4015, o23x4389, o23x4269,
    o23x4028, o23x4245, o23x4137, o23x4107, o23x4006] q23x4f0_part_0320 q23x4f0_part_0321
    q23x4f0_part_0322 q23x4f0_part_0323)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0325 : Tree := (.leaf [o23x4409,o23x4015,o23x4410,o23x4148])
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0326 : Tree := (.split [o23x4268, o23x4217, o23x3953,
    o23x4361, o23x4378, o23x4265, o23x4128, o23x4354,
   o23x4086, o23x4131, o23x3962, o23x4379, o23x4060, o23x4212, o23x4027, o23x4385, o23x4380,
   o23x4213, o23x4224, o23x4144, o23x4262, o23x4091, o23x4216, o23x4094, o23x4382, o23x3975,
   o23x4390, o23x4077, o23x4169, o23x4254, o23x4386, o23x4166, o23x4315, o23x4408, o23x4196,
   o23x4387, o23x4384, o23x4397, o23x4200, o23x4239, o23x4055, o23x4388] q23x4f0_part_0314
    q23x4f0_part_0319 q23x4f0_part_0324 q23x4f0_part_0325)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0327 : Tree := (.split [o23x4084, o23x4057, o23x3957,
    o23x3958, o23x4085, o23x4140, o23x4143, o23x3964,
   o23x4075, o23x4132, o23x4089, o23x4112, o23x4090, o23x4033, o23x4193, o23x4134, o23x3977,
   o23x4362, o23x4363, o23x4247, o23x4364, o23x4074, o23x4365, o23x4366, o23x4367, o23x4228,
   o23x4368, o23x3983, o23x4122, o23x4076, o23x3993, o23x4369, o23x4370, o23x4371, o23x4101,
   o23x4210, o23x4071, o23x4372, o23x4373, o23x4051, o23x4374, o23x4375, o23x4376, o23x4253,
   o23x4377, o23x4161] q23x4f0_part_0267 q23x4f0_part_0288 q23x4f0_part_0309 q23x4f0_part_0326)
/-- Generated certificate helper. -/
noncomputable def q23x4f0_part_0328 : Tree := (.split [] q23x4f0_part_0084 q23x4f0_part_0161
    q23x4f0_part_0246 q23x4f0_part_0327)

/-- Generated certificate tree. -/
noncomputable def q23x4f0 : Tree := q23x4f0_part_0328
theorem okq23x4f0 : (covered 23 dirs23 (2, 1, 4) (1, 0, 0) (0, 1, 1) q23x4f0 |||
  (sunMask% [
      "280080000108000000000ac0800160400100008002z97/e6z24/33026008000008z98/az19/8c0",
      "000161400000008002z74/3008z18/2bz19/8z137/8c0000060000000008002z283/21z19/a000",
      "00001z14/40012z231/40084z21/11z15/140000000001z43/4100000008z25/12200008800040",
      "2z15/5008000022008000001464002z570/1z12/4z30/b00a000011z102/28z18/85000002z119",
      "/5z111/10c00004z17/18z10/8c0000261400000008z220/10041000200000000284z18/840000",
      "0208z504/100128800144z26/1a1z12/4240009800000000100b008z19/1001000000001000001",
      "004z49/5z30/8z17/5144z28/1000114c0008200000088z284/100100c0080000804z33/48001z",
      "11/84az38/128z12/500000800004004a200000000944z41/51000088z85/88z32/80180400000",
      "01z12/caz50/4a05000008z16/1z30/84000002z30/1004z29/800000008z98/24z46/2z18/8cz",
      "17/30800000000084042002z18/80800102000410100101z24/2z107/1z66/143z28/84000003z",
      "11/8z75/40002z10/4z58/1000000001z206/1z64/4z27/8z33/2z10/44z15/4z13/8z29/1z24/",
      "41z113/800004z17/1z16/1042z17/8z206/8000800002z86/8z45/24z61/80800881000000021",
      "z45/4z215/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
