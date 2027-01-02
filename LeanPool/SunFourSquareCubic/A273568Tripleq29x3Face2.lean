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


/-- Subdivision tree `q29x3f2` for the tripleq29x3face2 case. -/
noncomputable def q29x3f2Part0000 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0001 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0002 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0003 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0004 : Tree := (.leaf [o29x3715,o29x3983,o29x3821])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0005 : Tree := (.leaf [o29x4425])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0006 : Tree := (.split [o29x3873, o29x3942, o29x4005,
    o29x4420, o29x4008, o29x3993, o29x4421, o29x4422,
   o29x4423, o29x4424] q29x3f2Part0002 q29x3f2Part0003 q29x3f2Part0004 q29x3f2Part0005)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0007 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0008 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0009 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0010 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0011 : Tree := (.split [o29x3873, o29x4426, o29x4421,
    o29x4427, o29x4067, o29x4422, o29x4423, o29x4425,
   o29x3807] q29x3f2Part0007 q29x3f2Part0008 q29x3f2Part0009 q29x3f2Part0010)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0012 : Tree := (.split [o29x3945, o29x4335, o29x4402,
    o29x3764, o29x3814, o29x3979, o29x3981, o29x4403, o29x3771, o29x4007, o29x4404, o29x3777,
    o29x4405, o29x4406, o29x4407, o29x4408, o29x4409, o29x4410, o29x3783, o29x4411, o29x3957,
    o29x4412, o29x3730, o29x4413, o29x4414, o29x4415, o29x3968, o29x4416, o29x3927, o29x4417,
    o29x4000, o29x4001, o29x4079, o29x4418, o29x4419, o29x3976] q29x3f2Part0000 q29x3f2Part0001
    q29x3f2Part0006 q29x3f2Part0011)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0013 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0014 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0015 : Tree := (.leaf [o29x3708])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0016 : Tree := (.leaf
    [o29x3767,o29x3935,o29x4407,o29x4441,o29x4442])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0017 : Tree := (.leaf [o29x3838,o29x3797,o29x4443,o29x4441])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0018 : Tree := (.split [o29x3829, o29x3763, o29x3840,
    o29x4435, o29x4004, o29x4005, o29x3943, o29x4436,
   o29x3987, o29x4437, o29x4438, o29x3821, o29x3960, o29x4439, o29x3973, o29x4440, o29x4419]
    q29x3f2Part0014 q29x3f2Part0015 q29x3f2Part0016 q29x3f2Part0017)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0019 : Tree := (.leaf [o29x4435,
   o29x4420, o29x4444, o29x4439, o29x4445, o29x4419])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0020 : Tree := (.leaf
    [o29x4435,o29x3960,o29x4439,o29x4112,o29x3973,o29x4442,o29x4419])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0021 : Tree := (.leaf [o29x4435, o29x4420, o29x4012,
    o29x4446, o29x4444, o29x4439, o29x4112, o29x4445,
   o29x4442, o29x4419])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0022 : Tree := (.leaf
    [o29x4420,o29x4101,o29x4446,o29x4444,o29x4439,o29x4445,o29x4442])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0023 : Tree := (.split [o29x3829, o29x3763, o29x3873,
    o29x3840, o29x3767, o29x3935, o29x4341, o29x4005,
   o29x3943, o29x4407, o29x4437, o29x4438, o29x3821, o29x4441, o29x4440] q29x3f2Part0019
    q29x3f2Part0020 q29x3f2Part0021 q29x3f2Part0022)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0024 : Tree := (.leaf [o29x4414, o29x4447])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0025 : Tree := (.leaf [o29x3763,o29x3840,o29x4414])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0026 : Tree := (.leaf [o29x4448,o29x4447])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0027 : Tree := (.leaf [o29x4414,o29x4449])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0028 : Tree := (.split [o29x4335, o29x4402, o29x3715,
    o29x4005, o29x4420, o29x4407, o29x4101, o29x3783,
   o29x4412, o29x3821, o29x4445, o29x4423, o29x4079] q29x3f2Part0024 q29x3f2Part0025
    q29x3f2Part0026 q29x3f2Part0027)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0029 : Tree := (.split [o29x3945, o29x3764, o29x4428,
    o29x3814, o29x3942, o29x3979, o29x3981, o29x4403,
   o29x3889, o29x3983, o29x4007, o29x4404, o29x4008, o29x3777, o29x4405, o29x4406, o29x4408,
   o29x4409, o29x4429, o29x4430, o29x3957, o29x4431, o29x4011, o29x3730, o29x3993, o29x4413,
   o29x4432, o29x4433, o29x3968, o29x4416, o29x4434, o29x4000, o29x4001, o29x3800, o29x4032,
   o29x4418, o29x4424, o29x4015] q29x3f2Part0013 q29x3f2Part0018 q29x3f2Part0023
    q29x3f2Part0028)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0030 : Tree := (.leaf [o29x4409, o29x3821, o29x3993])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0031 : Tree := (.leaf
    [o29x3767,o29x3935,o29x4465,o29x4437,o29x3821])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0032 : Tree := (.leaf
    [o29x4273,o29x3935,o29x4270,o29x4214,o29x4466,o29x4467,o29x4055])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0033 : Tree := (.leaf
    [o29x4084,o29x4198,o29x4270,o29x4467,o29x4425])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0034 : Tree := (.split [o29x3945, o29x4335, o29x3764,
    o29x3814, o29x3979, o29x4403, o29x3889, o29x4463,
   o29x4404, o29x4464, o29x4406, o29x4101, o29x4430, o29x3783, o29x4411, o29x3957, o29x4412,
   o29x3730, o29x4413, o29x4421, o29x3927, o29x4448, o29x4001, o29x4449, o29x3976] q29x3f2Part0030
    q29x3f2Part0031 q29x3f2Part0032 q29x3f2Part0033)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0035 : Tree := (.leaf [o29x4403, o29x4411, o29x4471,
    o29x4447,
   o29x3800, o29x4472])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0036 : Tree := (.leaf
    [o29x4239,o29x3840,o29x4403,o29x4012,o29x4447,o29x4473])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0037 : Tree := (.leaf
    [o29x4239,o29x4012,o29x4471,o29x4268,o29x4447,o29x4473,o29x4472])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0038 : Tree := (.leaf
    [o29x4239,o29x4403,o29x4214,o29x4421,o29x4471,o29x4474,o29x4473,o29x4472])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0039 : Tree := (.split [o29x3945, o29x3711, o29x3829,
    o29x3814, o29x3979, o29x3767, o29x3935, o29x3889,
   o29x4404, o29x3985, o29x3954, o29x4101, o29x4465, o29x4429, o29x4430, o29x4437, o29x4466,
   o29x3957, o29x3730, o29x4413, o29x4468, o29x3968, o29x4469, o29x4000, o29x4001, o29x4441,
   o29x4442, o29x4449, o29x4470, o29x4055] q29x3f2Part0035 q29x3f2Part0036 q29x3f2Part0037
    q29x3f2Part0038)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0040 : Tree := (.leaf [o29x4084, o29x4198, o29x3979,
    o29x4463,
   o29x4483, o29x4484, o29x4467, o29x4485, o29x4442])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0041 : Tree := (.leaf
    [o29x3945,o29x3950,o29x3767,o29x4486,o29x4429,o29x4000,o29x4001,o29x4487])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0042 : Tree := (.leaf
    [o29x4084,o29x4198,o29x4138,o29x3950,o29x4336,o29x3767,o29x4463,o29x4412,o29x4488])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0043 : Tree := (.leaf [o29x4084, o29x4198, o29x3950,
    o29x4336, o29x3979, o29x4463, o29x4412, o29x4484,
   o29x4488, o29x4485])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0044 : Tree := (.split [o29x4239, o29x3978, o29x4273,
    o29x3918, o29x3935, o29x4090, o29x3889, o29x4475,
   o29x4270, o29x4101, o29x4214, o29x4430, o29x4466, o29x4476, o29x4413, o29x4421, o29x4477,
   o29x4471, o29x4478, o29x4474, o29x4473, o29x4479, o29x4480, o29x4481, o29x4482, o29x4441,
   o29x4449, o29x4470, o29x4472, o29x4055] q29x3f2Part0040 q29x3f2Part0041 q29x3f2Part0042
    q29x3f2Part0043)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0045 : Tree := (.leaf [o29x4086, o29x3814, o29x3889,
    o29x4492])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0046 : Tree := (.leaf [o29x4239,o29x3889,o29x4413,o29x4055])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0047 : Tree := (.leaf [o29x4239,o29x3889,o29x4492,o29x4272])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0048 : Tree := (.leaf [o29x4239,o29x3814,o29x4492])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0049 : Tree := (.split [o29x4084, o29x4198, o29x4335,
    o29x4273, o29x3885, o29x3935, o29x4090, o29x4489,
   o29x4463, o29x4404, o29x4464, o29x4270, o29x4406, o29x4101, o29x4483, o29x4490, o29x4354,
   o29x4421, o29x4471, o29x4484, o29x4478, o29x4474, o29x4467, o29x4485, o29x4491, o29x4472,
   o29x3976, o29x3757] q29x3f2Part0045 q29x3f2Part0046 q29x3f2Part0047 q29x3f2Part0048)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0050 : Tree := (.split [o29x3873, o29x4428, o29x3942,
    o29x3981, o29x4450, o29x4341, o29x4005, o29x4420,
   o29x3983, o29x4008, o29x4405, o29x4407, o29x4451, o29x4011, o29x4446, o29x4452, o29x4453,
   o29x4044, o29x4444, o29x3874, o29x4454, o29x4455, o29x4456, o29x4416, o29x4445, o29x4457,
   o29x4423, o29x4458, o29x4459, o29x4443, o29x4015, o29x4460, o29x4461, o29x4462, o29x4062]
    q29x3f2Part0034 q29x3f2Part0039 q29x3f2Part0044 q29x3f2Part0049)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0051 : Tree := (.leaf [o29x4498])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0052 : Tree := (.leaf [o29x3945,o29x4420])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0053 : Tree := (.leaf [o29x4420,o29x4474,o29x4467])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0054 : Tree := (.leaf [o29x4093,o29x4420,o29x4474])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0055 : Tree := (.split [o29x4084, o29x4198,
   o29x3872, o29x3764, o29x4403, o29x4426, o29x3771, o29x4475, o29x4492, o29x4103, o29x3886,
   o29x4067, o29x4062] q29x3f2Part0051 q29x3f2Part0052 q29x3f2Part0053 q29x3f2Part0054)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0056 : Tree := (.leaf [o29x3945, o29x3889, o29x4430,
    o29x4103, o29x4413, o29x4424])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0057 : Tree := (.leaf
    [o29x3945,o29x3942,o29x3983,o29x4430,o29x4413,o29x4499,o29x4424])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0058 : Tree := (.leaf [o29x4198, o29x4086, o29x3942,
    o29x3983, o29x4492, o29x4270, o29x4490, o29x4446,
   o29x4467, o29x4461, o29x4462])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0059 : Tree := (.leaf [o29x4084, o29x4198, o29x4086,
    o29x4475, o29x4492, o29x4270, o29x4103, o29x4490,
   o29x4446, o29x4474, o29x4467, o29x4461])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0060 : Tree := (.split [o29x3764, o29x4403, o29x4420,
    o29x3771, o29x4008, o29x4405, o29x4409, o29x3957,
   o29x3730, o29x4455, o29x3927, o29x4459, o29x4485, o29x4491, o29x4015, o29x4062, o29x3757]
    q29x3f2Part0056 q29x3f2Part0057 q29x3f2Part0058 q29x3f2Part0059)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0061 : Tree := (.leaf [o29x4403, o29x3771, o29x4452,
    o29x4485, o29x3757])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0062 : Tree := (.leaf
    [o29x4403,o29x4090,o29x3983,o29x4452,o29x4485,o29x3757])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0063 : Tree := (.leaf [o29x4199,o29x4300,o29x4452])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0064 : Tree := (.leaf [o29x4199,o29x4300])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0065 : Tree := (.split [o29x4084, o29x4198, o29x4273,
    o29x4086, o29x4475, o29x4008, o29x4492, o29x4270,
   o29x4214, o29x4103, o29x4490, o29x4446, o29x4474, o29x4467, o29x4491, o29x4500, o29x4015,
   o29x4461, o29x4062] q29x3f2Part0061 q29x3f2Part0062 q29x3f2Part0063 q29x3f2Part0064)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0066 : Tree := (.leaf [o29x3886, o29x4067])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0067 : Tree := (.leaf [o29x4015])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0068 : Tree := (.leaf [o29x4300])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0069 : Tree := (.leaf [o29x4083])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0070 : Tree := (.split [o29x4084, o29x4198, o29x4199,
    o29x4273, o29x4093, o29x4426, o29x4492, o29x4270,
   o29x4103, o29x4490, o29x4474, o29x4500] q29x3f2Part0066 q29x3f2Part0067 q29x3f2Part0068
    q29x3f2Part0069)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0071 : Tree := (.split [o29x4335, o29x4402, o29x3873,
    o29x3814, o29x3885, o29x3981, o29x4493, o29x4005,
   o29x4463, o29x4404, o29x4464, o29x4100, o29x4406, o29x4101, o29x4411, o29x4451, o29x4412,
   o29x4483, o29x4354, o29x4421, o29x4471, o29x4414, o29x4453, o29x4494, o29x4484, o29x3874,
   o29x4454, o29x4478, o29x4422, o29x4109, o29x4456, o29x4417, o29x4457, o29x4001, o29x4423,
   o29x4495, o29x4496, o29x4425, o29x4418, o29x3976, o29x4497] q29x3f2Part0055 q29x3f2Part0060
    q29x3f2Part0065 q29x3f2Part0070)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0072 : Tree := (.split [o29x3977, o29x3864, o29x4361,
    o29x4040, o29x3924, o29x4003, o29x4031,
    o29x4362, o29x4363, o29x4364, o29x3817, o29x3818, o29x4365, o29x4366, o29x4367, o29x4368,
    o29x4369, o29x4370, o29x4371, o29x4019, o29x4010, o29x3989, o29x4372, o29x4373, o29x4374,
    o29x4375, o29x4376, o29x4377, o29x3734, o29x4378, o29x4379, o29x4380, o29x4381, o29x4382,
    o29x4383, o29x4384, o29x4385, o29x3870, o29x4024, o29x4386, o29x4387, o29x3999, o29x4388,
    o29x4389, o29x4390, o29x4391, o29x4392, o29x4014, o29x4393, o29x4394, o29x4395, o29x4396,
    o29x4397, o29x4398, o29x4399, o29x4400, o29x4401] q29x3f2Part0012 q29x3f2Part0029
    q29x3f2Part0050 q29x3f2Part0071)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0073 : Tree := (.leaf [o29x3950,
   o29x3766, o29x4403, o29x4367, o29x3822])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0074 : Tree := (.leaf
    [o29x3950,o29x3830,o29x4003,o29x3766,o29x4006,o29x3797])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0075 : Tree := (.leaf [o29x4239,o29x3950,o29x4003,o29x4006])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0076 : Tree := (.leaf
    [o29x4003,o29x4403,o29x4364,o29x4367,o29x3860,o29x4393])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0077 : Tree := (.split [o29x3814, o29x3979, o29x3951,
    o29x4007, o29x4373, o29x3960, o29x4523, o29x3966, o29x4433,
   o29x4380, o29x4382, o29x3800, o29x3973, o29x4014, o29x4419, o29x4399] q29x3f2Part0073
    q29x3f2Part0074 q29x3f2Part0075 q29x3f2Part0076)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0078 : Tree := (.leaf [o29x3766, o29x4007, o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0079 : Tree := (.leaf [o29x3873,o29x3766,o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0080 : Tree := (.leaf [o29x3873,o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0081 : Tree := (.leaf [o29x4007,o29x4380])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0082 : Tree := (.split [o29x3947, o29x3950, o29x4003,
    o29x3814, o29x3979, o29x3951, o29x4006, o29x3822,
   o29x3960, o29x3966, o29x4524, o29x3797, o29x4525] q29x3f2Part0078 q29x3f2Part0079
    q29x3f2Part0080 q29x3f2Part0081)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0083 : Tree := (.leaf [o29x3814,
   o29x3979, o29x4373, o29x3960, o29x3966, o29x4380, o29x4439, o29x3797])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0084 : Tree := (.leaf
    [o29x3814,o29x3979,o29x3822,o29x3960,o29x3797])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0085 : Tree := (.leaf [o29x4273,o29x4466,o29x4526,o29x3797])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0086 : Tree := (.leaf
    [o29x4273,o29x3814,o29x3979,o29x4466,o29x4526,o29x3960,o29x4380,o29x4524])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0087 : Tree := (.split [o29x4239, o29x3950, o29x3873,
    o29x4003, o29x4006, o29x4525, o29x4002] q29x3f2Part0083 q29x3f2Part0084 q29x3f2Part0085
    q29x3f2Part0086)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0088 : Tree := (.leaf [o29x4403,
   o29x4439, o29x3800, o29x3973, o29x4393, o29x4419])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0089 : Tree := (.leaf [o29x3950,o29x4006,o29x4439])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0090 : Tree := (.leaf [o29x4006,o29x4526,o29x3973,o29x4002])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0091 : Tree := (.leaf
    [o29x4403,o29x4407,o29x4526,o29x3973,o29x4393])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0092 : Tree := (.split [o29x4239, o29x3873, o29x4003,
    o29x3979, o29x4368, o29x4527, o29x4373, o29x3960,
   o29x4433, o29x4380, o29x4382, o29x4525, o29x4014, o29x4395, o29x4399] q29x3f2Part0088
    q29x3f2Part0089 q29x3f2Part0090 q29x3f2Part0091)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0093 : Tree := (.split [o29x3977, o29x3945, o29x3864,
    o29x3978,
   o29x3829, o29x4361, o29x3763, o29x3840, o29x3924, o29x4435, o29x3942, o29x3767, o29x3981,
   o29x3982, o29x4363, o29x3943, o29x4366, o29x4008, o29x3867, o29x4369, o29x3954, o29x3986,
   o29x4429, o29x4009, o29x3955, o29x3988, o29x3957, o29x3989, o29x3992, o29x3958, o29x3994,
   o29x3968, o29x4519, o29x4416, o29x4383, o29x4520, o29x4521, o29x3870, o29x4016, o29x3999,
   o29x4013, o29x4000, o29x4388, o29x4001, o29x3751, o29x3929, o29x4522, o29x3754] q29x3f2Part0077
    q29x3f2Part0082 q29x3f2Part0087 q29x3f2Part0092)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0094 : Tree := (.leaf [o29x4017, o29x3766,
   o29x3979, o29x3982, o29x3951, o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0095 : Tree := (.leaf
    [o29x4017,o29x3888,o29x4039,o29x3979,o29x3951,o29x4053,o29x3782,o29x3996,o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0096 : Tree := (.leaf
    [o29x3888,o29x4039,o29x3951,o29x4363,o29x3782,o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0097 : Tree := (.leaf
    [o29x3977,o29x3979,o29x3951,o29x4363,o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0098 : Tree := (.split [o29x3864, o29x3814, o29x3843,
   o29x4531, o29x3989, o29x3822, o29x4383, o29x4532, o29x3974] q29x3f2Part0094 q29x3f2Part0095
    q29x3f2Part0096 q29x3f2Part0097)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0099 : Tree := (.leaf [o29x3951, o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0100 : Tree := (.leaf [o29x3951,o29x3740])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0101 : Tree := (.leaf [o29x4388])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0102 : Tree := (.leaf [o29x4388])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0103 : Tree := (.split [o29x4017, o29x3864, o29x3888,
    o29x4039, o29x3843, o29x4531, o29x3717, o29x4053,
   o29x3782, o29x3822, o29x4025, o29x4532, o29x4029, o29x4533] q29x3f2Part0099 q29x3f2Part0100
    q29x3f2Part0101 q29x3f2Part0102)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0104 : Tree := (.leaf [o29x3864, o29x3843, o29x3782])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0105 : Tree := (.leaf
    [o29x4017,o29x3843,o29x4051,o29x3782,o29x4534,o29x4152])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0106 : Tree := (.leaf
    [o29x4051,o29x3782,o29x4534,o29x4152,o29x4535])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0107 : Tree := (.leaf
    [o29x4534,o29x4152,o29x4526,o29x4536,o29x4535])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0108 : Tree := (.split [o29x3977, o29x4034, o29x3888,
    o29x4039, o29x4363, o29x4407, o29x4038, o29x3822,
   o29x4388, o29x4025] q29x3f2Part0104 q29x3f2Part0105 q29x3f2Part0106 q29x3f2Part0107)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0109 : Tree := (.leaf [o29x3814, o29x3822,
   o29x4388])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0110 : Tree := (.leaf
    [o29x3888,o29x4039,o29x3822,o29x4521,o29x4388])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0111 : Tree := (.leaf
    [o29x4039,o29x4526,o29x3822,o29x4388,o29x4025])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0112 : Tree := (.leaf [o29x4526,o29x3822,o29x4521,o29x4388])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0113 : Tree := (.split [o29x3977, o29x3864, o29x4363,
    o29x4407, o29x4446, o29x4533] q29x3f2Part0109 q29x3f2Part0110 q29x3f2Part0111
    q29x3f2Part0112)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0114 : Tree := (.split [o29x3945, o29x3947, o29x3949,
    o29x3950, o29x3978, o29x4052, o29x3829, o29x3830,
   o29x3763, o29x3873, o29x3840, o29x3924, o29x4003, o29x3765, o29x3942, o29x3767, o29x4006,
   o29x3831, o29x3943, o29x4043, o29x3867, o29x3912, o29x3778, o29x3891, o29x3954, o29x4528,
   o29x4009, o29x3955, o29x3988, o29x3957, o29x3992, o29x3868, o29x3968, o29x3913, o29x3797,
   o29x3999, o29x4013, o29x4000, o29x4001, o29x3973, o29x4047, o29x4529, o29x3863, o29x4255,
   o29x3871, o29x4530, o29x3929, o29x4002, o29x3754] q29x3f2Part0098 q29x3f2Part0103
    q29x3f2Part0108 q29x3f2Part0113)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0115 : Tree := (.leaf [o29x3864, o29x3924, o29x3765,
    o29x3754])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0116 : Tree := (.leaf
    [o29x4034,o29x3864,o29x3765,o29x4534,o29x4152,o29x4025])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0117 : Tree := (.leaf
    [o29x4034,o29x4534,o29x4152,o29x4241,o29x4546,o29x4025])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0118 : Tree := (.leaf [o29x3864,o29x4099,o29x4241])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0119 : Tree := (.split [o29x3830, o29x3768, o29x4051,
    o29x3943,
   o29x3867, o29x4371, o29x3988, o29x4038, o29x4333, o29x3968, o29x3797, o29x4544, o29x3999,
   o29x4001, o29x3929, o29x4533, o29x4545] q29x3f2Part0115 q29x3f2Part0116 q29x3f2Part0117
    q29x3f2Part0118)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0120 : Tree := (.leaf [o29x3840, o29x3968,
   o29x4544, o29x3999, o29x4533, o29x3754])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0121 : Tree := (.leaf [o29x3840,o29x3868,o29x3968])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0122 : Tree := (.leaf [o29x4241,o29x4544,o29x4548])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0123 : Tree := (.leaf
    [o29x3768,o29x3968,o29x4241,o29x4544,o29x3999,o29x4533])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0124 : Tree := (.split [o29x4034, o29x3888, o29x4039,
    o29x3830, o29x3765, o29x4248, o29x4547, o29x3721,
   o29x3988, o29x4534, o29x4152, o29x4038, o29x3797, o29x4025] q29x3f2Part0120 q29x3f2Part0121
    q29x3f2Part0122 q29x3f2Part0123)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0125 : Tree := (.leaf [o29x4533])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0126 : Tree := (.leaf [o29x4141,o29x4142,o29x3765])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0127 : Tree := (.leaf [o29x4141,o29x4142,o29x4116])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0128 : Tree := (.leaf [o29x4141,o29x4142,o29x4116])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0129 : Tree := (.split [o29x4034, o29x4087, o29x4549,
    o29x4248, o29x4215, o29x3988, o29x4534, o29x4152,
   o29x4038, o29x4550, o29x4333, o29x4551, o29x4552, o29x4241, o29x4544, o29x4546, o29x4548]
    q29x3f2Part0125 q29x3f2Part0126 q29x3f2Part0127 q29x3f2Part0128)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0130 : Tree := (.leaf [o29x3968, o29x3797])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0131 : Tree := (.leaf [o29x3988,o29x4550,o29x4551])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0132 : Tree := (.leaf [o29x3988,o29x4550,o29x4551])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0133 : Tree := (.leaf [o29x4450,o29x4551])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0134 : Tree := (.split [o29x4034, o29x4553, o29x4248,
    o29x4547, o29x4371, o29x4215, o29x4534, o29x4152,
   o29x4038, o29x4333, o29x4552, o29x4241, o29x4544, o29x4116, o29x4554, o29x4546, o29x4479,
   o29x4533] q29x3f2Part0130 q29x3f2Part0131 q29x3f2Part0132 q29x3f2Part0133)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0135 : Tree := (.split [o29x3977, o29x3945, o29x4239,
    o29x3950, o29x3978, o29x4273, o29x4052, o29x3829,
   o29x3918, o29x3873, o29x4003, o29x3767, o29x4363, o29x4006, o29x4475, o29x4407, o29x4486,
   o29x4537, o29x3845, o29x4528, o29x4009, o29x3957, o29x4526, o29x4538, o29x4539, o29x4446,
   o29x4540, o29x4541, o29x4416, o29x4536, o29x3913, o29x4013, o29x4000, o29x4388, o29x4542,
   o29x4535, o29x4543, o29x4470, o29x4002] q29x3f2Part0119 q29x3f2Part0124 q29x3f2Part0129
    q29x3f2Part0134)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0136 : Tree := (.leaf [o29x3840, o29x3979, o29x4403,
   o29x4407, o29x4433, o29x4382, o29x4393])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0137 : Tree := (.leaf
    [o29x3950,o29x3840,o29x4540,o29x4433,o29x4541])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0138 : Tree := (.leaf
    [o29x3950,o29x3768,o29x4553,o29x4486,o29x4471,o29x4540,o29x4333,o29x4541])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0139 : Tree := (.leaf
    [o29x3950,o29x3979,o29x4404,o29x4486,o29x4471,o29x4333,o29x4382,o29x4268,o29x4423])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0140 : Tree := (.split [o29x3945, o29x3924, o29x3982,
    o29x4450, o29x4341, o29x3817, o29x3867,
   o29x4367, o29x4368, o29x4527, o29x4429, o29x3957, o29x3968, o29x4524, o29x4469, o29x4445,
   o29x4386, o29x4013, o29x4000, o29x4001, o29x4399] q29x3f2Part0136 q29x3f2Part0137
    q29x3f2Part0138 q29x3f2Part0139)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0141 : Tree := (.leaf [o29x3840, o29x3982, o29x4367,
    o29x4527, o29x3988, o29x4380, o29x4524,
   o29x4521, o29x4386])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0142 : Tree := (.leaf
    [o29x3840,o29x4537,o29x3988,o29x4333,o29x4521,o29x3797,o29x4386,o29x3929,o29x3754])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0143 : Tree := (.leaf
    [o29x4555,o29x4553,o29x4527,o29x4537,o29x4333,o29x4380,o29x4482])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0144 : Tree := (.leaf [o29x4362, o29x4450, o29x4553,
    o29x4367, o29x4527, o29x4537, o29x4471, o29x4333,
   o29x4380, o29x4116, o29x4386])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0145 : Tree := (.split [o29x3945, o29x3950, o29x3924,
    o29x3768, o29x3943, o29x3867, o29x4407, o29x4486,
   o29x4429, o29x3957, o29x4540, o29x3968, o29x4541, o29x4013, o29x4000, o29x4001, o29x4543,
   o29x4002] q29x3f2Part0141 q29x3f2Part0142 q29x3f2Part0143 q29x3f2Part0144)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0146 : Tree := (.leaf [o29x4362, o29x3768, o29x4367,
    o29x3968, o29x4386])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0147 : Tree := (.leaf [o29x3768,o29x3968,o29x4002])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0148 : Tree := (.leaf
    [o29x4138,o29x4087,o29x4152,o29x4551,o29x4546])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0149 : Tree := (.leaf [o29x4138,o29x4386,o29x4399])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0150 : Tree := (.split [o29x3945, o29x3950, o29x4555,
    o29x4450, o29x4553, o29x4099, o29x4527, o29x4407,
   o29x4486, o29x4537, o29x3957, o29x4539, o29x4471, o29x4540, o29x4333, o29x4380, o29x4541,
   o29x4116, o29x4013, o29x4000] q29x3f2Part0146 q29x3f2Part0147 q29x3f2Part0148
    q29x3f2Part0149)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0151 : Tree := (.leaf [o29x3945, o29x4270, o29x4373,
    o29x4469, o29x4001, o29x4472])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0152 : Tree := (.leaf
    [o29x3945,o29x4540,o29x4541,o29x4524,o29x4469,o29x4000])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0153 : Tree := (.leaf [o29x3872, o29x4138, o29x4555,
    o29x4451, o29x4412, o29x4217, o29x4540, o29x4541,
   o29x4000, o29x4557])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0154 : Tree := (.leaf
    [o29x4198,o29x4138,o29x4336,o29x4412,o29x4373,o29x4421,o29x4488,o29x4557])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0155 : Tree := (.split [o29x3950, o29x3924, o29x4362,
    o29x4364, o29x4450, o29x4341, o29x4553, o29x3817,
   o29x4367, o29x4368, o29x4486, o29x4429, o29x4471, o29x4333, o29x4381, o29x4445, o29x4116,
   o29x4386, o29x4479, o29x4480, o29x4481, o29x4482, o29x4556, o29x4398, o29x4399] q29x3f2Part0151
    q29x3f2Part0152 q29x3f2Part0153 q29x3f2Part0154)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0156 : Tree := (.split [o29x3977, o29x4239, o29x3864,
    o29x3978, o29x4273, o29x3829, o29x4361, o29x3918,
   o29x3873, o29x4003, o29x3942, o29x3767, o29x4363, o29x4475, o29x4008, o29x3986, o29x4371,
   o29x4528, o29x4009, o29x4466, o29x4526, o29x4476, o29x4446, o29x4552, o29x3874, o29x4454,
   o29x4416, o29x4383, o29x4544, o29x3999, o29x4388, o29x4473, o29x4389, o29x4470, o29x4533,
   o29x4462] q29x3f2Part0140 q29x3f2Part0145 q29x3f2Part0150 q29x3f2Part0155)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0157 : Tree := (.split [o29x4018, o29x4501, o29x4040,
    o29x3815, o29x3980, o29x4004, o29x3935, o29x3889,
   o29x4005, o29x4041, o29x4050, o29x4502, o29x4042, o29x3983, o29x3818, o29x3985, o29x4405,
   o29x4503, o29x4436, o29x3779, o29x4465, o29x4430, o29x4019, o29x4504, o29x4437, o29x4010,
   o29x4438, o29x4372, o29x4505, o29x4506, o29x4011, o29x4012, o29x4413, o29x3961, o29x4507,
   o29x4452, o29x4508, o29x4044, o29x4509, o29x3789, o29x4510, o29x4455, o29x4384, o29x3997,
   o29x4024, o29x3998, o29x4447, o29x4487, o29x4511, o29x4512, o29x3944, o29x4027, o29x4513,
   o29x4514, o29x4515, o29x4516, o29x4048, o29x4441, o29x4440, o29x4442, o29x4517, o29x4400,
   o29x4054, o29x4518, o29x4015, o29x4055] q29x3f2Part0093 q29x3f2Part0114 q29x3f2Part0135
    q29x3f2Part0156)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0158 : Tree := (.leaf [o29x3767,
   o29x3817, o29x4491])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0159 : Tree := (.leaf [o29x3872,o29x3767,o29x4541])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0160 : Tree := (.leaf
    [o29x4083,o29x4546,o29x4577,o29x4578,o29x4491])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0161 : Tree := (.leaf [o29x4463,o29x4491])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0162 : Tree := (.split [o29x4084, o29x4198, o29x4336,
    o29x3942, o29x4362, o29x4364, o29x3818,
   o29x4368, o29x4576, o29x4421, o29x4524, o29x4381, o29x4384, o29x4557] q29x3f2Part0158
    q29x3f2Part0159 q29x3f2Part0160 q29x3f2Part0161)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0163 : Tree := (.leaf [o29x4083, o29x4198, o29x3864])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0164 : Tree := (.leaf
    [o29x3942,o29x3779,o29x4451,o29x4010,o29x4152,o29x4540])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0165 : Tree := (.leaf [o29x4083,o29x4248])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0166 : Tree := (.leaf [o29x4083,o29x4198])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0167 : Tree := (.split [o29x3872, o29x3829, o29x4361,
    o29x4040, o29x3767, o29x4006, o29x3818, o29x4009,
   o29x3957, o29x3961, o29x4579, o29x4044, o29x4580, o29x4551, o29x4380, o29x4541, o29x3789,
   o29x4384, o29x3997, o29x3998, o29x4447, o29x4546, o29x4257, o29x4399, o29x4557] q29x3f2Part0163
    q29x3f2Part0164 q29x3f2Part0165 q29x3f2Part0166)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0168 : Tree := (.leaf [o29x3872, o29x4203])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0169 : Tree := (.leaf [o29x3872,o29x4141,o29x4248])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0170 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0171 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0172 : Tree := (.split [o29x4083, o29x4040, o29x4336,
    o29x3938, o29x4006, o29x3957, o29x4104, o29x4581,
   o29x4582, o29x4576, o29x3998, o29x4546, o29x4578, o29x4399, o29x4197, o29x4557] q29x3f2Part0168
    q29x3f2Part0169 q29x3f2Part0170 q29x3f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0173 : Tree := (.leaf [o29x4364,
   o29x4463, o29x4134])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0174 : Tree := (.leaf
    [o29x4364,o29x4104,o29x4577,o29x4578,o29x4557])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0175 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0176 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0177 : Tree := (.split [o29x4083, o29x4084, o29x4198,
    o29x4203, o29x4582, o29x4576, o29x4491] q29x3f2Part0173 q29x3f2Part0174 q29x3f2Part0175
    q29x3f2Part0176)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0178 : Tree := (.split [o29x3977, o29x4138, o29x3950,
    o29x4273, o29x3918, o29x3873,
   o29x4003, o29x3815, o29x3980, o29x4363, o29x3935, o29x4090, o29x4450, o29x4005, o29x3983,
   o29x4371, o29x4035, o29x4528, o29x4019, o29x4573, o29x4438, o29x4372, o29x4412, o29x3917,
   o29x4507, o29x4471, o29x4574, o29x4575, o29x4552, o29x3874, o29x4416, o29x4046, o29x4457,
   o29x4554, o29x4388, o29x4193, o29x4229, o29x4556, o29x4470, o29x4400, o29x4518, o29x4055,
   o29x4462] q29x3f2Part0162 q29x3f2Part0167 q29x3f2Part0172 q29x3f2Part0177)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0179 : Tree := (.leaf [o29x3945, o29x3942, o29x4450,
    o29x3779,
   o29x4010, o29x4384])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0180 : Tree := (.leaf
    [o29x3945,o29x4141,o29x3779,o29x3845,o29x4010,o29x4384,o29x4548])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0181 : Tree := (.leaf
    [o29x4141,o29x4142,o29x3845,o29x4235,o29x4106,o29x4585,o29x4229,o29x4586])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0182 : Tree := (.leaf [o29x4083,o29x4141])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0183 : Tree := (.split [o29x3872, o29x4138, o29x3815,
    o29x3980, o29x4363, o29x3818, o29x4371, o29x4152,
   o29x4412, o29x4579, o29x4540, o29x4400] q29x3f2Part0179 q29x3f2Part0180 q29x3f2Part0181
    q29x3f2Part0182)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0184 : Tree := (.leaf [o29x3980, o29x4363, o29x3779,
    o29x4010, o29x4384])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0185 : Tree := (.leaf
    [o29x3980,o29x4363,o29x3779,o29x4010,o29x4384])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0186 : Tree := (.leaf
    [o29x3915,o29x4039,o29x4140,o29x4010,o29x4342,o29x4590])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0187 : Tree := (.leaf [o29x4140,o29x3980,o29x4363,o29x4412])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0188 : Tree := (.split [o29x3872, o29x4034, o29x4246,
    o29x4141, o29x4142, o29x3845, o29x4152, o29x4587,
   o29x3893, o29x4579, o29x4540, o29x4536, o29x4260, o29x4588, o29x4589, o29x4548] q29x3f2Part0184
    q29x3f2Part0185 q29x3f2Part0186 q29x3f2Part0187)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0189 : Tree := (.leaf [o29x3872, o29x4213, o29x4412,
    o29x4536])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0190 : Tree := (.leaf [o29x3872,o29x4213,o29x4536])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0191 : Tree := (.leaf [o29x4083])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0192 : Tree := (.leaf [o29x4083])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0193 : Tree := (.split [o29x3915, o29x4140, o29x4141,
    o29x4152, o29x3893, o29x4342, o29x4104, o29x4590,
   o29x4540, o29x4260] q29x3f2Part0189 q29x3f2Part0190 q29x3f2Part0191 q29x3f2Part0192)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0194 : Tree := (.leaf [o29x3872])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0195 : Tree := (.leaf [o29x3872])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0196 : Tree := (.leaf [o29x3915])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0197 : Tree := (.leaf [o29x4582])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0198 : Tree := (.split [o29x4083, o29x4336, o29x4141,
    o29x3983, o29x4371, o29x4104, o29x4412, o29x4197,
   o29x4462] q29x3f2Part0194 q29x3f2Part0195 q29x3f2Part0196 q29x3f2Part0197)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0199 : Tree := (.split [o29x3977, o29x3950, o29x4273,
    o29x4052, o29x3829, o29x4040, o29x3918, o29x3873,
   o29x4003, o29x3767, o29x3935, o29x3938, o29x4549, o29x4005, o29x4006, o29x4248, o29x4537,
   o29x4215, o29x4528, o29x4009, o29x3988, o29x4438, o29x4534, o29x3957, o29x4038, o29x4581,
   o29x4538, o29x4539, o29x4583, o29x3961, o29x4550, o29x4044, o29x4580, o29x4575, o29x4551,
   o29x4552, o29x4541, o29x4416, o29x3971, o29x3998, o29x4013, o29x4388, o29x4447, o29x4546,
   o29x3972, o29x4578, o29x4584, o29x4193, o29x4470, o29x4399, o29x4518, o29x4055, o29x4557]
    q29x3f2Part0183 q29x3f2Part0188 q29x3f2Part0193 q29x3f2Part0198)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0200 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0201 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0202 : Tree := (.split [o29x4239, o29x3978, o29x4087,
    o29x4555, o29x4206, o29x3831, o29x4050, o29x4502,
   o29x4475, o29x3984, o29x4099, o29x4407, o29x4486, o29x3986, o29x4430, o29x4466, o29x4526,
   o29x3991, o29x4476, o29x4505, o29x4490, o29x4012, o29x4413, o29x4452, o29x4494, o29x4333,
   o29x4510, o29x4488, o29x4558, o29x4241, o29x4114, o29x4445, o29x3913, o29x4559, o29x4544,
   o29x4116, o29x4560, o29x4561, o29x4562, o29x4479, o29x4032, o29x4480, o29x4389, o29x4481,
   o29x4563, o29x3877, o29x3944, o29x4564, o29x4513, o29x4565, o29x4566, o29x4567, o29x4568,
   o29x4569, o29x4570, o29x3928, o29x4571, o29x4391, o29x4014, o29x4535, o29x4572, o29x4396,
   o29x4054, o29x4015] q29x3f2Part0178 q29x3f2Part0199 q29x3f2Part0200 q29x3f2Part0201)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0203 : Tree := (.leaf [o29x4083])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0204 : Tree := (.leaf [o29x4008])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0205 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0206 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0207 : Tree := (.split [o29x3978, o29x3814, o29x3885,
    o29x4148,
   o29x4406, o29x4354, o29x4374, o29x4610, o29x4383, o29x4400] q29x3f2Part0203 q29x3f2Part0204
    q29x3f2Part0205 q29x3f2Part0206)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0208 : Tree := (.leaf [o29x3977, o29x3814, o29x4374])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0209 : Tree := (.leaf
    [o29x3977,o29x4611,o29x4374,o29x4452,o29x4126])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0210 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0211 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0212 : Tree := (.split [o29x3978, o29x3873, o29x3885,
    o29x4148, o29x4008, o29x4406, o29x4354, o29x4383,
   o29x4400] q29x3f2Part0208 q29x3f2Part0209 q29x3f2Part0210 q29x3f2Part0211)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0213 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0214 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0215 : Tree := (.split [o29x4199, o29x4335, o29x4201,
    o29x4086,
   o29x4040, o29x4402, o29x4363, o29x4088, o29x4364, o29x4602, o29x4603, o29x4604, o29x4042,
   o29x4298, o29x4051, o29x4463, o29x4605, o29x4300, o29x4475, o29x4606, o29x4210, o29x4492,
   o29x4367, o29x4368, o29x4527, o29x4103, o29x4372, o29x3990, o29x4583, o29x4375, o29x4376,
   o29x4325, o29x4607, o29x4045, o29x4484, o29x4456, o29x4564, o29x4608, o29x4609, o29x4570,
   o29x4530, o29x4330, o29x4393, o29x4401] q29x3f2Part0207 q29x3f2Part0212 q29x3f2Part0213
    q29x3f2Part0214)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0216 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0217 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0218 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0219 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0220 : Tree := (.split [o29x3977, o29x4327, o29x4335,
    o29x4052,
   o29x4040, o29x4298, o29x3817, o29x4478, o29x4383, o29x4384, o29x3976] q29x3f2Part0216
    q29x3f2Part0217 q29x3f2Part0218 q29x3f2Part0219)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0221 : Tree := (.leaf [o29x3817])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0222 : Tree := (.leaf [o29x3817])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0223 : Tree := (.leaf [o29x4298,o29x3817])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0224 : Tree := (.leaf [o29x4199])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0225 : Tree := (.split [o29x3977, o29x3950, o29x4336,
    o29x3918, o29x3924, o29x3942, o29x3935, o29x4476,
   o29x4478, o29x4384, o29x4481] q29x3f2Part0221 q29x3f2Part0222 q29x3f2Part0223
    q29x3f2Part0224)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0226 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0227 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0228 : Tree := (.split [o29x4239, o29x4138, o29x3978,
    o29x4361, o29x3873, o29x4003, o29x3980, o29x4344,
   o29x4363, o29x4364, o29x4612, o29x3983, o29x4463, o29x4008, o29x4367, o29x4301, o29x4368,
   o29x4527, o29x4486, o29x4370, o29x4372, o29x4217, o29x4452, o29x4484, o29x4381, o29x4443,
   o29x4479, o29x4272, o29x4480, o29x4389, o29x4511, o29x4564, o29x4608, o29x4570, o29x4393,
   o29x4400, o29x4401, o29x4015, o29x4462] q29x3f2Part0220 q29x3f2Part0225 q29x3f2Part0226
    q29x3f2Part0227)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0229 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0230 : Tree := (.leaf [o29x4136])
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0231 : Tree := (.split [o29x4084, o29x4198, o29x4501,
    o29x4273, o29x3981, o29x4362, o29x4090, o29x4450,
   o29x4341, o29x4489, o29x4005, o29x4591, o29x4267, o29x4366, o29x4464, o29x4270, o29x4101,
   o29x4214, o29x3991, o29x4412, o29x4576, o29x4592, o29x4490, o29x4446, o29x4421, o29x4471,
   o29x4575, o29x4524, o29x4488, o29x4593, o29x3874, o29x4454, o29x4474, o29x4467, o29x4495,
   o29x4594, o29x4491, o29x4595, o29x4596, o29x4597, o29x4598, o29x4599, o29x4600, o29x4392,
   o29x4500, o29x4601, o29x4399, o29x4518] q29x3f2Part0215 q29x3f2Part0228 q29x3f2Part0229
    q29x3f2Part0230)
/-- Generated certificate helper. -/
noncomputable def q29x3f2Part0232 : Tree := (.split [] q29x3f2Part0072 q29x3f2Part0157
    q29x3f2Part0202 q29x3f2Part0231)

/-- Generated certificate tree. -/
noncomputable def q29x3f2 : Tree := q29x3f2Part0232
theorem okq29x3f2 : (covered 29 dirs29 (1, 2, 4) (0, 1, 0) (1, 0, 1) q29x3f2 |||
  (sunMask% [
      "840208z16/10082z18/441z13/4100000004z45/208z28/41z15/1z14/8z93/82z16/4z154/400",
      "01z10/8z87/1010800000020010000000042z28/2z11/8z24/40002040000000001022208z59/4",
      "z26/4002206a21502a2130140620000000804400000011a8z14/3ez12/816z163/2z20/8z85/20",
      "210000000400200000000841z24/2004z10/1z144/c18000000011z20/4z15/20000000002z12/",
      "100002z138/408z40/az443/4z1248/14z53/54z18/2001z124/1004z51/4z28/8z34/100002z1",
      "7/2800000022448z24/2z11/81000000200001z23/200011z16/11z59/4z144/4z102/2z10/19z",
      "42/6z18/800004z28/1z33/2z40/8z114/2z32/42z20/1z39/1080000000008z67/21z38/1z96/",
      "40320c0000080000az81/1z13/410000010000009z20/8z21/24z27/41z18/10800004002088z8",
      "2/cz14/4z1552/20b00002a4z52/22c000015800008000060004z146/108z68/1z20/800d50800",
      "3402z55/5508a8400050800210002z47/c204z33/4204081z13/2z205/4z42/801402000000000",
      "aa1z47/a8400000800210002z62/104z20/2z61/4z87/22z16/1008z59/440000000004z66/200",
      "8z25/4z23/1404010c8000810000000010102z74/2z116/40125820024b04z34/2z15/86080000",
      "0000b040000002040020808z86/11z17/8z279/4108z24/84z16/2z415/88000001z783/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
