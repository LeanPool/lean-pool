/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x6 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x6f5` for the tripleq23x6face5 case. -/
noncomputable def q23x6f5Part0000 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0001 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0002 : Tree := (.leaf [o23x5715])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0004 : Tree := (.split [o23x5580, o23x5710, o23x3955,
    o23x4086, o23x5631, o23x5725] q23x6f5Part0000 q23x6f5Part0001 q23x6f5Part0002
    q23x6f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0005 : Tree := (.leaf [o23x5719])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0006 : Tree := (.leaf [o23x5613])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0007 : Tree := (.leaf [o23x4786])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0008 : Tree := (.leaf [o23x4786,o23x4118])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0009 : Tree := (.split
    [o23x5580,o23x4243,o23x5721,o23x4086,o23x3965,o23x4402,o23x5669] q23x6f5Part0005
    q23x6f5Part0006 q23x6f5Part0007 q23x6f5Part0008)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0010 : Tree := (.leaf [o23x5580,o23x5831,o23x5533,o23x3970])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0011 : Tree := (.leaf [o23x5580,o23x5533])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0012 : Tree := (.leaf [o23x5831,o23x3970,o23x4507])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0013 : Tree := (.leaf [o23x5831,o23x4507])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0014 : Tree := (.split [o23x5710,o23x3955,o23x5631,o23x5725]
    q23x6f5Part0010 q23x6f5Part0011 q23x6f5Part0012 q23x6f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0015 : Tree := (.leaf [o23x5580,o23x3955,o23x4785])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0016 : Tree := (.leaf [o23x4118,o23x5719])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0017 : Tree := (.leaf [o23x3955,o23x4785,o23x4118])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0018 : Tree := (.leaf [o23x4785,o23x3965,o23x4118])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0019 : Tree := (.split [o23x4243,o23x4786,o23x4402,o23x4002]
    q23x6f5Part0015 q23x6f5Part0016 q23x6f5Part0017 q23x6f5Part0018)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0020 : Tree := (.split [o23x4016, o23x5844, o23x4154,
    o23x5691, o23x4163, o23x5614, o23x3958, o23x5707, o23x4174, o23x5626, o23x5593, o23x4075,
    o23x4125, o23x4189, o23x5616, o23x4088, o23x3972, o23x4119, o23x5603, o23x5679, o23x4092,
    o23x5632, o23x5723, o23x5718, o23x5634, o23x4352, o23x4933, o23x5709, o23x4766, o23x4689,
    o23x4321] q23x6f5Part0004 q23x6f5Part0009 q23x6f5Part0014 q23x6f5Part0019)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0021 : Tree := (.leaf [o23x5721, o23x5703])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0022 : Tree := (.leaf [o23x5703])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0023 : Tree := (.leaf [o23x5721])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0024 : Tree := (.leaf [o23x6033])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0025 : Tree := (.split [o23x5613, o23x5844, o23x5580]
    q23x6f5Part0021 q23x6f5Part0022 q23x6f5Part0023 q23x6f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0026 : Tree := (.leaf [o23x4083])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0027 : Tree := (.leaf [o23x4083])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0028 : Tree := (.leaf [o23x5631,o23x4525,o23x6033,o23x4933])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0029 : Tree := (.leaf [o23x4271])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0030 : Tree := (.split [o23x5613,o23x5580,o23x5532]
    q23x6f5Part0026 q23x6f5Part0027 q23x6f5Part0028 q23x6f5Part0029)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0031 : Tree := (.leaf [o23x5844])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0032 : Tree := (.leaf [o23x4301,o23x5766])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0033 : Tree := (.leaf [o23x5533,o23x6034,o23x4946])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0034 : Tree := (.leaf [o23x4301,o23x5766,o23x4946])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0035 : Tree := (.split [o23x4515, o23x4525, o23x5794,
    o23x4088, o23x3972, o23x5632, o23x5723, o23x6033,
   o23x4926, o23x4933] q23x6f5Part0031 q23x6f5Part0032 q23x6f5Part0033 q23x6f5Part0034)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0036 : Tree := (.leaf [o23x4088, o23x5632, o23x5723,
    o23x4933])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0037 : Tree := (.leaf [o23x4271,o23x4946])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0038 : Tree := (.leaf [o23x5632,o23x5723,o23x4946,o23x4933])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0039 : Tree := (.leaf [o23x4271,o23x4946])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0040 : Tree := (.split [o23x4524, o23x5873, o23x4525,
    o23x5794, o23x4301, o23x5766, o23x6033, o23x4926] q23x6f5Part0036 q23x6f5Part0037
    q23x6f5Part0038 q23x6f5Part0039)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0041 : Tree := (.split [o23x4016, o23x4243, o23x4154,
    o23x5691, o23x5652, o23x4141, o23x4110, o23x3958,
   o23x5584, o23x5640, o23x5707, o23x4174, o23x3965, o23x4189, o23x5616, o23x4118, o23x4402,
   o23x4089, o23x4090, o23x5535, o23x5679, o23x5669, o23x4034, o23x5586, o23x5568, o23x5718,
   o23x4408, o23x3998, o23x4267, o23x5719, o23x5709, o23x5722, o23x4252, o23x4321] q23x6f5Part0025
    q23x6f5Part0030 q23x6f5Part0035 q23x6f5Part0040)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0043 : Tree := (.leaf [o23x4946])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0044 : Tree := (.leaf [o23x4466])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0045 : Tree := (.leaf [o23x4946])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0046 : Tree := (.split [o23x4415, o23x3954, o23x5710,
    o23x3955, o23x5691, o23x5831,
   o23x5616, o23x4507, o23x5679, o23x4727, o23x5708, o23x4226, o23x5634] q23x6f5Part0042
    q23x6f5Part0043 q23x6f5Part0044 q23x6f5Part0045)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0047 : Tree := (.leaf [o23x4083,
   o23x5626, o23x4507, o23x4727, o23x4689])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0048 : Tree := (.leaf
    [o23x4243,o23x5584,o23x4515,o23x5626,o23x4222,o23x6038])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0049 : Tree := (.leaf [o23x4415,o23x5710,o23x4727])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0050 : Tree := (.leaf [o23x4515,o23x4222,o23x4507,o23x4756])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0051 : Tree := (.split [o23x3954, o23x4154, o23x5691,
    o23x4163, o23x4141, o23x3958, o23x4525, o23x4075,
   o23x5616, o23x4118, o23x5679, o23x4555, o23x4946, o23x4743, o23x4766] q23x6f5Part0047
    q23x6f5Part0048 q23x6f5Part0049 q23x6f5Part0050)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0052 : Tree := (.leaf [o23x3954, o23x5708, o23x4495])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0053 : Tree := (.leaf [o23x3954,o23x5616,o23x5708])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0054 : Tree := (.leaf [o23x4583,o23x5564,o23x5798,o23x5612])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0055 : Tree := (.leaf [o23x5798,o23x4495,o23x5612])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0056 : Tree := (.split [o23x4415, o23x4466, o23x5710,
    o23x4154, o23x4163, o23x5831, o23x4507, o23x4727,
   o23x4526, o23x4756, o23x5755] q23x6f5Part0052 q23x6f5Part0053 q23x6f5Part0054
    q23x6f5Part0055)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0057 : Tree := (.leaf [o23x4415, o23x3954, o23x5710,
    o23x5616, o23x5679, o23x6039])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0058 : Tree := (.leaf [o23x3954, o23x5691, o23x4515,
    o23x4075, o23x5616, o23x4118, o23x4222, o23x5679,
   o23x4555, o23x4766, o23x4321])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0059 : Tree := (.leaf
    [o23x4415,o23x4466,o23x3954,o23x5710,o23x4154,o23x4495])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0060 : Tree := (.leaf [o23x5691, o23x4141, o23x4515,
    o23x4647, o23x4118, o23x4222, o23x4772, o23x5856,
   o23x4555, o23x4226, o23x4495, o23x4782, o23x4321])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0061 : Tree := (.split [o23x5835, o23x4525, o23x4507,
    o23x4727, o23x4526, o23x4946, o23x5837, o23x4756,
   o23x4743, o23x5755] q23x6f5Part0057 q23x6f5Part0058 q23x6f5Part0059 q23x6f5Part0060)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0062 : Tree := (.split [o23x5614, o23x4261, o23x4785,
    o23x4786, o23x4725, o23x4174, o23x5593, o23x5847,
   o23x4189, o23x4088, o23x4318, o23x4090, o23x6034, o23x5963, o23x4432, o23x4092, o23x4554,
   o23x5865, o23x5605, o23x5628, o23x5725, o23x5632, o23x5539, o23x5723, o23x4948, o23x4194,
   o23x5855, o23x5718, o23x4352, o23x6035, o23x4937, o23x5849, o23x4926, o23x5545, o23x6036,
   o23x5547, o23x5637, o23x4933, o23x5709, o23x4676, o23x4907, o23x6037, o23x5852, o23x4734,
   o23x4531, o23x5639] q23x6f5Part0046 q23x6f5Part0051 q23x6f5Part0056 q23x6f5Part0061)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0063 : Tree := (.leaf [o23x4016, o23x4243, o23x5652,
    o23x4785, o23x4174, o23x6034])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0064 : Tree := (.leaf
    [o23x4016,o23x4243,o23x4524,o23x5652,o23x5873,o23x4174,o23x4301,o23x5678,o23x4252])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0065 : Tree := (.leaf
    [o23x4785,o23x6034,o23x4352,o23x4756,o23x5547,o23x6038])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0066 : Tree := (.leaf
    [o23x5873,o23x4301,o23x5678,o23x4554,o23x5725,o23x4820])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0067 : Tree := (.split [o23x3954, o23x4154, o23x3958,
    o23x4786,
   o23x5640, o23x5707, o23x5626, o23x4075, o23x4189, o23x5616, o23x4088, o23x4089, o23x4092,
   o23x4034, o23x5605, o23x5632, o23x5568, o23x5723, o23x5718, o23x5545, o23x4267, o23x4278,
   o23x5709] q23x6f5Part0063 q23x6f5Part0064 q23x6f5Part0065 q23x6f5Part0066)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0068 : Tree := (.leaf [o23x4016, o23x4786])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0069 : Tree := (.leaf [o23x5683,o23x5669,o23x4408])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0070 : Tree := (.leaf [o23x4786,o23x5707,o23x3994])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0071 : Tree := (.leaf [o23x5683,o23x4786])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0072 : Tree := (.split [o23x4271, o23x4154, o23x5652,
    o23x5873, o23x5584, o23x5640, o23x5616, o23x4301,
   o23x4034, o23x4404, o23x5605, o23x6041, o23x5718, o23x5983] q23x6f5Part0068 q23x6f5Part0069
    q23x6f5Part0070 q23x6f5Part0071)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0073 : Tree := (.leaf [o23x3954, o23x4785, o23x4088,
    o23x6034, o23x4092,
   o23x4034, o23x5547])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0074 : Tree := (.leaf [o23x4089,o23x5744,o23x4034])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0075 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0076 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0077 : Tree := (.split [o23x4261, o23x5873, o23x4786,
    o23x4725, o23x4075, o23x4189, o23x5616, o23x4301,
   o23x5678, o23x4554, o23x4669, o23x4727, o23x5605, o23x5725, o23x5632, o23x5723, o23x5718,
   o23x4352, o23x5849, o23x4756, o23x4159, o23x4123, o23x5843, o23x6042, o23x5709, o23x4676,
   o23x5804, o23x6038, o23x6043] q23x6f5Part0073 q23x6f5Part0074 q23x6f5Part0075
    q23x6f5Part0076)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0078 : Tree := (.leaf [o23x4261, o23x5707,
   o23x5723])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0079 : Tree := (.leaf [o23x5718,o23x6044])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0080 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0081 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0082 : Tree := (.split [o23x4271, o23x5873, o23x4786,
    o23x4075, o23x5616, o23x4301, o23x4839, o23x5744,
   o23x4034, o23x4404, o23x4727, o23x6041, o23x4820, o23x5946] q23x6f5Part0078 q23x6f5Part0079
    q23x6f5Part0080 q23x6f5Part0081)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0083 : Tree := (.split [o23x5691, o23x4141, o23x4515,
    o23x4525, o23x5794, o23x4118, o23x4222, o23x4402,
   o23x4090, o23x5679, o23x4432, o23x4555, o23x5628, o23x4948, o23x4194, o23x5855, o23x6035,
   o23x4946, o23x6033, o23x4926, o23x6040, o23x5821, o23x4743, o23x4374, o23x4933, o23x4310,
   o23x6037, o23x4321, o23x5852, o23x4531] q23x6f5Part0067 q23x6f5Part0072 q23x6f5Part0077
    q23x6f5Part0082)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0084 : Tree := (.split [o23x5597, o23x4313, o23x5598,
    o23x4351, o23x5714, o23x4117, o23x4770,
    o23x5961, o23x5694, o23x5676, o23x4179, o23x4111, o23x5534, o23x4029, o23x4915, o23x6028,
    o23x4344, o23x5562, o23x4405, o23x4152, o23x5566, o23x4183, o23x4919, o23x6029, o23x4921,
    o23x4755, o23x4731, o23x6030, o23x4103, o23x5663, o23x6031, o23x4758, o23x5575, o23x4108,
    o23x5638, o23x5665, o23x5666, o23x6032, o23x4741] q23x6f5Part0020 q23x6f5Part0041
    q23x6f5Part0062 q23x6f5Part0083)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0085 : Tree := (.leaf [o23x5613])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0086 : Tree := (.leaf [o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0087 : Tree := (.leaf [o23x5597])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0088 : Tree := (.leaf [o23x5873,o23x4129,o23x4946,o23x5687])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0089 : Tree := (.split [o23x4218, o23x4083, o23x3958]
    q23x6f5Part0085 q23x6f5Part0086 q23x6f5Part0087 q23x6f5Part0088)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0090 : Tree := (.leaf [o23x4227])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0091 : Tree := (.leaf [o23x4274,o23x4227])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0092 : Tree := (.leaf [o23x4946])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0093 : Tree := (.leaf [o23x4274])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0094 : Tree := (.split [o23x4272,o23x4218,o23x4083]
    q23x6f5Part0090 q23x6f5Part0091 q23x6f5Part0092 q23x6f5Part0093)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0095 : Tree := (.leaf [o23x5597, o23x6033])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0096 : Tree := (.leaf [o23x5603,o23x5680,o23x5687,o23x4832])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0097 : Tree := (.leaf [o23x5597,o23x6033])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0098 : Tree := (.leaf [o23x5680,o23x5687,o23x6033,o23x4832])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0099 : Tree := (.split [o23x5714, o23x5873, o23x3958,
    o23x5832, o23x4432, o23x6041, o23x4946, o23x4408] q23x6f5Part0095 q23x6f5Part0096
    q23x6f5Part0097 q23x6f5Part0098)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0100 : Tree := (.leaf [o23x5832, o23x4408])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0101 : Tree := (.leaf [o23x4272])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0102 : Tree := (.leaf [o23x5832,o23x6033,o23x4408])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0103 : Tree := (.leaf [o23x3957,o23x4296,o23x6033])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0104 : Tree := (.split [o23x5873, o23x5862, o23x5589,
    o23x5603, o23x4432, o23x6041, o23x4946, o23x5680,
   o23x5687, o23x4832] q23x6f5Part0100 q23x6f5Part0101 q23x6f5Part0102 q23x6f5Part0103)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0105 : Tree := (.split [o23x5620, o23x5692, o23x4154,
    o23x5598,
   o23x4351, o23x5652, o23x4314, o23x4110, o23x4117, o23x5653, o23x5654, o23x5532, o23x5640,
   o23x4189, o23x5616, o23x4402, o23x5534, o23x4090, o23x5535, o23x5679, o23x5562, o23x5669,
   o23x4034, o23x6047, o23x5718, o23x5766, o23x3984, o23x5621, o23x5611, o23x4810, o23x3987,
   o23x4567, o23x4267, o23x4103] q23x6f5Part0089 q23x6f5Part0094 q23x6f5Part0099
    q23x6f5Part0104)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0106 : Tree := (.leaf [o23x4083])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0107 : Tree := (.leaf [o23x3987])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0108 : Tree := (.leaf [o23x5960,o23x5562])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0109 : Tree := (.leaf [o23x5960])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0110 : Tree := (.split [o23x4218, o23x5692, o23x3957,
    o23x5654,
   o23x4274, o23x4189, o23x5679] q23x6f5Part0106 q23x6f5Part0107 q23x6f5Part0108
    q23x6f5Part0109)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0114 : Tree := (.leaf [o23x4304])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0115 : Tree := (.split
    [o23x4218,o23x5624,o23x4295,o23x3957,o23x4129,o23x4526] q23x6f5Part0111 q23x6f5Part0112
    q23x6f5Part0113 q23x6f5Part0114)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0116 : Tree := (.leaf [o23x5562,o23x3987])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0117 : Tree := (.leaf [o23x4218,o23x5624,o23x6048])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0118 : Tree := (.leaf [o23x5654,o23x6048,o23x5562])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0119 : Tree := (.leaf [o23x5624,o23x6048,o23x5562])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0120 : Tree := (.split [o23x5692,o23x5960,o23x5679,o23x5854]
    q23x6f5Part0116 q23x6f5Part0117 q23x6f5Part0118 q23x6f5Part0119)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0121 : Tree := (.leaf [o23x4218,o23x3957])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0122 : Tree := (.leaf [o23x4218,o23x4617,o23x3957,o23x5643])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0123 : Tree := (.leaf [o23x4617,o23x5774])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0124 : Tree := (.leaf [o23x4617,o23x5643,o23x5774])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0125 : Tree := (.split [o23x5624,o23x4295,o23x4129,o23x4526]
    q23x6f5Part0121 q23x6f5Part0122 q23x6f5Part0123 q23x6f5Part0124)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0126 : Tree := (.split [o23x5620, o23x4272, o23x4163,
    o23x4351, o23x5614, o23x5652, o23x4314, o23x4220,
   o23x4142, o23x5653, o23x5532, o23x5602, o23x4088, o23x5943, o23x4402, o23x5589, o23x5603,
   o23x5536, o23x5669, o23x5686, o23x4034, o23x5904, o23x5621, o23x4810, o23x5680, o23x5916,
   o23x5687, o23x5925, o23x4234, o23x4832] q23x6f5Part0110 q23x6f5Part0115 q23x6f5Part0120
    q23x6f5Part0125)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0127 : Tree := (.leaf [o23x4313, o23x4189, o23x5766])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0128 : Tree := (.leaf [o23x5620,o23x5960])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0129 : Tree := (.leaf [o23x4313,o23x5960])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0130 : Tree := (.leaf [o23x4314,o23x5960,o23x5617])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0131 : Tree := (.split [o23x5597, o23x4154, o23x5652,
    o23x4110,
   o23x4117, o23x4525, o23x5616, o23x5832, o23x4034, o23x4173, o23x5566, o23x5718, o23x4926,
   o23x4267, o23x4758] q23x6f5Part0127 q23x6f5Part0128 q23x6f5Part0129 q23x6f5Part0130)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0132 : Tree := (.leaf [o23x5620, o23x5692,
   o23x4154, o23x5714, o23x5653, o23x4525, o23x4915, o23x5832, o23x5611])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0133 : Tree := (.leaf
    [o23x5620,o23x5692,o23x4154,o23x5653,o23x6048,o23x5950])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0134 : Tree := (.leaf
    [o23x4154,o23x4525,o23x5950,o23x4915,o23x5832,o23x4526,o23x5925])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0135 : Tree := (.leaf
    [o23x6048,o23x5950,o23x5954,o23x4368,o23x6052,o23x5925])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0136 : Tree := (.split [o23x5618, o23x5652, o23x4314,
    o23x4110, o23x4220, o23x5960, o23x5532, o23x5602,
   o23x5616, o23x5534, o23x5603, o23x5536, o23x5669, o23x4034, o23x4173, o23x5633, o23x4363,
   o23x5904, o23x5718, o23x4810, o23x5680, o23x4395, o23x4832] q23x6f5Part0132 q23x6f5Part0133
    q23x6f5Part0134 q23x6f5Part0135)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0137 : Tree := (.leaf [o23x4267, o23x4374])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0138 : Tree := (.leaf [o23x4314,o23x5981,o23x5904])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0139 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0140 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0141 : Tree := (.split [o23x5597, o23x5960, o23x4525,
    o23x5616, o23x4111, o23x5829, o23x5832, o23x5536,
   o23x4034, o23x5566, o23x5928, o23x5633, o23x4951, o23x4926] q23x6f5Part0137 q23x6f5Part0138
    q23x6f5Part0139 q23x6f5Part0140)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0142 : Tree := (.leaf [o23x5616, o23x4111, o23x5534])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0143 : Tree := (.leaf
    [o23x5618,o23x6048,o23x5602,o23x5616,o23x4296,o23x5603,o23x4368])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0144 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0145 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0146 : Tree := (.split [o23x5942, o23x5960, o23x4525,
    o23x5981, o23x5950, o23x4915, o23x5832, o23x5536,
   o23x5669, o23x4034, o23x4173, o23x5903, o23x5928, o23x5904, o23x5954, o23x5754, o23x6053,
   o23x6054, o23x4810, o23x4956, o23x6052, o23x5769, o23x4446, o23x4666, o23x5925, o23x4943,
   o23x4832, o23x4299] q23x6f5Part0142 q23x6f5Part0143 q23x6f5Part0144 q23x6f5Part0145)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0147 : Tree := (.split [o23x5598, o23x4351, o23x5873,
    o23x5862, o23x5794, o23x4402, o23x5535, o23x6028,
   o23x5679, o23x5562, o23x4432, o23x4405, o23x5872, o23x4948, o23x6041, o23x4949, o23x4946,
   o23x6044, o23x5606, o23x5621, o23x6049, o23x6050, o23x5687, o23x6051, o23x4282, o23x6033,
   o23x4573, o23x6040, o23x5734, o23x4303] q23x6f5Part0131 q23x6f5Part0136 q23x6f5Part0141
    q23x6f5Part0146)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0148 : Tree := (.leaf [o23x5692, o23x4117, o23x5862,
    o23x4220, o23x6028, o23x6052])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0149 : Tree := (.leaf
    [o23x4272,o23x4220,o23x5774,o23x5928,o23x5916])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0150 : Tree := (.leaf [o23x5862,o23x5774,o23x6028,o23x5954])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0151 : Tree := (.leaf [o23x5933,o23x4295,o23x5928])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0152 : Tree := (.split [o23x5618, o23x5598, o23x4351,
    o23x5614, o23x5652, o23x5873,
   o23x5532, o23x4402, o23x5562, o23x5536, o23x4034, o23x5872, o23x5606, o23x5680, o23x6033]
    q23x6f5Part0148 q23x6f5Part0149 q23x6f5Part0150 q23x6f5Part0151)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0153 : Tree := (.leaf [o23x6033])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0154 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0155 : Tree := (.leaf [o23x6033])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0156 : Tree := (.leaf [o23x5932])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0157 : Tree := (.split [o23x5933, o23x5624, o23x4295,
    o23x5618, o23x4617, o23x4351, o23x5652, o23x4402,
   o23x5774, o23x4034, o23x4826, o23x5928, o23x4234, o23x5704] q23x6f5Part0153 q23x6f5Part0154
    q23x6f5Part0155 q23x6f5Part0156)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0158 : Tree := (.leaf [o23x5618, o23x4351, o23x5862,
    o23x4402, o23x6028, o23x5562,
   o23x5536, o23x4034, o23x5872, o23x5621, o23x5680])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0159 : Tree := (.leaf
    [o23x5933,o23x4295,o23x5618,o23x4402,o23x4034,o23x6057])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0160 : Tree := (.leaf [o23x5598, o23x4351, o23x5862,
    o23x6058, o23x5765, o23x4552, o23x6028, o23x5562,
   o23x5872, o23x6059, o23x5621, o23x5939, o23x5704])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0161 : Tree := (.leaf
    [o23x5932,o23x5933,o23x4295,o23x5618,o23x5652,o23x6059])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0162 : Tree := (.split [o23x5873, o23x4550, o23x5774,
    o23x5725, o23x5928, o23x5954, o23x5929, o23x5606,
   o23x4190, o23x6033] q23x6f5Part0158 q23x6f5Part0159 q23x6f5Part0160 q23x6f5Part0161)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0163 : Tree := (.leaf [o23x5618, o23x4034, o23x4826])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0164 : Tree := (.leaf [o23x5618,o23x4826,o23x6059])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0165 : Tree := (.leaf [o23x6059,o23x5749,o23x4458])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0166 : Tree := (.leaf [o23x5773,o23x4840,o23x5749,o23x4458])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0167 : Tree := (.split [o23x5932, o23x5933, o23x4295,
    o23x4617, o23x5614, o23x5652, o23x5774, o23x5725,
   o23x5928, o23x5954, o23x4190] q23x6f5Part0163 q23x6f5Part0164 q23x6f5Part0165
    q23x6f5Part0166)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0168 : Tree := (.split [o23x4163, o23x5942, o23x4142,
    o23x5653, o23x5960, o23x5981, o23x6048, o23x5602,
   o23x5950, o23x5794, o23x4737, o23x4296, o23x5657, o23x5535, o23x5603, o23x5669, o23x4805,
   o23x4526, o23x4405, o23x4173, o23x4225, o23x4363, o23x6041, o23x5904, o23x6055, o23x4368,
   o23x6049, o23x4810, o23x6056, o23x5769, o23x4939, o23x5687, o23x5748, o23x6051, o23x5945,
   o23x4282, o23x4573, o23x5925, o23x6040, o23x5734, o23x4943, o23x4303, o23x4071, o23x4832,
   o23x4299, o23x5788] q23x6f5Part0152 q23x6f5Part0157 q23x6f5Part0162 q23x6f5Part0167)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0169 : Tree := (.split [o23x4271, o23x5683, o23x4524,
    o23x5691, o23x4141, o23x4549, o23x4288, o23x5948,
   o23x5584, o23x4118, o23x4222, o23x5684, o23x4089, o23x5744, o23x5678, o23x5685, o23x5695,
   o23x4275, o23x4404, o23x5747, o23x5628, o23x5586, o23x4940, o23x5944, o23x6045, o23x5983,
   o23x4836, o23x3981, o23x4136, o23x4121, o23x4306, o23x5622, o23x5671, o23x4231, o23x5952,
   o23x5985, o23x4771, o23x6046, o23x5953] q23x6f5Part0105 q23x6f5Part0126 q23x6f5Part0147
    q23x6f5Part0168)
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0170 : Tree := (.leaf [o23x4414])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0171 : Tree := (.leaf [o23x5789])
/-- Generated certificate helper. -/
noncomputable def q23x6f5Part0172 : Tree := (.split [] q23x6f5Part0084 q23x6f5Part0169
    q23x6f5Part0170 q23x6f5Part0171)

/-- Generated certificate tree. -/
noncomputable def q23x6f5 : Tree := q23x6f5Part0172
theorem okq23x6f5 : (covered 23 dirs23 (3, 0, 1) (0, 0, -1) (1, 1, 0) q23x6f5 |||
  (sunMask% [
      "1z148/ez44/62z16/48z44/2z235/1z30/10000180000000002z126/4800000003z18/4z12/44z",
      "21/6000000200000042000000004z27/2z45/10084z12/4z22/6z14/2z50/4z13/1z30/100004z",
      "46/4z47/1z24/500840040200000004z22/2z37/6z45/2z13/10008z13/4z77/1z24/8z163/3z5",
      "4/200000004z137/88z24/8z56/4z283/68z20/8z22/4z73/40az16/2z21/8z184/28z20/8z353",
      "/8z285/801z31/40000000008z36/4z19/8z10/4z94/81z41/88z13/8z53/2z94/801z41/8z155",
      "5/241101z61/2z136/804z27/4z31/5000810008000000004z400/3200004z46/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
