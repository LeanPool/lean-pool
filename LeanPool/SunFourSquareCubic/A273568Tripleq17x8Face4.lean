/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x8 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x8f4` for the tripleq17x8face4 case. -/
noncomputable def q17x8f4Part0000 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0001 : Tree := (.leaf [o17x4673])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0002 : Tree := (.leaf [o17x5141,o17x4673])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0003 : Tree := (.leaf [o17x5247])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0004 : Tree := (.leaf [o17x5141,o17x5327])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0005 : Tree := (.split
    [o17x4665,o17x4667,o17x5125,o17x5110,o17x5087,o17x5118,o17x4678] q17x8f4Part0001
    q17x8f4Part0002 q17x8f4Part0003 q17x8f4Part0004)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0006 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0007 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0008 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0009 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0010 : Tree := (.split [o17x4803, o17x5356, o17x4976,
    o17x5110, o17x5370, o17x4678, o17x5328, o17x5361,
   o17x4931] q17x8f4Part0006 q17x8f4Part0007 q17x8f4Part0008 q17x8f4Part0009)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0011 : Tree := (.leaf [o17x4665])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0012 : Tree := (.leaf [o17x4665,o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0013 : Tree := (.leaf [o17x5385,o17x4818])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0014 : Tree := (.leaf [o17x4818,o17x5220])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0015 : Tree := (.split [o17x5247, o17x5357, o17x4892,
    o17x5110, o17x5032, o17x5370, o17x4678, o17x5328,
   o17x5361, o17x4917, o17x4931] q17x8f4Part0011 q17x8f4Part0012 q17x8f4Part0013
    q17x8f4Part0014)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0016 : Tree := (.split [o17x5082, o17x5102, o17x5104,
    o17x5084, o17x4707, o17x5085,
    o17x4689, o17x5108, o17x4792, o17x4775, o17x5088, o17x4690, o17x4691, o17x4958, o17x5112,
    o17x5089, o17x4730, o17x4988, o17x5181, o17x4692, o17x4694, o17x4779, o17x5120, o17x5448,
    o17x5137, o17x5122, o17x5094, o17x5449, o17x4681, o17x5138, o17x4754, o17x5098, o17x5101]
    q17x8f4Part0000 q17x8f4Part0005 q17x8f4Part0010 q17x8f4Part0015)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0017 : Tree := (.leaf [o17x4708, o17x5118])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0018 : Tree := (.leaf [o17x4758])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0019 : Tree := (.leaf [o17x5118])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0020 : Tree := (.leaf [o17x4758])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0021 : Tree := (.split [o17x4665, o17x5102, o17x4667,
    o17x4707, o17x4689, o17x5087, o17x4673, o17x4730, o17x5138] q17x8f4Part0017 q17x8f4Part0018
    q17x8f4Part0019 q17x8f4Part0020)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0022 : Tree := (.leaf [o17x4665, o17x4730, o17x5148])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0023 : Tree := (.leaf [o17x4665,o17x4730,o17x5148])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0024 : Tree := (.leaf [o17x4730,o17x4915])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0025 : Tree := (.leaf [o17x5194,o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0026 : Tree := (.split [o17x4737, o17x5102, o17x5165,
    o17x4758, o17x5084, o17x4667, o17x4708, o17x5146,
   o17x5170] q17x8f4Part0022 q17x8f4Part0023 q17x8f4Part0024 q17x8f4Part0025)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0027 : Tree := (.leaf [o17x5087, o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0028 : Tree := (.leaf [o17x5170,o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0029 : Tree := (.leaf [o17x4986,o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0030 : Tree := (.leaf [o17x5209])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0031 : Tree := (.split [o17x5102, o17x5165, o17x4758,
    o17x5084, o17x4667, o17x4707, o17x4689, o17x5137,
   o17x5138] q17x8f4Part0027 q17x8f4Part0028 q17x8f4Part0029 q17x8f4Part0030)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0032 : Tree := (.leaf [o17x5102, o17x5084])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0033 : Tree := (.leaf [o17x4708,o17x5176,o17x5100])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0035 : Tree := (.leaf [o17x4708,o17x5176])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0036 : Tree := (.split [o17x4737, o17x5209, o17x5165,
    o17x4758, o17x4667, o17x4707, o17x4986, o17x4915,
   o17x5138] q17x8f4Part0032 q17x8f4Part0033 q17x8f4Part0034 q17x8f4Part0035)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0037 : Tree := (.split [o17x5082, o17x5166, o17x5104,
    o17x4999, o17x5085, o17x5107, o17x5108, o17x5141,
   o17x5125, o17x4775, o17x4669, o17x4690, o17x4958, o17x5112, o17x5450, o17x5089, o17x4676,
   o17x4692, o17x4677, o17x4678, o17x5029, o17x4694, o17x4779, o17x5120, o17x5403, o17x4917,
   o17x5122, o17x5094, o17x5149, o17x4681, o17x4754, o17x5179, o17x5101, o17x4696] q17x8f4Part0021
    q17x8f4Part0026 q17x8f4Part0031 q17x8f4Part0036)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0038 : Tree := (.leaf [o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0039 : Tree := (.leaf [o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0040 : Tree := (.leaf [o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0041 : Tree := (.leaf [o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0042 : Tree := (.split [o17x5356, o17x5224, o17x5085,
    o17x4669,
   o17x4691, o17x4678, o17x4779] q17x8f4Part0038 q17x8f4Part0039 q17x8f4Part0040
    q17x8f4Part0041)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0043 : Tree := (.leaf [o17x4691,o17x4730,o17x4678])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0044 : Tree := (.leaf [o17x4691,o17x4678])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0045 : Tree := (.leaf [o17x5364,o17x4691])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0046 : Tree := (.leaf [o17x5317])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0047 : Tree := (.split
    [o17x5356,o17x5085,o17x4669,o17x4779,o17x5120] q17x8f4Part0043 q17x8f4Part0044
    q17x8f4Part0045 q17x8f4Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0048 : Tree := (.leaf [o17x5229,o17x5375])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0049 : Tree := (.leaf [o17x5085,o17x4779,o17x5375])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0050 : Tree := (.leaf [o17x5229])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0052 : Tree := (.split
    [o17x4786,o17x5224,o17x5364,o17x4691,o17x4678] q17x8f4Part0048 q17x8f4Part0049
    q17x8f4Part0050 q17x8f4Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0053 : Tree := (.leaf [o17x5224,o17x5085])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0054 : Tree := (.leaf [o17x5085,o17x4669,o17x5314])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0055 : Tree := (.leaf [o17x5451])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0056 : Tree := (.leaf [o17x4994,o17x5451])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0057 : Tree := (.split
    [o17x5356,o17x5364,o17x4986,o17x4779,o17x4984] q17x8f4Part0053 q17x8f4Part0054
    q17x8f4Part0055 q17x8f4Part0056)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0058 : Tree := (.split [o17x5385, o17x5082, o17x4818,
    o17x5247, o17x4808, o17x4707, o17x4689, o17x5108,
   o17x4792, o17x5110, o17x4775, o17x4690, o17x5032, o17x4958, o17x5112, o17x4988, o17x4795,
   o17x4692, o17x5370, o17x5328, o17x5361, o17x4797, o17x5403, o17x5046, o17x4917, o17x5372,
   o17x5230, o17x5122, o17x5149, o17x5138] q17x8f4Part0042 q17x8f4Part0047 q17x8f4Part0052
    q17x8f4Part0057)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0059 : Tree := (.leaf [o17x5102, o17x5247, o17x4678,
    o17x5449])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0060 : Tree := (.leaf [o17x5209,o17x5165,o17x5451,o17x4678])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0061 : Tree := (.leaf [o17x5385,o17x5356])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0062 : Tree := (.leaf [o17x5209,o17x5165,o17x5451])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0063 : Tree := (.split [o17x5082, o17x5104, o17x5085,
    o17x5108, o17x4892, o17x5125, o17x4669, o17x5032,
   o17x4958, o17x4692, o17x5328, o17x5361, o17x5120, o17x5403, o17x5122, o17x5149, o17x5402,
   o17x4754, o17x5179, o17x4684, o17x5101] q17x8f4Part0059 q17x8f4Part0060 q17x8f4Part0061
    q17x8f4Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0064 : Tree := (.leaf [o17x5085, o17x4958])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0065 : Tree := (.leaf
    [o17x4737,o17x5193,o17x5085,o17x5194,o17x5176])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0066 : Tree := (.leaf [o17x5085,o17x4958])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0067 : Tree := (.leaf
    [o17x4737,o17x5193,o17x5194,o17x5176,o17x5345])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0068 : Tree := (.split [o17x5209, o17x5082, o17x5104,
    o17x5165, o17x5108, o17x5125, o17x4669, o17x4690,
   o17x5451, o17x4915, o17x4678, o17x5120, o17x5403, o17x5149, o17x4754, o17x5179, o17x5099]
    q17x8f4Part0064 q17x8f4Part0065 q17x8f4Part0066 q17x8f4Part0067)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0069 : Tree := (.leaf [o17x4669])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0070 : Tree := (.leaf [o17x4669])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0071 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0072 : Tree := (.leaf [o17x4776])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0073 : Tree := (.split
    [o17x5236,o17x5385,o17x5082,o17x5085,o17x4690,o17x5149] q17x8f4Part0069 q17x8f4Part0070
    q17x8f4Part0071 q17x8f4Part0072)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0074 : Tree := (.leaf [o17x5085, o17x4690,
   o17x5149])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0075 : Tree := (.leaf [o17x4769,o17x5149,o17x5176])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0076 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0077 : Tree := (.leaf [o17x5176])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0078 : Tree := (.split [o17x5236, o17x4803, o17x4806,
    o17x4669, o17x5314, o17x5036] q17x8f4Part0074 q17x8f4Part0075 q17x8f4Part0076
    q17x8f4Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0079 : Tree := (.split [o17x5166, o17x4758, o17x4809,
    o17x4707, o17x4999, o17x5107, o17x4689, o17x4775,
   o17x5112, o17x4994, o17x5407, o17x5450, o17x4986, o17x4988, o17x4795, o17x4694, o17x5317,
   o17x4779, o17x4797, o17x5034, o17x4917, o17x5448, o17x5137, o17x5138, o17x5220, o17x4898]
    q17x8f4Part0063 q17x8f4Part0068 q17x8f4Part0073 q17x8f4Part0078)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0080 : Tree := (.split [o17x4756, o17x4686, o17x4704,
    o17x4687, o17x5105, o17x5131, o17x4727,
    o17x5346, o17x5134, o17x4688, o17x4938, o17x4702, o17x4831, o17x5135, o17x4939, o17x5237,
    o17x5139, o17x5136, o17x4726, o17x5114, o17x5117, o17x5373, o17x4675, o17x5187, o17x4700,
    o17x5207, o17x5140, o17x5119, o17x5121, o17x4701, o17x5183, o17x5173, o17x4925, o17x5027,
    o17x5191, o17x5221] q17x8f4Part0016 q17x8f4Part0037 q17x8f4Part0058 q17x8f4Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0081 : Tree := (.leaf [o17x5153, o17x4675, o17x5167])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0082 : Tree := (.leaf [o17x5153,o17x5167,o17x5188])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0083 : Tree := (.leaf [o17x4831,o17x4675])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0084 : Tree := (.leaf [o17x4994,o17x5188])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0085 : Tree := (.split [o17x5082, o17x4687, o17x5105,
    o17x4699, o17x5169, o17x5085, o17x4775, o17x4681] q17x8f4Part0081 q17x8f4Part0082
    q17x8f4Part0083 q17x8f4Part0084)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0086 : Tree := (.leaf [o17x5105])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0087 : Tree := (.leaf [o17x5085,o17x4762])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0088 : Tree := (.leaf [o17x5105])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0089 : Tree := (.leaf [o17x4762])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0090 : Tree := (.split [o17x5153, o17x4748, o17x5197,
    o17x5169, o17x5195, o17x4738, o17x4986, o17x5175,
   o17x5188] q17x8f4Part0086 q17x8f4Part0087 q17x8f4Part0088 q17x8f4Part0089)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0091 : Tree := (.leaf [o17x5085, o17x4675, o17x4995])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0092 : Tree := (.leaf [o17x4748,o17x4699])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0093 : Tree := (.leaf [o17x5085,o17x4675])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0094 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0095 : Tree := (.split [o17x5082, o17x4704, o17x4687,
    o17x5105, o17x5197, o17x5169, o17x4994, o17x4986,
   o17x5138] q17x8f4Part0091 q17x8f4Part0092 q17x8f4Part0093 q17x8f4Part0094)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0096 : Tree := (.leaf [o17x5188, o17x4681])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0097 : Tree := (.leaf [o17x4738,o17x5188])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0098 : Tree := (.leaf [o17x4704])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0099 : Tree := (.leaf [o17x5188,o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0100 : Tree := (.split [o17x4748, o17x4687, o17x5105,
    o17x5197, o17x4699, o17x5169, o17x5195, o17x4994,
   o17x4986] q17x8f4Part0096 q17x8f4Part0097 q17x8f4Part0098 q17x8f4Part0099)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0101 : Tree := (.split [o17x4756, o17x4737, o17x4729,
    o17x4820, o17x4938, o17x4708, o17x4702,
   o17x5108, o17x5136, o17x5160, o17x5427, o17x4669, o17x5146, o17x5112, o17x5450, o17x4676,
   o17x5170, o17x4742, o17x4769, o17x4743, o17x5207, o17x4678, o17x4694, o17x5120, o17x4917,
   o17x5149, o17x5191, o17x4754, o17x5184, o17x5453, o17x5179, o17x5189, o17x5099, o17x5037]
    q17x8f4Part0085 q17x8f4Part0090 q17x8f4Part0095 q17x8f4Part0100)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0102 : Tree := (.leaf [o17x4820,
   o17x5175])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0103 : Tree := (.leaf [o17x5039])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0104 : Tree := (.leaf [o17x4820,o17x5039])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0105 : Tree := (.leaf [o17x5352])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0106 : Tree := (.split [o17x5153, o17x5169, o17x4938,
    o17x4783, o17x4738, o17x4762, o17x5179] q17x8f4Part0102 q17x8f4Part0103 q17x8f4Part0104
    q17x8f4Part0105)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0107 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0108 : Tree := (.leaf [o17x5153, o17x5355])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0109 : Tree := (.leaf [o17x5153])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0110 : Tree := (.leaf [o17x5355,o17x4916])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0111 : Tree := (.leaf [o17x4764,o17x5355])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0112 : Tree := (.split [o17x5352, o17x5294, o17x4990,
    o17x5456, o17x4783, o17x5420, o17x5450, o17x5013,
   o17x5315, o17x5179, o17x5041] q17x8f4Part0108 q17x8f4Part0109 q17x8f4Part0110
    q17x8f4Part0111)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0113 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0114 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0115 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0116 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0117 : Tree := (.split [o17x5236, o17x4989, o17x5316,
    o17x4783, o17x5420, o17x5013, o17x5315, o17x5179,
   o17x5041] q17x8f4Part0113 q17x8f4Part0114 q17x8f4Part0115 q17x8f4Part0116)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0118 : Tree := (.split [o17x4737, o17x4748, o17x4729,
    o17x5197, o17x4699, o17x5211, o17x4708, o17x5195,
   o17x4750, o17x5160, o17x4767, o17x5206, o17x4669, o17x5146, o17x4714, o17x4994, o17x5454,
   o17x5170, o17x4986, o17x4742, o17x4769, o17x5038, o17x4743, o17x5207, o17x4694, o17x5120,
   o17x5031, o17x5455, o17x5188, o17x5191, o17x4754, o17x5184, o17x5099, o17x4777] q17x8f4Part0106
    q17x8f4Part0107 q17x8f4Part0112 q17x8f4Part0117)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0119 : Tree := (.leaf [o17x5082, o17x4686, o17x4708,
    o17x4831, o17x4675])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0120 : Tree := (.leaf [o17x4708,o17x5427])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0121 : Tree := (.leaf
    [o17x5082,o17x4686,o17x4831,o17x4675,o17x4795])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0122 : Tree := (.leaf [o17x4708,o17x5427])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0123 : Tree := (.split [o17x4737, o17x4704, o17x4687,
    o17x4729, o17x4938, o17x5108, o17x5160, o17x5112,
   o17x4676, o17x4678, o17x4694, o17x5120, o17x5040, o17x4754, o17x5179, o17x5221, o17x5037]
    q17x8f4Part0119 q17x8f4Part0120 q17x8f4Part0121 q17x8f4Part0122)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0124 : Tree := (.leaf [o17x4704, o17x4687, o17x5040,
    o17x5179])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0125 : Tree := (.leaf [o17x4748,o17x5352,o17x5038,o17x5179])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0126 : Tree := (.leaf [o17x4704,o17x4687,o17x5040])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0127 : Tree := (.leaf [o17x4764,o17x5351])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0128 : Tree := (.split [o17x4737, o17x4729, o17x5294,
    o17x4938, o17x4708, o17x4750, o17x5456, o17x5427,
   o17x5112, o17x4676, o17x4741, o17x4769, o17x4743, o17x4678, o17x5458, o17x5120, o17x4754,
   o17x5184, o17x5315, o17x5041, o17x5037] q17x8f4Part0124 q17x8f4Part0125 q17x8f4Part0126
    q17x8f4Part0127)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0129 : Tree := (.leaf [o17x4675, o17x4676,
   o17x4769])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0130 : Tree := (.leaf [o17x4708,o17x5160,o17x4676])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0131 : Tree := (.leaf [o17x4675])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0132 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0133 : Tree := (.split [o17x5236, o17x4803, o17x5351,
    o17x5112, o17x5117, o17x4975] q17x8f4Part0129 q17x8f4Part0130 q17x8f4Part0131
    q17x8f4Part0132)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0134 : Tree := (.leaf [o17x5112])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0135 : Tree := (.leaf [o17x5112])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0136 : Tree := (.leaf [o17x5150])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0137 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0138 : Tree := (.split
    [o17x4764,o17x4803,o17x4737,o17x4708,o17x5160,o17x4676] q17x8f4Part0134 q17x8f4Part0135
    q17x8f4Part0136 q17x8f4Part0137)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0139 : Tree := (.split [o17x4756, o17x5105, o17x5346,
    o17x5197, o17x4702, o17x5195, o17x5136, o17x4669,
   o17x5146, o17x4994, o17x5450, o17x5454, o17x4986, o17x5207, o17x4916, o17x4917, o17x5137,
   o17x4771, o17x5455, o17x5138, o17x5191, o17x5099, o17x4898, o17x5345, o17x5457, o17x5223]
    q17x8f4Part0123 q17x8f4Part0128 q17x8f4Part0133 q17x8f4Part0138)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0140 : Tree := (.leaf [o17x5206, o17x5179])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0141 : Tree := (.leaf [o17x5206,o17x5188,o17x5179])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0142 : Tree := (.leaf [o17x4898])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0143 : Tree := (.leaf [o17x4927,o17x5206])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0144 : Tree := (.split [o17x4989, o17x4708, o17x5112,
    o17x5191,
   o17x4754] q17x8f4Part0140 q17x8f4Part0141 q17x8f4Part0142 q17x8f4Part0143)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0145 : Tree := (.leaf [o17x5188])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0146 : Tree := (.leaf [o17x5188])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0147 : Tree := (.leaf [o17x5188])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0148 : Tree := (.leaf [o17x5188])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0149 : Tree := (.split
    [o17x4989,o17x4937,o17x4708,o17x4927,o17x5206,o17x5112,o17x5191] q17x8f4Part0145
    q17x8f4Part0146 q17x8f4Part0147 q17x8f4Part0148)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0150 : Tree := (.leaf [o17x4708,o17x5112,o17x5040])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0151 : Tree := (.leaf [o17x4937,o17x4708])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0152 : Tree := (.leaf [o17x5040,o17x5137])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0153 : Tree := (.leaf [o17x5040])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0154 : Tree := (.split
    [o17x5351,o17x4927,o17x5138,o17x5191,o17x5459] q17x8f4Part0150 q17x8f4Part0151
    q17x8f4Part0152 q17x8f4Part0153)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0155 : Tree := (.leaf [o17x4708,o17x5191,o17x5423])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0156 : Tree := (.leaf [o17x5052,o17x5423])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0157 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0158 : Tree := (.leaf [o17x5052])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0159 : Tree := (.split
    [o17x5246,o17x4937,o17x5272,o17x5206,o17x5179] q17x8f4Part0155 q17x8f4Part0156
    q17x8f4Part0157 q17x8f4Part0158)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0160 : Tree := (.split [o17x4764, o17x5355, o17x4737,
    o17x5197, o17x5352, o17x5348, o17x5211, o17x5195,
   o17x4750, o17x5456, o17x5160, o17x5427, o17x4669, o17x4783, o17x5146, o17x4994, o17x4923,
   o17x5404, o17x5450, o17x4676, o17x4986, o17x4769, o17x5455, o17x5184, o17x5013, o17x5315,
   o17x5041, o17x5345, o17x5037, o17x5223] q17x8f4Part0144 q17x8f4Part0149 q17x8f4Part0154
    q17x8f4Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0161 : Tree := (.split [o17x5209, o17x5193, o17x5166,
    o17x5165, o17x4758, o17x5131, o17x4727, o17x4942,
   o17x4809, o17x5154, o17x4999, o17x5010, o17x5194, o17x5107, o17x4929, o17x4922, o17x5227,
   o17x5125, o17x5186, o17x4672, o17x5162, o17x5421, o17x5187, o17x4915, o17x4779, o17x4924,
   o17x4932, o17x5036, o17x5027, o17x5452, o17x5176, o17x4934, o17x4839, o17x4696, o17x5164,
   o17x4725] q17x8f4Part0101 q17x8f4Part0118 q17x8f4Part0139 q17x8f4Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0162 : Tree := (.leaf [o17x5173])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0163 : Tree := (.leaf [o17x5173])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0165 : Tree := (.leaf [o17x5347])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0166 : Tree := (.split [o17x5105, o17x4822, o17x4690,
    o17x4983,
   o17x5229, o17x5230] q17x8f4Part0162 q17x8f4Part0163 q17x8f4Part0164 q17x8f4Part0165)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0167 : Tree := (.leaf [o17x5173])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0168 : Tree := (.leaf [o17x5236,o17x5313])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0169 : Tree := (.leaf [o17x5347])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0170 : Tree := (.leaf [o17x5236,o17x5347])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0171 : Tree := (.split
    [o17x5105,o17x4702,o17x5145,o17x5451,o17x5230,o17x5149] q17x8f4Part0167 q17x8f4Part0168
    q17x8f4Part0169 q17x8f4Part0170)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0172 : Tree := (.leaf [o17x4787,
   o17x4822])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0173 : Tree := (.leaf [o17x4822])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0174 : Tree := (.leaf [o17x4787,o17x4822])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0175 : Tree := (.leaf [o17x4787])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0176 : Tree := (.split [o17x5369, o17x5145, o17x5398,
    o17x4850, o17x4983, o17x5229, o17x5230] q17x8f4Part0172 q17x8f4Part0173 q17x8f4Part0174
    q17x8f4Part0175)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0177 : Tree := (.leaf [o17x5145,o17x5398])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0178 : Tree := (.leaf [o17x5236])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0179 : Tree := (.leaf
    [o17x4787,o17x5266,o17x5145,o17x5398,o17x5229])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0180 : Tree := (.leaf [o17x5236,o17x4787])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0181 : Tree := (.split [o17x5347,o17x4850,o17x5228,o17x5230]
    q17x8f4Part0177 q17x8f4Part0178 q17x8f4Part0179 q17x8f4Part0180)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0182 : Tree := (.split [o17x5082, o17x4786, o17x4804,
    o17x4727, o17x5346, o17x5224,
   o17x4961, o17x4688, o17x5226, o17x4707, o17x4887, o17x4670, o17x4826, o17x4675, o17x5460,
   o17x4701, o17x4984, o17x5372, o17x5138] q17x8f4Part0166 q17x8f4Part0171 q17x8f4Part0176
    q17x8f4Part0181)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0183 : Tree := (.leaf [o17x5230, o17x5149])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0184 : Tree := (.leaf [o17x5347,o17x4776])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0185 : Tree := (.leaf [o17x5347])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0186 : Tree := (.leaf [o17x5347,o17x4776])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0187 : Tree := (.split [o17x5082, o17x4687, o17x4707]
    q17x8f4Part0183 q17x8f4Part0184 q17x8f4Part0185 q17x8f4Part0186)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0188 : Tree := (.leaf [o17x4707])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0189 : Tree := (.leaf [o17x4707])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0190 : Tree := (.leaf [o17x4707])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0192 : Tree := (.split
    [o17x4687,o17x5351,o17x5347,o17x4776,o17x4988] q17x8f4Part0188 q17x8f4Part0189
    q17x8f4Part0190 q17x8f4Part0191)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0193 : Tree := (.leaf [o17x5289])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0194 : Tree := (.leaf [o17x5316])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0195 : Tree := (.leaf [o17x5082,o17x4787,o17x5230])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0196 : Tree := (.leaf [o17x4787,o17x5316,o17x5230])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0197 : Tree := (.split [o17x5347,o17x5224,o17x4707,o17x4950]
    q17x8f4Part0193 q17x8f4Part0194 q17x8f4Part0195 q17x8f4Part0196)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0198 : Tree := (.leaf [o17x4707])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0199 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0200 : Tree := (.leaf [o17x5197,o17x4707])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0201 : Tree := (.leaf [o17x5197,o17x4707])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0202 : Tree := (.split
    [o17x5351,o17x5316,o17x5347,o17x5195,o17x4988] q17x8f4Part0198 q17x8f4Part0199
    q17x8f4Part0200 q17x8f4Part0201)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0203 : Tree := (.split [o17x5236, o17x5105, o17x4727,
    o17x5134, o17x4888, o17x4929, o17x5237, o17x4994,
   o17x5313, o17x5314, o17x5116, o17x5138] q17x8f4Part0187 q17x8f4Part0192 q17x8f4Part0197
    q17x8f4Part0202)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0204 : Tree := (.leaf [o17x4961, o17x5406])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0205 : Tree := (.leaf [o17x5213,o17x4961])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0206 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0207 : Tree := (.leaf [o17x4785])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0208 : Tree := (.split [o17x5082, o17x5346, o17x4810,
   o17x4670, o17x5398, o17x4675, o17x5229] q17x8f4Part0204 q17x8f4Part0205 q17x8f4Part0206
    q17x8f4Part0207)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0209 : Tree := (.leaf [o17x5145])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0210 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0211 : Tree := (.leaf [o17x4810])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0212 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0213 : Tree := (.split [o17x5236,o17x5082,o17x5213,o17x4670]
    q17x8f4Part0209 q17x8f4Part0210 q17x8f4Part0211 q17x8f4Part0212)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0214 : Tree := (.leaf [o17x5401])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0215 : Tree := (.leaf [o17x5346])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0216 : Tree := (.leaf [o17x5233])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0217 : Tree := (.leaf [o17x5346,o17x5386])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0218 : Tree := (.split [o17x4785, o17x5082, o17x5213,
    o17x4810, o17x4670, o17x4813, o17x4675, o17x5229] q17x8f4Part0214 q17x8f4Part0215
    q17x8f4Part0216 q17x8f4Part0217)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0219 : Tree := (.leaf [o17x4810])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0220 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0221 : Tree := (.leaf [o17x4810])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0222 : Tree := (.leaf [o17x4810])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0223 : Tree := (.split [o17x5236,o17x5213,o17x5215,o17x5237]
    q17x8f4Part0219 q17x8f4Part0220 q17x8f4Part0221 q17x8f4Part0222)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0224 : Tree := (.split [o17x4786, o17x4804, o17x5214,
    o17x4787, o17x5347, o17x5224, o17x4688, o17x5226,
   o17x4707, o17x4929, o17x4850, o17x5314, o17x4826, o17x4816, o17x5228, o17x5460, o17x5461,
   o17x4817, o17x5372, o17x5230, o17x5400, o17x5277] q17x8f4Part0208 q17x8f4Part0213
    q17x8f4Part0218 q17x8f4Part0223)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0225 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0226 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0227 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0228 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0229 : Tree := (.split [o17x5316, o17x4994] q17x8f4Part0225
    q17x8f4Part0226 q17x8f4Part0227 q17x8f4Part0228)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0230 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0231 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0232 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0233 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0234 : Tree := (.split [o17x5316,o17x4994] q17x8f4Part0230
    q17x8f4Part0231 q17x8f4Part0232 q17x8f4Part0233)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0235 : Tree := (.leaf [o17x4994])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0236 : Tree := (.leaf [o17x4994])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0237 : Tree := (.leaf [o17x4923])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0238 : Tree := (.leaf [o17x4923])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0239 : Tree := (.split [o17x5316] q17x8f4Part0235
    q17x8f4Part0236 q17x8f4Part0237 q17x8f4Part0238)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0240 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0243 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0244 : Tree := (.split [o17x5246,o17x4923] q17x8f4Part0240
    q17x8f4Part0241 q17x8f4Part0242 q17x8f4Part0243)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0245 : Tree := (.split [o17x5236, o17x4786, o17x5105,
    o17x4787, o17x5197, o17x5347, o17x5224, o17x4707,
   o17x4888, o17x4929, o17x5237, o17x5267, o17x5233, o17x5230] q17x8f4Part0229 q17x8f4Part0234
    q17x8f4Part0239 q17x8f4Part0244)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0246 : Tree := (.split [o17x4803, o17x4756, o17x4818,
    o17x4758, o17x4806, o17x4807, o17x5158, o17x5225,
   o17x4809, o17x4811, o17x4843, o17x4689, o17x5108, o17x5227, o17x4892, o17x5109, o17x5125,
   o17x5186, o17x5111, o17x4996, o17x4812, o17x4943, o17x5115, o17x5404, o17x4815, o17x4986,
   o17x5053, o17x5317, o17x5132, o17x5035, o17x4917, o17x5040, o17x4975, o17x5455, o17x5027,
   o17x5123, o17x5043] q17x8f4Part0182 q17x8f4Part0203 q17x8f4Part0224 q17x8f4Part0245)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0247 : Tree := (.leaf [o17x5197])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0248 : Tree := (.leaf [o17x5197])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0249 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0250 : Tree := (.leaf [o17x5197])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0251 : Tree := (.split [o17x5165, o17x4806,
   o17x4811, o17x4815, o17x5150] q17x8f4Part0247 q17x8f4Part0248 q17x8f4Part0249
    q17x8f4Part0250)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0252 : Tree := (.leaf [o17x4811,o17x5150])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0253 : Tree := (.leaf [o17x4923,o17x4676])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0254 : Tree := (.leaf [o17x4811,o17x5150])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0255 : Tree := (.leaf [o17x4811])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0256 : Tree := (.split [o17x4737,o17x5165,o17x5197]
    q17x8f4Part0252 q17x8f4Part0253 q17x8f4Part0254 q17x8f4Part0255)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0257 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0258 : Tree := (.leaf [o17x5197])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0259 : Tree := (.leaf [o17x5197,o17x4707])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0260 : Tree := (.leaf [o17x5197,o17x4707])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0261 : Tree := (.split
    [o17x4806,o17x4976,o17x4811,o17x4689,o17x4815] q17x8f4Part0257 q17x8f4Part0258
    q17x8f4Part0259 q17x8f4Part0260)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0262 : Tree := (.leaf [o17x4976])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0263 : Tree := (.leaf [o17x5000])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0264 : Tree := (.leaf [o17x5234,o17x4976,o17x4923])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0265 : Tree := (.leaf [o17x4737,o17x5234,o17x4923])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0266 : Tree := (.split [o17x5197,o17x4811,o17x4937,o17x5272]
    q17x8f4Part0262 q17x8f4Part0263 q17x8f4Part0264 q17x8f4Part0265)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0267 : Tree := (.split [o17x4803, o17x4758, o17x5131,
    o17x4942, o17x5270, o17x4929,
   o17x5237, o17x4994, o17x4986, o17x4799, o17x4752, o17x4975] q17x8f4Part0251 q17x8f4Part0256
    q17x8f4Part0261 q17x8f4Part0266)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0268 : Tree := (.leaf [o17x4803, o17x4672])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0269 : Tree := (.leaf [o17x4672])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0270 : Tree := (.leaf [o17x4803,o17x4811])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0271 : Tree := (.leaf [o17x4811])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0272 : Tree := (.split [o17x4758, o17x5107, o17x4760,
    o17x4923, o17x4676, o17x5040] q17x8f4Part0268 q17x8f4Part0269 q17x8f4Part0270
    q17x8f4Part0271)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0273 : Tree := (.leaf [o17x4672])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0274 : Tree := (.leaf [o17x4672])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0275 : Tree := (.leaf [o17x4811])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0276 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0277 : Tree := (.split
    [o17x4758,o17x5240,o17x5160,o17x4923,o17x5409,o17x5052] q17x8f4Part0273 q17x8f4Part0274
    q17x8f4Part0275 q17x8f4Part0276)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0278 : Tree := (.leaf [o17x4803])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0279 : Tree := (.leaf [o17x4760,o17x4870])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0280 : Tree := (.leaf [o17x4803,o17x5234])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0281 : Tree := (.leaf
    [o17x5234,o17x4843,o17x4760,o17x4870,o17x5052])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0282 : Tree := (.split [o17x4811,o17x4923,o17x5288,o17x4935]
    q17x8f4Part0278 q17x8f4Part0279 q17x8f4Part0280 q17x8f4Part0281)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0283 : Tree := (.leaf [o17x5240])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0284 : Tree := (.leaf [o17x5234,o17x5240])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0285 : Tree := (.leaf [o17x5234])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0286 : Tree := (.leaf [o17x5234,o17x5240])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0287 : Tree := (.split
    [o17x4884,o17x4760,o17x4870,o17x4923,o17x5288,o17x5409,o17x5052] q17x8f4Part0283
    q17x8f4Part0284 q17x8f4Part0285 q17x8f4Part0286)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0288 : Tree := (.split [o17x4737, o17x5246, o17x5131,
    o17x5214, o17x5197, o17x4809, o17x4937, o17x5204,
   o17x4920, o17x5154, o17x5273, o17x5155, o17x4994, o17x4986, o17x5278, o17x5176, o17x4755,
   o17x5164, o17x5459] q17x8f4Part0272 q17x8f4Part0277 q17x8f4Part0282 q17x8f4Part0287)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0289 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0290 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0291 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0292 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0293 : Tree := (.split [o17x4976, o17x4994] q17x8f4Part0289
    q17x8f4Part0290 q17x8f4Part0291 q17x8f4Part0292)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0294 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0295 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0296 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0297 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0298 : Tree := (.split [o17x4976,o17x4994] q17x8f4Part0294
    q17x8f4Part0295 q17x8f4Part0296 q17x8f4Part0297)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0299 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0300 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0301 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0302 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0303 : Tree := (.split [o17x4786,o17x5230] q17x8f4Part0299
    q17x8f4Part0300 q17x8f4Part0301 q17x8f4Part0302)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0304 : Tree := (.leaf [o17x5466])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0305 : Tree := (.leaf [o17x5466])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0306 : Tree := (.leaf [o17x5230])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0307 : Tree := (.leaf [o17x5466])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0308 : Tree := (.split [o17x4913] q17x8f4Part0304
    q17x8f4Part0305 q17x8f4Part0306 q17x8f4Part0307)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0309 : Tree := (.split [o17x4803, o17x5246, o17x4758,
    o17x5234, o17x5197, o17x4811, o17x4707, o17x4937,
   o17x5270, o17x4929, o17x5237, o17x5349, o17x4923, o17x5329] q17x8f4Part0293 q17x8f4Part0298
    q17x8f4Part0303 q17x8f4Part0308)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0310 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0311 : Tree := (.leaf [o17x4760])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0312 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0313 : Tree := (.leaf [o17x5282])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0314 : Tree := (.split [o17x4803, o17x4737, o17x4832,
   o17x5155] q17x8f4Part0310 q17x8f4Part0311 q17x8f4Part0312 q17x8f4Part0313)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0315 : Tree := (.leaf [o17x4832,
   o17x5204])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0316 : Tree := (.leaf [o17x5204,o17x4905])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0317 : Tree := (.leaf [o17x5231])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0318 : Tree := (.leaf [o17x5231])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0319 : Tree := (.split [o17x4737, o17x5282, o17x4809,
    o17x5155, o17x4870, o17x5176, o17x5052] q17x8f4Part0315 q17x8f4Part0316 q17x8f4Part0317
    q17x8f4Part0318)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0320 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0321 : Tree := (.leaf [o17x5282])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0322 : Tree := (.leaf [o17x5282])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0323 : Tree := (.leaf [o17x5282])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0324 : Tree := (.split [o17x4803,o17x4832,o17x4913,o17x4929]
    q17x8f4Part0320 q17x8f4Part0321 q17x8f4Part0322 q17x8f4Part0323)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0325 : Tree := (.leaf [o17x4809])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0326 : Tree := (.leaf [o17x4751])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0327 : Tree := (.leaf [o17x4809,o17x4997])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0328 : Tree := (.leaf [o17x5329])
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0329 : Tree := (.split [o17x4737, o17x5231, o17x4832,
    o17x5282, o17x5155, o17x5285, o17x5244, o17x5176,
   o17x5052] q17x8f4Part0325 q17x8f4Part0326 q17x8f4Part0327 q17x8f4Part0328)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0330 : Tree := (.split [o17x5246, o17x4804, o17x5214,
    o17x5234, o17x5197, o17x4811, o17x4937, o17x4920,
   o17x5154, o17x5237, o17x5466, o17x4923, o17x5018, o17x4852, o17x5308, o17x5288, o17x5278,
   o17x4975, o17x5350, o17x4935, o17x4755, o17x5459] q17x8f4Part0314 q17x8f4Part0319
    q17x8f4Part0324 q17x8f4Part0329)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0331 : Tree := (.split [o17x5236, o17x5355, o17x5166,
    o17x5105, o17x5351, o17x5346, o17x5347, o17x5257,
   o17x4720, o17x5348, o17x5294, o17x4749, o17x4938, o17x5195, o17x4750, o17x4939, o17x5266,
   o17x5111, o17x4726, o17x4996, o17x5314, o17x5450, o17x5451, o17x5462, o17x5045, o17x4988,
   o17x5187, o17x5046, o17x5202, o17x5205, o17x4784, o17x5463, o17x5138, o17x5212, o17x5464,
   o17x4898, o17x5465] q17x8f4Part0267 q17x8f4Part0288 q17x8f4Part0309 q17x8f4Part0330)
/-- Generated certificate helper. -/
noncomputable def q17x8f4Part0332 : Tree := (.split [] q17x8f4Part0080 q17x8f4Part0161
    q17x8f4Part0246 q17x8f4Part0331)

/-- Generated certificate tree. -/
noncomputable def q17x8f4 : Tree := q17x8f4Part0332
theorem okq17x8f4 : (covered 17 dirs17 (4, 0, 4) (0, 0, 1) (1, 1, 0) q17x8f4 |||
  (sunMask% [
      "22000000408z27/18008000001z48/2z37/4z76/4z17/8000000002z122/4z150/2z71/8z33/10",
      "330001240000000004z19/e12000484z11/2z134/2z58/a8000000d0a1400214000028z234/4z5",
      "81/8z436/1z490/404z10/21z44/1z93/4z12/2z129/8000000000601z12/4z88/1z154/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
