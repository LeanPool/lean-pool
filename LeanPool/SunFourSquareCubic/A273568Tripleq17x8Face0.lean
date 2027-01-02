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


/-- Subdivision tree `q17x8f0` for the tripleq17x8face0 case. -/
noncomputable def q17x8f0Part0000 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0001 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0002 : Tree := (.leaf
    [o17x5127,o17x5128,o17x4702,o17x5129,o17x5130])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0003 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0004 : Tree := (.leaf
    [o17x5131,o17x4719,o17x4702,o17x5132,o17x5133])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0005 : Tree := (.split [o17x4698, o17x4895, o17x4699,
    o17x4792, o17x5125, o17x4726, o17x5126, o17x4713] q17x8f0Part0001 q17x8f0Part0002
    q17x8f0Part0003 q17x8f0Part0004)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0006 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0007 : Tree := (.leaf [o17x5139,
   o17x5140])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0008 : Tree := (.leaf [o17x4698])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0009 : Tree := (.leaf [o17x4698])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0010 : Tree := (.leaf [o17x5141,o17x5139,o17x5140])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0011 : Tree := (.split [o17x4704, o17x5134, o17x4719,
    o17x4702, o17x5135, o17x4939, o17x4792, o17x5136,
   o17x5125, o17x4726, o17x4779, o17x5132, o17x5126, o17x5137, o17x5138] q17x8f0Part0007
    q17x8f0Part0008 q17x8f0Part0009 q17x8f0Part0010)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0012 : Tree := (.split [o17x5102, o17x5103, o17x4687,
    o17x5104,
    o17x5105, o17x5106, o17x4688, o17x4708, o17x5107, o17x4831, o17x4689, o17x5108, o17x5109,
    o17x5110, o17x5111, o17x4690, o17x4691, o17x4958, o17x5112, o17x5113, o17x5114, o17x5115,
    o17x4944, o17x5116, o17x5117, o17x5118, o17x4730, o17x4692, o17x4693, o17x4694, o17x5119,
    o17x5120, o17x5121, o17x5122, o17x5123, o17x5124, o17x4696, o17x4725] q17x8f0Part0000
    q17x8f0Part0005 q17x8f0Part0006 q17x8f0Part0011)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0013 : Tree := (.leaf [o17x4715, o17x5105])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0014 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0015 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0016 : Tree := (.leaf [o17x5105,o17x4725])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0017 : Tree := (.split [o17x4895, o17x5103, o17x5106,
    o17x4961, o17x5128, o17x5151, o17x5125, o17x4958, o17x4714,
   o17x5113, o17x4943, o17x4692, o17x5121, o17x5122, o17x5133] q17x8f0Part0013 q17x8f0Part0014
    q17x8f0Part0015 q17x8f0Part0016)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0018 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0019 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0020 : Tree := (.leaf [o17x5158,
   o17x5151, o17x4996, o17x4812, o17x4730])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0021 : Tree := (.leaf [o17x4717,o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0022 : Tree := (.leaf [o17x4715,o17x4717])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0023 : Tree := (.leaf [o17x5158,o17x5160,o17x4996,o17x4812])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0024 : Tree := (.split [o17x5153, o17x5128, o17x5154,
    o17x5155, o17x5111, o17x4738, o17x4714, o17x5113,
   o17x4692, o17x5156, o17x5056, o17x5157, o17x5122, o17x4725, o17x4736] q17x8f0Part0020
    q17x8f0Part0021 q17x8f0Part0022 q17x8f0Part0023)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0025 : Tree := (.split [o17x5142, o17x5127, o17x5102,
    o17x4688, o17x4699, o17x4708, o17x5107, o17x4702,
   o17x5143, o17x5144, o17x5145, o17x5146, o17x4709, o17x4711, o17x5120, o17x5126, o17x4712,
   o17x4713, o17x5147, o17x5148, o17x5149, o17x5150, o17x4777, o17x4724, o17x4746] q17x8f0Part0017
    q17x8f0Part0018 q17x8f0Part0019 q17x8f0Part0024)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0026 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0027 : Tree := (.leaf [o17x5166, o17x4707,
   o17x5139])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0028 : Tree := (.leaf [o17x5127,o17x5166])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0029 : Tree := (.leaf [o17x5030,o17x5118,o17x5138])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0030 : Tree := (.leaf [o17x5166,o17x5139,o17x5146])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0031 : Tree := (.split [o17x5103, o17x5165, o17x5105,
    o17x5131, o17x5106, o17x4831, o17x4689, o17x5141,
   o17x5136, o17x4726, o17x4730, o17x4779, o17x5119, o17x5027] q17x8f0Part0027 q17x8f0Part0028
    q17x8f0Part0029 q17x8f0Part0030)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0032 : Tree := (.leaf [o17x5105, o17x5160, o17x4726,
   o17x4730, o17x5029, o17x5027, o17x5123])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0033 : Tree := (.leaf
    [o17x5160,o17x4996,o17x5146,o17x5167,o17x5027])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0034 : Tree := (.leaf
    [o17x5103,o17x5105,o17x5160,o17x4726,o17x5167,o17x4730,o17x5029])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0035 : Tree := (.leaf
    [o17x5105,o17x5160,o17x4726,o17x4996,o17x5167,o17x5029,o17x5027])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0036 : Tree := (.split [o17x5127, o17x5166, o17x5154,
    o17x4709, o17x4746] q17x8f0Part0032 q17x8f0Part0033 q17x8f0Part0034 q17x8f0Part0035)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0037 : Tree := (.leaf [o17x5165, o17x5131, o17x5110,
    o17x5119])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0038 : Tree := (.leaf [o17x5146,o17x5168])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0039 : Tree := (.leaf [o17x5110,o17x5119])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0040 : Tree := (.leaf [o17x5165,o17x5119,o17x5027])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0041 : Tree := (.split [o17x5127, o17x5103, o17x5105,
    o17x5106, o17x4726, o17x5118, o17x5029, o17x4713] q17x8f0Part0037 q17x8f0Part0038
    q17x8f0Part0039 q17x8f0Part0040)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0042 : Tree := (.leaf [o17x5127, o17x5166, o17x5103,
    o17x5105, o17x5131, o17x4727, o17x5160, o17x4726,
   o17x5146, o17x4730, o17x5029, o17x5027])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0043 : Tree := (.split [o17x4698, o17x5102, o17x4687,
    o17x5104, o17x5158, o17x4688, o17x5128, o17x4699,
   o17x4708, o17x5107, o17x4702, o17x5109, o17x5125, o17x5155, o17x5111, o17x4690, o17x5161,
   o17x4714, o17x5113, o17x5114, o17x5162, o17x4692, o17x5129, o17x5120, o17x5121, o17x5126,
   o17x5157, o17x5122, o17x5148, o17x5149, o17x5133, o17x4777, o17x5163, o17x5164, o17x4725]
    q17x8f0Part0031 q17x8f0Part0036 q17x8f0Part0041 q17x8f0Part0042)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0044 : Tree := (.split [o17x4665, o17x5082, o17x5083,
    o17x5084, o17x4667, o17x4668, o17x5085,
    o17x5086, o17x4775, o17x5087, o17x5088, o17x4670, o17x4671, o17x4672, o17x4959, o17x4673,
    o17x5089, o17x5090, o17x4675, o17x4676, o17x4678, o17x4679, o17x4680, o17x5091, o17x5092,
    o17x5093, o17x5094, o17x5095, o17x4681, o17x4682, o17x5096, o17x5097, o17x5098, o17x5099,
    o17x5100, o17x5101, o17x4970, o17x4685] q17x8f0Part0012 q17x8f0Part0025 q17x8f0Part0026
    q17x8f0Part0043)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0045 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0046 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0047 : Tree := (.leaf [o17x4756, o17x4757, o17x5185,
    o17x4758, o17x5131,
   o17x4727, o17x5186, o17x4775, o17x4690, o17x5187, o17x5188, o17x5189])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0048 : Tree := (.leaf [o17x4687, o17x5187, o17x5191])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0049 : Tree := (.leaf [o17x4783,o17x4934])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0050 : Tree := (.leaf [o17x4775,o17x5192])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0051 : Tree := (.leaf [o17x4687,o17x4727,o17x4783,o17x4934])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0052 : Tree := (.split [o17x4757, o17x5185, o17x4758,
    o17x4759, o17x5186, o17x5190, o17x5188, o17x5189] q17x8f0Part0048 q17x8f0Part0049
    q17x8f0Part0050 q17x8f0Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0053 : Tree := (.leaf [o17x4758, o17x5186, o17x4775,
   o17x5111, o17x4690, o17x5187, o17x5148, o17x5189])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0054 : Tree := (.leaf
    [o17x4757,o17x4758,o17x5186,o17x4690,o17x5148,o17x5188,o17x5189])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0055 : Tree := (.leaf
    [o17x4775,o17x5111,o17x4690,o17x5187,o17x5148])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0056 : Tree := (.leaf
    [o17x4758,o17x5186,o17x4690,o17x5045,o17x5187,o17x5188,o17x5189])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0057 : Tree := (.split [o17x4756, o17x5185, o17x4688,
    o17x5092, o17x5093] q17x8f0Part0053 q17x8f0Part0054 q17x8f0Part0055 q17x8f0Part0056)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0058 : Tree := (.leaf [o17x4756, o17x5010,
   o17x4775])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0059 : Tree := (.leaf [o17x4986,o17x5196,o17x4762])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0060 : Tree := (.leaf [o17x4756,o17x5185])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0061 : Tree := (.leaf [o17x4756,o17x5197,o17x5010])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0062 : Tree := (.split [o17x5193, o17x4687, o17x4758,
    o17x4727, o17x4759, o17x4820, o17x4999, o17x5194,
   o17x5195, o17x5186, o17x5187, o17x5188, o17x5191, o17x4934] q17x8f0Part0058 q17x8f0Part0059
    q17x8f0Part0060 q17x8f0Part0061)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0063 : Tree := (.split [o17x5142, o17x4748, o17x4729,
    o17x5165, o17x5084,
   o17x4720, o17x4668, o17x5154, o17x4749, o17x4938, o17x5085, o17x5107, o17x4702, o17x5160,
   o17x4767, o17x5088, o17x4670, o17x4996, o17x4671, o17x4676, o17x4769, o17x5167, o17x5180,
   o17x5181, o17x5121, o17x5126, o17x5182, o17x5183, o17x4770, o17x4932, o17x4782, o17x4754,
   o17x5184, o17x5164, o17x4725] q17x8f0Part0047 q17x8f0Part0052 q17x8f0Part0057
    q17x8f0Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0064 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0065 : Tree := (.leaf [o17x4720, o17x5111, o17x4690,
   o17x5113])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0066 : Tree := (.leaf [o17x5201,o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0067 : Tree := (.leaf [o17x4717,o17x5159])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0068 : Tree := (.leaf
    [o17x4778,o17x4720,o17x5111,o17x5202,o17x5188])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0069 : Tree := (.split [o17x4665,
   o17x4688, o17x4668, o17x5087, o17x5088, o17x4670, o17x4996, o17x4671, o17x4769, o17x5091,
   o17x5121, o17x4770, o17x5184, o17x4722, o17x5200] q17x8f0Part0065 q17x8f0Part0066
    q17x8f0Part0067 q17x8f0Part0068)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0070 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0071 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0072 : Tree := (.leaf [o17x4758,
   o17x5121])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0073 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0074 : Tree := (.leaf [o17x4697])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0075 : Tree := (.leaf [o17x5201,o17x4758])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0076 : Tree := (.split [o17x4757, o17x5203, o17x4778,
    o17x4759, o17x5204, o17x4668, o17x4938, o17x4767,
   o17x5088, o17x4769, o17x5180, o17x4770, o17x5205, o17x5184, o17x4725] q17x8f0Part0072
    q17x8f0Part0073 q17x8f0Part0074 q17x8f0Part0075)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0077 : Tree := (.split [o17x5142, o17x4748, o17x5185,
    o17x5084, o17x5154, o17x5085, o17x5107, o17x4702,
   o17x4760, o17x4775, o17x4723, o17x4734, o17x5198, o17x5190, o17x5199, o17x4676, o17x4776,
   o17x5167, o17x5181, o17x5126, o17x5092, o17x5093, o17x4754, o17x4724] q17x8f0Part0069
    q17x8f0Part0070 q17x8f0Part0071 q17x8f0Part0076)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0078 : Tree := (.leaf [o17x4820, o17x5010, o17x4839])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0079 : Tree := (.leaf [o17x5142])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0080 : Tree := (.leaf [o17x5142])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0081 : Tree := (.leaf [o17x5010,o17x4839])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0082 : Tree := (.split [o17x5209, o17x4942, o17x5210,
    o17x5211, o17x4999,
   o17x4938, o17x5107, o17x4922, o17x5186, o17x4994, o17x4986, o17x5191, o17x5212, o17x5164]
    q17x8f0Part0078 q17x8f0Part0079 q17x8f0Part0080 q17x8f0Part0081)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0083 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0084 : Tree := (.leaf [o17x4727, o17x4668, o17x5107,
    o17x5180, o17x5212])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0085 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0086 : Tree := (.leaf
    [o17x5185,o17x4668,o17x5107,o17x5198,o17x5079])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0087 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0088 : Tree := (.split [o17x5142, o17x5203, o17x5084,
    o17x5211, o17x4938, o17x5186, o17x5190, o17x5164] q17x8f0Part0084 q17x8f0Part0085
    q17x8f0Part0086 q17x8f0Part0087)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0089 : Tree := (.leaf [o17x5152])
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0090 : Tree := (.split [o17x4748, o17x5193, o17x4729,
    o17x5165, o17x4758, o17x4759, o17x5154, o17x4749,
   o17x5085, o17x5194, o17x4702, o17x5195, o17x4750, o17x5160, o17x4767, o17x5206, o17x4669,
   o17x4783, o17x4996, o17x4769, o17x5045, o17x4761, o17x5207, o17x5121, o17x4770, o17x4932,
   o17x4784, o17x5208, o17x5036, o17x4752, o17x5188, o17x4762, o17x4934, o17x4754, o17x5184,
   o17x5097, o17x5099, o17x4725] q17x8f0Part0082 q17x8f0Part0083 q17x8f0Part0088
    q17x8f0Part0089)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0091 : Tree := (.split [o17x5153, o17x4737, o17x5128,
    o17x5070, o17x4699, o17x5169, o17x4708, o17x5002,
   o17x5155, o17x4738, o17x5146, o17x4714, o17x4709, o17x4739, o17x5090, o17x5170, o17x4742,
   o17x4995, o17x4743, o17x4744, o17x4745, o17x4693, o17x4694, o17x5171, o17x5172, o17x5031,
   o17x5173, o17x5157, o17x5174, o17x5175, o17x5149, o17x5176, o17x4682, o17x5177, o17x5178,
   o17x5179, o17x4746, o17x4736] q17x8f0Part0063 q17x8f0Part0064 q17x8f0Part0077
    q17x8f0Part0090)
/-- Generated certificate helper. -/
noncomputable def q17x8f0Part0092 : Tree := (.split [] q17x8f0Part0044 q17x8f0Part0045
    q17x8f0Part0046 q17x8f0Part0091)

/-- Generated certificate tree. -/
noncomputable def q17x8f0 : Tree := q17x8f0Part0092
theorem okq17x8f0 : (covered 17 dirs17 (4, 0, 4) (1, 0, 0) (0, 1, 1) q17x8f0 |||
  (sunMask% [
      "2z91/1z38/8010000000002z235/1z57/304z12/10402z87/52z19/900002z95/2410000000082",
      "00000008z28/8000000001z28/4z17/2z165/201800cz17/4z20/13c0001e0000021z14/404z10",
      "5/4z185/8z28/4z479/88z47/8z50/2z172/4z644/2z138/2z166/2008z14/8z198/8z41/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
