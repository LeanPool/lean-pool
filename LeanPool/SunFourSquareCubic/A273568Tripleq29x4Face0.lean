/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x4 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x4f0` for the tripleq29x4face0 case. -/
noncomputable def q29x4f0Part0000 : Tree := (.leaf [o29x5072, o29x5073, o29x5074,
    o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0001 : Tree := (.leaf
    [o29x5073,o29x5076,o29x5077,o29x5078,o29x5074,o29x5079])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0002 : Tree := (.leaf [o29x5074,o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0003 : Tree := (.leaf [o29x5080,o29x5078])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0004 : Tree := (.split [o29x5052,
    o29x5053, o29x5054, o29x5055, o29x5056, o29x5057, o29x5058, o29x5059, o29x5060, o29x5061,
    o29x5062, o29x5063, o29x5064, o29x5065, o29x5066, o29x5067, o29x5068, o29x5069, o29x5070,
    o29x5071] q29x4f0Part0000 q29x4f0Part0001 q29x4f0Part0002 q29x4f0Part0003)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0005 : Tree := (.leaf [o29x5056, o29x5060, o29x5061,
    o29x5087, o29x5074, o29x5069])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0006 : Tree := (.leaf
    [o29x5088,o29x5056,o29x5087,o29x5074,o29x5069])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0007 : Tree := (.leaf
    [o29x5088,o29x5056,o29x5061,o29x5087,o29x5074])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0008 : Tree := (.leaf [o29x5076,o29x5089,o29x5060,o29x5069])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0009 : Tree := (.split [o29x5073, o29x5052, o29x5054,
    o29x5081, o29x5077, o29x5082, o29x5057, o29x5058,
   o29x5083, o29x5084, o29x5062, o29x5085, o29x5063, o29x5065, o29x5066, o29x5086, o29x5067,
   o29x5079, o29x5070] q29x4f0Part0005 q29x4f0Part0006 q29x4f0Part0007 q29x4f0Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0010 : Tree := (.leaf [o29x5054, o29x5055, o29x5057,
    o29x5059, o29x5060])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0011 : Tree := (.leaf
    [o29x5088,o29x5091,o29x5057,o29x5085,o29x5078])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0012 : Tree := (.leaf [o29x5092,o29x5093,o29x5094])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0013 : Tree := (.leaf
    [o29x5073,o29x5054,o29x5057,o29x5058,o29x5060])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0014 : Tree := (.split [o29x5052, o29x5053, o29x5081,
    o29x5077, o29x5056, o29x5061, o29x5063, o29x5065,
   o29x5090, o29x5087, o29x5066, o29x5074, o29x5067, o29x5075, o29x5069, o29x5079] q29x4f0Part0010
    q29x4f0Part0011 q29x4f0Part0012 q29x4f0Part0013)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0015 : Tree := (.leaf [o29x5096, o29x5061])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0016 : Tree := (.leaf [o29x5096,o29x5097,o29x5067])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0017 : Tree := (.leaf [o29x5056,o29x5067,o29x5079])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0018 : Tree := (.leaf [o29x5096,o29x5098])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0019 : Tree := (.split [o29x5080, o29x5076, o29x5054,
    o29x5095, o29x5089, o29x5057, o29x5060, o29x5064,
   o29x5078, o29x5069, o29x5071] q29x4f0Part0015 q29x4f0Part0016 q29x4f0Part0017
    q29x4f0Part0018)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0020 : Tree := (.split [o29x5005, o29x5006, o29x5007,
    o29x5008,
    o29x5009, o29x5010, o29x5011, o29x5012, o29x5013, o29x5014, o29x5015, o29x5016, o29x5017,
    o29x5018, o29x5019, o29x5020, o29x5021, o29x5022, o29x5023, o29x5024, o29x5025, o29x5026,
    o29x5027, o29x5028, o29x5029, o29x5030, o29x5031, o29x5032, o29x5033, o29x5034, o29x5035,
    o29x5036, o29x5037, o29x5038, o29x5039, o29x5040, o29x5041, o29x5042, o29x5043, o29x5044,
    o29x5045, o29x5046, o29x5047, o29x5048, o29x5049, o29x5050, o29x5051] q29x4f0Part0004
    q29x4f0Part0009 q29x4f0Part0014 q29x4f0Part0019)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0021 : Tree := (.leaf [o29x5009, o29x5144, o29x5015,
    o29x5016, o29x5019, o29x5024, o29x5025,
   o29x5145, o29x5032, o29x5146, o29x5058, o29x5062, o29x5045, o29x5087, o29x5066, o29x5047,
   o29x5074, o29x5069])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0022 : Tree := (.leaf [o29x5147, o29x5093, o29x5148,
    o29x5149, o29x5150, o29x5024, o29x5151, o29x5152,
   o29x5153, o29x5154, o29x5056, o29x5155, o29x5156, o29x5157, o29x5087, o29x5047, o29x5158])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0023 : Tree := (.leaf [o29x5144, o29x5015, o29x5093,
    o29x5016, o29x5150, o29x5025, o29x5145, o29x5032,
   o29x5056, o29x5155, o29x5146, o29x5156, o29x5157, o29x5045, o29x5087, o29x5066, o29x5159,
   o29x5074])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0024 : Tree := (.leaf [o29x5009, o29x5147, o29x5016,
    o29x5019, o29x5024, o29x5145, o29x5151, o29x5032,
   o29x5152, o29x5089, o29x5146, o29x5058, o29x5062, o29x5160, o29x5045, o29x5047, o29x5069])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0025 : Tree := (.split [o29x5006, o29x5008,
   o29x5136, o29x5013, o29x5137, o29x5021, o29x5138, o29x5030, o29x5081, o29x5139, o29x5057,
   o29x5140, o29x5036, o29x5141, o29x5041, o29x5142, o29x5046, o29x5050, o29x5143, o29x5070,
   o29x5051] q29x4f0Part0021 q29x4f0Part0022 q29x4f0Part0023 q29x4f0Part0024)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0026 : Tree := (.leaf [o29x5008,
   o29x5136, o29x5021, o29x5138, o29x5025, o29x5030, o29x5154, o29x5139, o29x5140, o29x5141,
   o29x5157, o29x5169, o29x5050])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0027 : Tree := (.leaf [o29x5170, o29x5171, o29x5172,
    o29x5173, o29x5154, o29x5174, o29x5175, o29x5176,
   o29x5157, o29x5169, o29x5177])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0028 : Tree := (.leaf [o29x5008, o29x5171, o29x5178,
    o29x5138, o29x5025, o29x5030, o29x5173, o29x5139,
   o29x5175, o29x5140, o29x5036, o29x5157, o29x5177])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0029 : Tree := (.leaf [o29x5008, o29x5136, o29x5179,
    o29x5021, o29x5138, o29x5172, o29x5180, o29x5173,
   o29x5154, o29x5139, o29x5181, o29x5175, o29x5169])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0030 : Tree := (.split [o29x5006, o29x5161, o29x5147,
    o29x5162, o29x5093, o29x5148, o29x5149, o29x5163,
   o29x5151, o29x5164, o29x5152, o29x5153, o29x5056, o29x5155, o29x5057, o29x5165, o29x5041,
   o29x5156, o29x5166, o29x5167, o29x5168, o29x5159, o29x5158, o29x5070] q29x4f0Part0026
    q29x4f0Part0027 q29x4f0Part0028 q29x4f0Part0029)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0031 : Tree := (.leaf [o29x5162, o29x5142, o29x5046,
   o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0032 : Tree := (.leaf
    [o29x5161,o29x5162,o29x5171,o29x5184,o29x5168])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0033 : Tree := (.leaf
    [o29x5161,o29x5171,o29x5017,o29x5185,o29x5184,o29x5177,o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0034 : Tree := (.leaf
    [o29x5161,o29x5147,o29x5162,o29x5148,o29x5021,o29x5057,o29x5143,o29x5070])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0035 : Tree := (.split [o29x5006, o29x5008, o29x5013,
    o29x5137, o29x5015, o29x5093, o29x5178, o29x5150,
   o29x5138, o29x5025, o29x5151, o29x5030, o29x5152, o29x5081, o29x5139, o29x5155, o29x5140,
   o29x5036, o29x5182, o29x5141, o29x5041, o29x5156, o29x5157, o29x5087, o29x5066, o29x5159,
   o29x5074, o29x5050, o29x5158, o29x5183, o29x5051] q29x4f0Part0031 q29x4f0Part0032
    q29x4f0Part0033 q29x4f0Part0034)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0036 : Tree := (.leaf [o29x5006, o29x5009, o29x5181,
    o29x5140,
   o29x5146, o29x5141, o29x5041, o29x5160])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0037 : Tree := (.leaf [o29x5191, o29x5009, o29x5149,
    o29x5179, o29x5173, o29x5181, o29x5056, o29x5155,
   o29x5175, o29x5041, o29x5192, o29x5156, o29x5166, o29x5168])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0038 : Tree := (.leaf
    [o29x5006,o29x5149,o29x5056,o29x5155,o29x5140,o29x5141,o29x5156,o29x5158])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0039 : Tree := (.leaf
    [o29x5009,o29x5179,o29x5193,o29x5181,o29x5141,o29x5194])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0040 : Tree := (.split [o29x5008, o29x5136, o29x5161,
    o29x5186, o29x5147, o29x5019, o29x5187, o29x5021,
   o29x5138, o29x5024, o29x5026, o29x5180, o29x5151, o29x5030, o29x5164, o29x5152, o29x5089,
   o29x5153, o29x5154, o29x5139, o29x5057, o29x5165, o29x5142, o29x5188, o29x5167, o29x5169,
   o29x5189, o29x5047, o29x5190, o29x5070] q29x4f0Part0036 q29x4f0Part0037 q29x4f0Part0038
    q29x4f0Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0041 : Tree := (.split [o29x5099, o29x5007, o29x5011,
    o29x5073, o29x5100, o29x5052, o29x5098, o29x5101,
   o29x5018, o29x5102, o29x5103, o29x5022, o29x5104, o29x5105, o29x5106, o29x5107, o29x5108,
   o29x5109, o29x5028, o29x5110, o29x5031, o29x5088, o29x5111, o29x5112, o29x5077, o29x5113,
   o29x5033, o29x5082, o29x5037, o29x5038, o29x5039, o29x5084, o29x5114, o29x5115, o29x5116,
   o29x5063, o29x5117, o29x5044, o29x5118, o29x5119, o29x5120, o29x5121, o29x5122, o29x5078,
   o29x5123, o29x5124, o29x5125, o29x5126, o29x5127, o29x5128, o29x5129, o29x5130, o29x5131,
   o29x5086, o29x5132, o29x5133, o29x5134, o29x5135, o29x5079] q29x4f0Part0025 q29x4f0Part0030
    q29x4f0Part0035 q29x4f0Part0040)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0042 : Tree := (.leaf [o29x5009, o29x5021, o29x5024,
    o29x5048, o29x5049, o29x5069])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0043 : Tree := (.leaf [o29x5150,o29x5086])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0044 : Tree := (.leaf [o29x5150,o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0045 : Tree := (.leaf
    [o29x5009,o29x5021,o29x5024,o29x5048,o29x5049])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0046 : Tree := (.split [o29x5005, o29x5092, o29x5016,
    o29x5178,
   o29x5023, o29x5198, o29x5039, o29x5042, o29x5121, o29x5199, o29x5094, o29x5157, o29x5045,
   o29x5200, o29x5075] q29x4f0Part0042 q29x4f0Part0043 q29x4f0Part0044 q29x4f0Part0045)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0047 : Tree := (.leaf [o29x5005, o29x5092, o29x5016,
    o29x5112, o29x5045, o29x5086, o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0048 : Tree := (.leaf
    [o29x5203,o29x5204,o29x5171,o29x5112,o29x5185,o29x5182,o29x5205])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0049 : Tree := (.leaf
    [o29x5005,o29x5203,o29x5092,o29x5171,o29x5112,o29x5205])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0050 : Tree := (.leaf
    [o29x5145,o29x5032,o29x5112,o29x5206,o29x5146,o29x5182,o29x5117,o29x5086])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0051 : Tree := (.split [o29x5073, o29x5178, o29x5150,
    o29x5103, o29x5201, o29x5106, o29x5028, o29x5082,
   o29x5202, o29x5039, o29x5044, o29x5199, o29x5156, o29x5126, o29x5157, o29x5159] q29x4f0Part0047
    q29x4f0Part0048 q29x4f0Part0049 q29x4f0Part0050)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0052 : Tree := (.leaf [o29x5207,
   o29x5208, o29x5045])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0053 : Tree := (.leaf [o29x5203,o29x5171])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0054 : Tree := (.leaf [o29x5203,o29x5171,o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0055 : Tree := (.leaf [o29x5039,o29x5121,o29x5045])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0056 : Tree := (.split [o29x5005, o29x5092, o29x5073,
    o29x5016, o29x5178, o29x5150, o29x5198, o29x5206,
   o29x5205, o29x5199, o29x5156, o29x5094, o29x5157, o29x5200, o29x5075] q29x4f0Part0052
    q29x4f0Part0053 q29x4f0Part0054 q29x4f0Part0055)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0057 : Tree := (.leaf [o29x5005, o29x5009, o29x5019,
    o29x5024, o29x5057,
   o29x5061, o29x5157, o29x5047, o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0058 : Tree := (.leaf
    [o29x5136,o29x5178,o29x5150,o29x5057,o29x5156,o29x5157,o29x5159])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0059 : Tree := (.leaf
    [o29x5005,o29x5178,o29x5150,o29x5061,o29x5209,o29x5157,o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0060 : Tree := (.leaf [o29x5136, o29x5009, o29x5019,
    o29x5024, o29x5057, o29x5058, o29x5062, o29x5157,
   o29x5047, o29x5070])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0061 : Tree := (.split [o29x5010, o29x5016, o29x5021,
    o29x5103, o29x5023, o29x5145, o29x5027, o29x5028,
   o29x5032, o29x5091, o29x5112, o29x5082, o29x5202, o29x5146, o29x5039, o29x5042, o29x5117,
   o29x5044, o29x5045, o29x5086] q29x4f0Part0057 q29x4f0Part0058 q29x4f0Part0059
    q29x4f0Part0060)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0062 : Tree := (.split [o29x5006, o29x5099, o29x5007,
    o29x5008, o29x5011, o29x5100, o29x5012, o29x5013,
   o29x5137, o29x5052, o29x5015, o29x5093, o29x5017, o29x5018, o29x5020, o29x5022, o29x5138,
   o29x5025, o29x5104, o29x5105, o29x5107, o29x5109, o29x5030, o29x5031, o29x5088, o29x5081,
   o29x5139, o29x5077, o29x5056, o29x5033, o29x5155, o29x5140, o29x5035, o29x5036, o29x5037,
   o29x5038, o29x5141, o29x5040, o29x5041, o29x5195, o29x5063, o29x5043, o29x5065, o29x5090,
   o29x5123, o29x5196, o29x5087, o29x5046, o29x5066, o29x5074, o29x5197, o29x5050, o29x5067,
   o29x5158, o29x5143, o29x5079, o29x5051] q29x4f0Part0046 q29x4f0Part0051 q29x4f0Part0056
    q29x4f0Part0061)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0064 : Tree := (.leaf [o29x5147])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0066 : Tree := (.leaf [o29x5147,o29x5225])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0067 : Tree := (.split [o29x5080, o29x5223, o29x5096,
   o29x5013, o29x5076, o29x5015, o29x5054, o29x5145, o29x5224, o29x5051, o29x5071] q29x4f0Part0063
    q29x4f0Part0064 q29x4f0Part0065 q29x4f0Part0066)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0068 : Tree := (.leaf [o29x5080, o29x5223, o29x5179,
    o29x5145, o29x5071])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0069 : Tree := (.leaf [o29x5099, o29x5008, o29x5161,
    o29x5179, o29x5180, o29x5030, o29x5088, o29x5154,
   o29x5077, o29x5141, o29x5131])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0070 : Tree := (.leaf [o29x5099, o29x5008, o29x5052,
    o29x5180, o29x5030, o29x5088, o29x5154, o29x5077,
   o29x5140, o29x5141, o29x5131])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0071 : Tree := (.leaf
    [o29x5080,o29x5186,o29x5232,o29x5225,o29x5154,o29x5060])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0072 : Tree := (.split [o29x5096, o29x5011, o29x5013,
    o29x5147, o29x5076, o29x5018, o29x5102, o29x5103,
   o29x5226, o29x5227, o29x5152, o29x5181, o29x5037, o29x5058, o29x5228, o29x5229, o29x5230,
   o29x5122, o29x5231] q29x4f0Part0068 q29x4f0Part0069 q29x4f0Part0070 q29x4f0Part0071)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0073 : Tree := (.leaf [o29x5076, o29x5015, o29x5054,
   o29x5077, o29x5036, o29x5060])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0074 : Tree := (.leaf [o29x5147,o29x5152,o29x5077,o29x5230])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0075 : Tree := (.leaf
    [o29x5223,o29x5015,o29x5088,o29x5077,o29x5036,o29x5066,o29x5074])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0076 : Tree := (.leaf
    [o29x5080,o29x5223,o29x5147,o29x5076,o29x5230])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0077 : Tree := (.split [o29x5099, o29x5008, o29x5096,
    o29x5011, o29x5013, o29x5052, o29x5018, o29x5020,
   o29x5103, o29x5025, o29x5145, o29x5030, o29x5227, o29x5033, o29x5058, o29x5141, o29x5233,
   o29x5084, o29x5063, o29x5122, o29x5050, o29x5051] q29x4f0Part0073 q29x4f0Part0074
    q29x4f0Part0075 q29x4f0Part0076)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0078 : Tree := (.leaf [o29x5054])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0080 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0081 : Tree := (.leaf [o29x5234])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0082 : Tree := (.split [o29x5080, o29x5223, o29x5096,
    o29x5013, o29x5147, o29x5076, o29x5015, o29x5179,
   o29x5225, o29x5145, o29x5230] q29x4f0Part0078 q29x4f0Part0079 q29x4f0Part0080
    q29x4f0Part0081)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0083 : Tree := (.split [o29x5006, o29x5007, o29x5136,
    o29x5009, o29x5073, o29x5100, o29x5012, o29x5098,
   o29x5016, o29x5019, o29x5210, o29x5187, o29x5021, o29x5022, o29x5138, o29x5024, o29x5211,
   o29x5105, o29x5107, o29x5108, o29x5212, o29x5026, o29x5027, o29x5028, o29x5029, o29x5110,
   o29x5164, o29x5031, o29x5089, o29x5139, o29x5082, o29x5057, o29x5146, o29x5039, o29x5213,
   o29x5083, o29x5115, o29x5062, o29x5142, o29x5085, o29x5044, o29x5214, o29x5078, o29x5215,
   o29x5216, o29x5217, o29x5045, o29x5218, o29x5169, o29x5046, o29x5047, o29x5219, o29x5220,
   o29x5049, o29x5221, o29x5222, o29x5069, o29x5070] q29x4f0Part0067 q29x4f0Part0072
    q29x4f0Part0077 q29x4f0Part0082)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0084 : Tree := (.split [o29x4940, o29x4941, o29x4942,
    o29x4943, o29x4944, o29x4945, o29x4946,
    o29x4947, o29x4948, o29x4949, o29x4950, o29x4951, o29x4952, o29x4953, o29x4954, o29x4955,
    o29x4956, o29x4957, o29x4958, o29x4959, o29x4960, o29x4961, o29x4962, o29x4963, o29x4964,
    o29x4965, o29x4966, o29x4967, o29x4968, o29x4969, o29x4970, o29x4971, o29x4972, o29x4973,
    o29x4974, o29x4975, o29x4976, o29x4977, o29x4978, o29x4979, o29x4980, o29x4981, o29x4982,
    o29x4983, o29x4984, o29x4985, o29x4986, o29x4987, o29x4988, o29x4989, o29x4990, o29x4991,
    o29x4992, o29x4993, o29x4994, o29x4995, o29x4996, o29x4997, o29x4998, o29x4999, o29x5000,
    o29x5001, o29x5002, o29x5003, o29x5004] q29x4f0Part0020 q29x4f0Part0041 q29x4f0Part0062
    q29x4f0Part0083)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0085 : Tree := (.leaf [o29x5162, o29x5282, o29x5178,
   o29x4968, o29x5114, o29x5283, o29x4980, o29x5000])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0086 : Tree := (.leaf [o29x5284, o29x5285, o29x5286,
    o29x5282, o29x5287, o29x5178, o29x5288, o29x5289,
   o29x5290, o29x5291, o29x5292])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0087 : Tree := (.leaf
    [o29x5203,o29x5285,o29x5282,o29x5287,o29x5178,o29x5289,o29x5293,o29x5290])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0088 : Tree := (.leaf
    [o29x5294,o29x5284,o29x5285,o29x5282,o29x5287,o29x5288,o29x5292])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0089 : Tree := (.split [o29x4944, o29x5100, o29x4948,
    o29x5276, o29x5022, o29x4955, o29x5277, o29x5201,
   o29x5104, o29x5278, o29x5279, o29x5105, o29x4959, o29x5164, o29x5081, o29x5176, o29x4975,
   o29x5280, o29x5041, o29x5124, o29x5169, o29x5281] q29x4f0Part0085 q29x4f0Part0086
    q29x4f0Part0087 q29x4f0Part0088)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0090 : Tree := (.leaf [o29x5203, o29x5100, o29x5286,
    o29x5164, o29x5280])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0091 : Tree := (.leaf
    [o29x5203,o29x5302,o29x5286,o29x5303,o29x5164])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0092 : Tree := (.leaf
    [o29x5203,o29x5164,o29x5293,o29x5304,o29x5123])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0093 : Tree := (.leaf [o29x5294,o29x5022,o29x5280])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0094 : Tree := (.split [o29x5295, o29x5296, o29x5297,
    o29x5284, o29x5298, o29x5276, o29x5282, o29x5178,
   o29x5299, o29x5289, o29x5228, o29x5300, o29x5301, o29x5124, o29x5292, o29x5169] q29x4f0Part0090
    q29x4f0Part0091 q29x4f0Part0092 q29x4f0Part0093)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0095 : Tree := (.leaf [o29x4948, o29x5276, o29x4955,
   o29x5041, o29x5124])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0096 : Tree := (.leaf
    [o29x5309,o29x5310,o29x5276,o29x5311,o29x5293,o29x5300,o29x5123,o29x5312])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0097 : Tree := (.leaf
    [o29x5309,o29x5311,o29x5293,o29x5313,o29x5300,o29x5041,o29x5314,o29x5123])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0098 : Tree := (.leaf
    [o29x4948,o29x5276,o29x5300,o29x5280,o29x5041,o29x5124,o29x5169])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0099 : Tree := (.split [o29x5203, o29x5284, o29x5100,
    o29x5305, o29x5285, o29x5282, o29x5287, o29x5178,
   o29x5277, o29x5201, o29x5104, o29x5278, o29x5306, o29x5105, o29x4959, o29x5307, o29x5289,
   o29x5081, o29x5036, o29x5176, o29x5290, o29x5308] q29x4f0Part0095 q29x4f0Part0096
    q29x4f0Part0097 q29x4f0Part0098)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0100 : Tree := (.leaf [o29x4944, o29x5315])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0101 : Tree := (.leaf [o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0102 : Tree := (.leaf [o29x5299,o29x5315])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0103 : Tree := (.leaf [o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0104 : Tree := (.split [o29x5294, o29x5284, o29x5100,
    o29x5285, o29x5282, o29x5287, o29x4952, o29x5288,
   o29x5022, o29x5028, o29x5280, o29x5124, o29x5292, o29x5169] q29x4f0Part0100 q29x4f0Part0101
    q29x4f0Part0102 q29x4f0Part0103)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0105 : Tree := (.split [o29x5099, o29x5266, o29x5007,
   o29x4943, o29x5073, o29x5052, o29x5267, o29x5093, o29x5101, o29x5018, o29x5102, o29x5103,
   o29x4956, o29x5106, o29x5109, o29x5268, o29x5151, o29x5029, o29x5088, o29x5173, o29x5269,
   o29x5112, o29x5113, o29x5155, o29x5082, o29x5270, o29x5182, o29x5037, o29x5038, o29x4974,
   o29x5271, o29x5272, o29x5273, o29x5125, o29x5156, o29x5274, o29x5130, o29x5159, o29x5275]
    q29x4f0Part0089 q29x4f0Part0094 q29x4f0Part0099 q29x4f0Part0104)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0106 : Tree := (.leaf [o29x5125])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0107 : Tree := (.leaf [o29x5329,o29x5330])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0108 : Tree := (.leaf [o29x5330,o29x5311,o29x5331])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0109 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0110 : Tree := (.split [o29x5007, o29x5124] q29x4f0Part0106
    q29x4f0Part0107 q29x4f0Part0108 q29x4f0Part0109)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0112 : Tree := (.leaf [o29x5333])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0114 : Tree := (.leaf [o29x5333])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0115 : Tree := (.split [o29x5329,o29x5330,o29x5311,o29x5332]
    q29x4f0Part0111 q29x4f0Part0112 q29x4f0Part0113 q29x4f0Part0114)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0116 : Tree := (.leaf [o29x5007])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0117 : Tree := (.leaf [o29x5332])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0118 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0119 : Tree := (.leaf [o29x5007,o29x5124])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0120 : Tree := (.split [o29x5330,o29x5311,o29x5331]
    q29x4f0Part0116 q29x4f0Part0117 q29x4f0Part0118 q29x4f0Part0119)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0121 : Tree := (.leaf [o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0122 : Tree := (.leaf [o29x5333])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0123 : Tree := (.leaf [o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0124 : Tree := (.leaf [o29x5333])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0125 : Tree := (.split [o29x5294,o29x5334] q29x4f0Part0121
    q29x4f0Part0122 q29x4f0Part0123 q29x4f0Part0124)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0126 : Tree := (.split [o29x5295, o29x5296, o29x5316,
    o29x5302, o29x5317, o29x5297, o29x5284, o29x5298,
   o29x5186, o29x5318, o29x5276, o29x5319, o29x5101, o29x5320, o29x5178, o29x5321, o29x5303,
   o29x5322, o29x5299, o29x5088, o29x5323, o29x5324, o29x5325, o29x5326, o29x5182, o29x4974,
   o29x5290, o29x5272, o29x5327, o29x5292, o29x5328] q29x4f0Part0110 q29x4f0Part0115
    q29x4f0Part0120 q29x4f0Part0125)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0127 : Tree := (.leaf [o29x4943,
   o29x5100, o29x5313, o29x5290, o29x5315])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0128 : Tree := (.leaf [o29x5295,o29x5276,o29x4974,o29x5304])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0129 : Tree := (.leaf [o29x5100,o29x5313])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0130 : Tree := (.leaf [o29x4943,o29x5276,o29x4974,o29x5290])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0131 : Tree := (.split [o29x5203,
   o29x5204, o29x5073, o29x4956, o29x5201, o29x5278, o29x5105, o29x5176] q29x4f0Part0127
    q29x4f0Part0128 q29x4f0Part0129 q29x4f0Part0130)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0132 : Tree := (.leaf [o29x5203])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0133 : Tree := (.leaf [o29x5184])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0134 : Tree := (.leaf [o29x5203])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0135 : Tree := (.leaf [o29x5292,o29x5184])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0136 : Tree := (.split [o29x5295, o29x5296, o29x5302,
    o29x5317, o29x5204, o29x5186, o29x5276, o29x5319,
   o29x5321, o29x5303, o29x4974] q29x4f0Part0132 q29x4f0Part0133 q29x4f0Part0134
    q29x4f0Part0135)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0137 : Tree := (.leaf [o29x5345, o29x5074])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0138 : Tree := (.leaf
    [o29x5295,o29x5345,o29x5186,o29x5321,o29x5303])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0139 : Tree := (.leaf [o29x5295,o29x5345,o29x5304])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0140 : Tree := (.leaf [o29x5295,o29x5186,o29x4974,o29x5304])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0141 : Tree := (.split [o29x5203, o29x5204, o29x5073,
    o29x5342, o29x5278, o29x5343, o29x5176, o29x5344] q29x4f0Part0137 q29x4f0Part0138
    q29x4f0Part0139 q29x4f0Part0140)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0142 : Tree := (.leaf [o29x5203, o29x5204, o29x5125])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0143 : Tree := (.leaf
    [o29x5204,o29x5186,o29x5319,o29x5321,o29x5124,o29x5292])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0144 : Tree := (.leaf [o29x5203,o29x5204,o29x5186,o29x5321])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0145 : Tree := (.leaf
    [o29x5186,o29x5319,o29x5321,o29x5124,o29x5125])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0146 : Tree := (.split [o29x5295, o29x5296, o29x5302,
    o29x5276, o29x5346, o29x4974, o29x5301, o29x5304] q29x4f0Part0142 q29x4f0Part0143
    q29x4f0Part0144 q29x4f0Part0145)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0147 : Tree := (.split [o29x5099, o29x5309, o29x5266,
    o29x5007, o29x5297, o29x5284, o29x5298, o29x5336,
   o29x4946, o29x5310, o29x5267, o29x5282, o29x5101, o29x5320, o29x5018, o29x5178, o29x5104,
   o29x5306, o29x5337, o29x5151, o29x5311, o29x5088, o29x5112, o29x5289, o29x5324, o29x5293,
   o29x5338, o29x5155, o29x5339, o29x5326, o29x5036, o29x5038, o29x5300, o29x5340, o29x5205,
   o29x5123, o29x5156, o29x5308, o29x5159, o29x5275, o29x5341, o29x5312] q29x4f0Part0131
    q29x4f0Part0136 q29x4f0Part0141 q29x4f0Part0146)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0148 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0150 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0151 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0152 : Tree := (.split [o29x5073, o29x5082] q29x4f0Part0148
    q29x4f0Part0149 q29x4f0Part0150 q29x4f0Part0151)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0153 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0154 : Tree := (.leaf [o29x5333,o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0155 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0156 : Tree := (.leaf [o29x5333,o29x5335])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0157 : Tree := (.split [o29x5186,o29x5319] q29x4f0Part0153
    q29x4f0Part0154 q29x4f0Part0155 q29x4f0Part0156)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0158 : Tree := (.leaf [o29x5073,o29x5082])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0159 : Tree := (.leaf [o29x5186,o29x5319,o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0160 : Tree := (.leaf [o29x5186,o29x5073,o29x5319])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0161 : Tree := (.leaf [o29x5186,o29x5073,o29x5319])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0162 : Tree := (.split [] q29x4f0Part0158 q29x4f0Part0159
    q29x4f0Part0160 q29x4f0Part0161)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0163 : Tree := (.leaf [o29x5073,o29x5082])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0164 : Tree := (.leaf [o29x5333])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0165 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0167 : Tree := (.split [o29x5186] q29x4f0Part0163
    q29x4f0Part0164 q29x4f0Part0165 q29x4f0Part0166)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0168 : Tree := (.split [o29x5294, o29x5295, o29x5296,
    o29x5007, o29x4943, o29x5297, o29x5284, o29x5298,
   o29x5101, o29x5320, o29x5299, o29x5323, o29x5325, o29x5057, o29x5034, o29x5182, o29x4974,
   o29x5280] q29x4f0Part0152 q29x4f0Part0157 q29x4f0Part0162 q29x4f0Part0167)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0169 : Tree := (.split [o29x5235, o29x5236, o29x5237,
    o29x5161, o29x5170, o29x5011, o29x5147, o29x4949,
   o29x5238, o29x5149, o29x5239, o29x5187, o29x5240, o29x5241, o29x5172, o29x5242, o29x5243,
   o29x4960, o29x5244, o29x5245, o29x4962, o29x5110, o29x5246, o29x4967, o29x5153, o29x5077,
   o29x5056, o29x5247, o29x5174, o29x4969, o29x5175, o29x5248, o29x5249, o29x5250, o29x5039,
   o29x5251, o29x5192, o29x5252, o29x4985, o29x5253, o29x5254, o29x5255, o29x5256, o29x5257,
   o29x5258, o29x5166, o29x5167, o29x5259, o29x5168, o29x5260, o29x5261, o29x5262, o29x5177,
   o29x5263, o29x5001, o29x5264, o29x5222, o29x5265] q29x4f0Part0105 q29x4f0Part0126
    q29x4f0Part0147 q29x4f0Part0168)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0170 : Tree := (.leaf [o29x5007, o29x5363])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0171 : Tree := (.leaf [o29x5363,o29x5364])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0172 : Tree := (.leaf [o29x5007,o29x5363])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0173 : Tree := (.leaf [o29x5007])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0174 : Tree := (.split [o29x5092, o29x5309,
   o29x4943, o29x5010, o29x4944, o29x5137, o29x5208, o29x4951, o29x5022, o29x5362, o29x4969,
   o29x5061, o29x5200, o29x5048, o29x5143] q29x4f0Part0170 q29x4f0Part0171 q29x4f0Part0172
    q29x4f0Part0173)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0175 : Tree := (.leaf [o29x5092,
   o29x5309, o29x4943, o29x5010, o29x4944, o29x5137, o29x5208, o29x5364, o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0176 : Tree := (.leaf
    [o29x5345,o29x5237,o29x5371,o29x5015,o29x5282,o29x5372,o29x5373,o29x5364])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0177 : Tree := (.leaf
    [o29x5092,o29x5345,o29x5309,o29x5010,o29x5371,o29x5137,o29x5282])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0178 : Tree := (.leaf
    [o29x4943,o29x5015,o29x5238,o29x5138,o29x5364])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0179 : Tree := (.split [o29x5365, o29x5366, o29x4951,
    o29x5367, o29x5363, o29x5368, o29x5106, o29x5369,
   o29x5370, o29x4969, o29x4970, o29x5340, o29x5200, o29x5048, o29x5183] q29x4f0Part0175
    q29x4f0Part0176 q29x4f0Part0177 q29x4f0Part0178)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0180 : Tree := (.leaf [o29x5345, o29x4951])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0181 : Tree := (.leaf [o29x5345,o29x4951])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0182 : Tree := (.leaf [o29x5345])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0183 : Tree := (.leaf [o29x5345,o29x4951])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0184 : Tree := (.split [o29x5092, o29x5309, o29x5010,
    o29x5371, o29x5137, o29x5208, o29x5374, o29x5367,
   o29x5363, o29x5022, o29x5370, o29x5362, o29x5061, o29x5200, o29x5048, o29x5143] q29x4f0Part0180
    q29x4f0Part0181 q29x4f0Part0182 q29x4f0Part0183)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0185 : Tree := (.leaf [o29x5005, o29x5007,
   o29x5022, o29x5048, o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0186 : Tree := (.leaf [o29x5363,o29x5200,o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0187 : Tree := (.leaf
    [o29x5309,o29x5363,o29x5022,o29x5200,o29x5048,o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0188 : Tree := (.leaf [o29x5013,o29x5140,o29x5143])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0189 : Tree := (.split [o29x5092, o29x4943, o29x4944,
    o29x5137, o29x5015, o29x4951, o29x4957, o29x5138,
   o29x5106, o29x4969, o29x5082, o29x4970, o29x5364, o29x5183] q29x4f0Part0185 q29x4f0Part0186
    q29x4f0Part0187 q29x4f0Part0188)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0190 : Tree := (.split [o29x5203, o29x4942, o29x5008,
   o29x5204, o29x5011, o29x5100, o29x5305, o29x4947, o29x5052, o29x4949, o29x5354, o29x5102,
   o29x5355, o29x4955, o29x5107, o29x4963, o29x5311, o29x5088, o29x4964, o29x4967, o29x5139,
   o29x5293, o29x5033, o29x5356, o29x5036, o29x5141, o29x4975, o29x5041, o29x5357, o29x5195,
   o29x5314, o29x5065, o29x5358, o29x5359, o29x5205, o29x4989, o29x5199, o29x5066, o29x4997,
   o29x5360, o29x5074, o29x5361, o29x5135, o29x5079, o29x5051] q29x4f0Part0174 q29x4f0Part0179
    q29x4f0Part0184 q29x4f0Part0189)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0191 : Tree := (.leaf [o29x5345, o29x5365, o29x4942,
    o29x5266, o29x5383,
   o29x5033, o29x5364])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0192 : Tree := (.leaf
    [o29x5345,o29x5365,o29x5266,o29x5383,o29x5368,o29x5364])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0193 : Tree := (.leaf
    [o29x5345,o29x5365,o29x5266,o29x5208,o29x5383,o29x5355,o29x5368,o29x5033])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0194 : Tree := (.leaf
    [o29x5345,o29x5365,o29x5266,o29x5161,o29x5355,o29x5033,o29x5364])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0195 : Tree := (.split [o29x5011, o29x5100, o29x5367,
    o29x5354, o29x5102, o29x4956, o29x5107, o29x4963,
   o29x4964, o29x5370, o29x5362, o29x4969, o29x5041, o29x5195, o29x5065, o29x5381, o29x5382,
   o29x5048, o29x5075, o29x5135] q29x4f0Part0191 q29x4f0Part0192 q29x4f0Part0193
    q29x4f0Part0194)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0196 : Tree := (.leaf [o29x5011, o29x5100, o29x5371,
   o29x5102])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0197 : Tree := (.leaf
    [o29x5297,o29x5011,o29x5342,o29x5147,o29x5344])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0198 : Tree := (.leaf [o29x5100,o29x5342,o29x5383])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0199 : Tree := (.leaf [o29x5297,o29x5011,o29x5100])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0200 : Tree := (.split [o29x5345, o29x5266, o29x5284,
    o29x5161, o29x5318, o29x5367, o29x5242, o29x5110,
   o29x5384, o29x5246, o29x5338, o29x5385, o29x5386] q29x4f0Part0196 q29x4f0Part0197
    q29x4f0Part0198 q29x4f0Part0199)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0201 : Tree := (.leaf [o29x5365, o29x5011, o29x5208,
    o29x5102,
   o29x5355, o29x4963, o29x4964, o29x5033, o29x5382])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0202 : Tree := (.leaf
    [o29x5318,o29x5346,o29x5246,o29x5388,o29x5385,o29x5389])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0203 : Tree := (.leaf
    [o29x5365,o29x5208,o29x4950,o29x4963,o29x5033,o29x5385,o29x5389])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0204 : Tree := (.leaf
    [o29x5365,o29x5011,o29x5318,o29x5102,o29x4963,o29x5246,o29x5385,o29x5382,o29x5389])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0205 : Tree := (.split [o29x5345, o29x5266, o29x5100,
    o29x5371, o29x5367, o29x5383, o29x5368, o29x5107,
   o29x5384, o29x5362, o29x5387, o29x5065] q29x4f0Part0201 q29x4f0Part0202 q29x4f0Part0203
    q29x4f0Part0204)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0206 : Tree := (.leaf [o29x5367, o29x4963, o29x5362,
    o29x5113, o29x4975])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0207 : Tree := (.leaf [o29x5007,o29x5297,o29x5284])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0208 : Tree := (.leaf
    [o29x5345,o29x5318,o29x5371,o29x5367,o29x4963,o29x5362])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0209 : Tree := (.leaf [o29x5007,o29x5297,o29x5284,o29x4963])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0210 : Tree := (.split [o29x5266, o29x5161, o29x5011,
    o29x5100, o29x5147, o29x5102, o29x5240, o29x4956,
   o29x5242, o29x5110, o29x5384, o29x5246, o29x4969, o29x5039, o29x5195, o29x5364] q29x4f0Part0206
    q29x4f0Part0207 q29x4f0Part0208 q29x4f0Part0209)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0211 : Tree := (.split [o29x5203, o29x5309, o29x5204,
    o29x5237, o29x5170, o29x5305, o29x5052, o29x4949,
   o29x5282, o29x5238, o29x5363, o29x5187, o29x5212, o29x5337, o29x5311, o29x5088, o29x5173,
   o29x5375, o29x5153, o29x5289, o29x5293, o29x5174, o29x5175, o29x5036, o29x5250, o29x5340,
   o29x5373, o29x5314, o29x5252, o29x5376, o29x5359, o29x5205, o29x5255, o29x5377, o29x5123,
   o29x5199, o29x5308, o29x5167, o29x5378, o29x5168, o29x4998, o29x5379, o29x5074, o29x5380]
    q29x4f0Part0195 q29x4f0Part0200 q29x4f0Part0205 q29x4f0Part0210)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0212 : Tree := (.leaf [o29x5137, o29x5374, o29x5102,
   o29x5022, o29x5398, o29x5061])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0213 : Tree := (.leaf [o29x5354,o29x5337])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0214 : Tree := (.leaf
    [o29x5137,o29x5022,o29x5398,o29x5061,o29x5399])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0215 : Tree := (.leaf
    [o29x5137,o29x5354,o29x5102,o29x5061,o29x5357,o29x4989,o29x5183])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0216 : Tree := (.split [o29x5092, o29x5309, o29x5008,
    o29x5010,
   o29x5397, o29x5195, o29x5358, o29x5066, o29x5360] q29x4f0Part0212 q29x4f0Part0213
    q29x4f0Part0214 q29x4f0Part0215)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0217 : Tree := (.leaf [o29x4942, o29x5008, o29x5402,
   o29x5195])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0218 : Tree := (.leaf [o29x5266,o29x5310])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0219 : Tree := (.leaf [o29x4942,o29x5266,o29x5402])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0220 : Tree := (.leaf
    [o29x5266,o29x5011,o29x4947,o29x5403,o29x4955,o29x5175,o29x5195])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0221 : Tree := (.split [o29x5309, o29x5237, o29x5282,
    o29x5337, o29x5384, o29x5088, o29x4964, o29x5174,
   o29x5387, o29x5255, o29x5377, o29x5400, o29x5401] q29x4f0Part0217 q29x4f0Part0218
    q29x4f0Part0219 q29x4f0Part0220)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0222 : Tree := (.leaf [o29x5137, o29x5404, o29x5398,
    o29x5195])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0223 : Tree := (.leaf [o29x5404])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0224 : Tree := (.leaf [o29x5405,o29x5404,o29x5398])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0225 : Tree := (.leaf [o29x5195])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0226 : Tree := (.split [o29x5092, o29x5309, o29x5010,
    o29x4947, o29x5403, o29x5282, o29x5337, o29x5400,
   o29x5066] q29x4f0Part0222 q29x4f0Part0223 q29x4f0Part0224 q29x4f0Part0225)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0227 : Tree := (.leaf [o29x5092, o29x5010, o29x5357])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0228 : Tree := (.leaf [o29x5337,o29x5289,o29x5174])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0229 : Tree := (.leaf [o29x5092,o29x5010,o29x5337])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0230 : Tree := (.leaf [o29x5174,o29x5141,o29x5373])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0231 : Tree := (.split [o29x5309, o29x4942, o29x5008,
    o29x4947, o29x5282, o29x5354, o29x5102, o29x5195,
   o29x5400, o29x5066, o29x5183] q29x4f0Part0227 q29x4f0Part0228 q29x4f0Part0229
    q29x4f0Part0230)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0232 : Tree := (.split [o29x5203, o29x5345, o29x5365,
    o29x5204, o29x5100, o29x5305, o29x5371, o29x5208,
   o29x5366, o29x4950, o29x5367, o29x5383, o29x5363, o29x5355, o29x5187, o29x5368, o29x5106,
   o29x4963, o29x5390, o29x5370, o29x5362, o29x5033, o29x5356, o29x5146, o29x5036, o29x5250,
   o29x5391, o29x5041, o29x4978, o29x5314, o29x5392, o29x5393, o29x5376, o29x5394, o29x5359,
   o29x5205, o29x5123, o29x5168, o29x5200, o29x4998, o29x5048, o29x5074, o29x5395, o29x5260,
   o29x5361, o29x5396, o29x5075, o29x5143] q29x4f0Part0216 q29x4f0Part0221 q29x4f0Part0226
    q29x4f0Part0231)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0233 : Tree := (.leaf [o29x5204,
   o29x5137, o29x5039, o29x5124])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0234 : Tree := (.leaf
    [o29x5007,o29x5204,o29x5237,o29x5363,o29x5311,o29x5289,o29x5114])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0235 : Tree := (.leaf
    [o29x5204,o29x5363,o29x5311,o29x5167,o29x5200,o29x5048])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0236 : Tree := (.leaf
    [o29x5007,o29x5173,o29x5039,o29x5114,o29x5117,o29x5044,o29x5124])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0237 : Tree := (.split [o29x5203, o29x4942, o29x4943,
    o29x5008, o29x4944, o29x5161, o29x4947,
   o29x4948, o29x5015, o29x4957, o29x5138, o29x5139, o29x5113, o29x5033, o29x4970, o29x5036,
   o29x5141, o29x5406, o29x5314, o29x5205, o29x4997, o29x5074, o29x5051] q29x4f0Part0233
    q29x4f0Part0234 q29x4f0Part0235 q29x4f0Part0236)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0238 : Tree := (.leaf [o29x4948, o29x5407, o29x5362,
    o29x5114, o29x5074])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0239 : Tree := (.leaf
    [o29x5172,o29x5307,o29x5408,o29x5039,o29x5290,o29x5359,o29x5260])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0240 : Tree := (.leaf
    [o29x5172,o29x5362,o29x5408,o29x5356,o29x5039,o29x5074,o29x5395])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0241 : Tree := (.leaf [o29x4948,o29x5172,o29x5290,o29x5260])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0242 : Tree := (.split [o29x5203, o29x5266, o29x5007,
    o29x4943, o29x5204, o29x5237, o29x5161, o29x5147,
   o29x5282, o29x5238, o29x5363, o29x5187, o29x5242, o29x5243, o29x5311, o29x5173, o29x5289,
   o29x5174, o29x5113, o29x5175, o29x5036, o29x5250, o29x5373, o29x5314, o29x5205, o29x5255,
   o29x5125, o29x5167, o29x5361] q29x4f0Part0238 q29x4f0Part0239 q29x4f0Part0240
    q29x4f0Part0241)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0243 : Tree := (.leaf [o29x5365, o29x4942, o29x4943,
    o29x5008, o29x4948, o29x5015,
   o29x5367, o29x5138, o29x5368, o29x5141, o29x5357])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0244 : Tree := (.leaf
    [o29x5266,o29x4943,o29x5008,o29x5161,o29x4948,o29x5367,o29x5174,o29x5175,o29x5410])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0245 : Tree := (.leaf
    [o29x5365,o29x4942,o29x5008,o29x4948,o29x5367,o29x5368,o29x5174,o29x5141,o29x5255])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0246 : Tree := (.leaf [o29x4942, o29x4943, o29x5008,
    o29x5161, o29x4948, o29x5015, o29x5174, o29x5113,
   o29x5175, o29x5255, o29x5125])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0247 : Tree := (.split [o29x5203, o29x5204, o29x5237,
    o29x4947, o29x5282, o29x5238, o29x5363, o29x5355,
   o29x5407, o29x5187, o29x5311, o29x5173, o29x5139, o29x5362, o29x5033, o29x5036, o29x5373,
   o29x5314, o29x5065, o29x5359, o29x5205, o29x5377, o29x5167, o29x5200, o29x5048, o29x5074,
   o29x5361, o29x5409] q29x4f0Part0243 q29x4f0Part0244 q29x4f0Part0245 q29x4f0Part0246)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0248 : Tree := (.leaf [o29x5203, o29x4942, o29x5008,
    o29x4947, o29x5162, o29x5138,
   o29x5139, o29x4970, o29x5044, o29x5074])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0249 : Tree := (.leaf
    [o29x5203,o29x5266,o29x5162,o29x5282,o29x5279,o29x5172,o29x5174,o29x5272,o29x5255])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0250 : Tree := (.leaf [o29x5203, o29x4942, o29x5008,
    o29x4947, o29x5282, o29x5289, o29x5139, o29x5174,
   o29x5033, o29x5373, o29x5314, o29x5255])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0251 : Tree := (.leaf
    [o29x5411,o29x5162,o29x5022,o29x5172,o29x5174,o29x5044,o29x5255,o29x5169,o29x5281])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0252 : Tree := (.split [o29x5007, o29x4943, o29x5237,
    o29x4944, o29x5161, o29x5147, o29x4948, o29x5187,
   o29x4955, o29x5242, o29x5243, o29x5163, o29x5164, o29x5173, o29x5113, o29x5175, o29x5039,
   o29x5114, o29x5283, o29x4980, o29x4989, o29x5124, o29x5125, o29x5157, o29x5167, o29x4997,
   o29x5000, o29x5004] q29x4f0Part0248 q29x4f0Part0249 q29x4f0Part0250 q29x4f0Part0251)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0253 : Tree := (.split [o29x5170, o29x5011, o29x5100,
    o29x5052, o29x4949, o29x4951, o29x5148, o29x5354,
   o29x5102, o29x4956, o29x5106, o29x5107, o29x4961, o29x5268, o29x5151, o29x4963, o29x5110,
   o29x5088, o29x4964, o29x4967, o29x5153, o29x5081, o29x5293, o29x4969, o29x5082, o29x5037,
   o29x4973, o29x4974, o29x4975, o29x5041, o29x5340, o29x4978, o29x5195, o29x5192, o29x5364,
   o29x5123, o29x5199, o29x5258, o29x5168, o29x5382, o29x5261, o29x5001, o29x5158, o29x5135,
   o29x5079] q29x4f0Part0237 q29x4f0Part0242 q29x4f0Part0247 q29x4f0Part0252)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0254 : Tree := (.split [o29x5006, o29x4940, o29x5099,
    o29x5073, o29x5336, o29x4946, o29x5171, o29x5267,
   o29x5093, o29x5101, o29x5018, o29x5149, o29x5178, o29x5150, o29x5103, o29x5277, o29x5025,
   o29x5201, o29x5104, o29x5278, o29x5105, o29x4959, o29x5109, o29x5347, o29x5112, o29x5077,
   o29x5056, o29x5313, o29x5348, o29x5155, o29x5185, o29x5339, o29x5326, o29x5176, o29x5182,
   o29x5038, o29x4976, o29x5349, o29x4985, o29x5156, o29x5350, o29x5087, o29x5351, o29x5159,
   o29x5177, o29x5352, o29x5275, o29x5132, o29x5353] q29x4f0Part0190 q29x4f0Part0211
    q29x4f0Part0232 q29x4f0Part0253)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0255 : Tree := (.leaf [o29x5005, o29x5006])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0256 : Tree := (.leaf [o29x5005,o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0257 : Tree := (.leaf [o29x5006,o29x5223])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0258 : Tree := (.leaf [o29x5005,o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0259 : Tree := (.split [o29x5080, o29x5009,
   o29x5210, o29x5225, o29x5438] q29x4f0Part0255 q29x4f0Part0256 q29x4f0Part0257
    q29x4f0Part0258)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0260 : Tree := (.leaf [o29x5080,
   o29x5071])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0261 : Tree := (.leaf
    [o29x5445,o29x5446,o29x5447,o29x5448,o29x5056,o29x5449,o29x4991,o29x5292])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0262 : Tree := (.leaf
    [o29x4944,o29x5450,o29x5018,o29x4957,o29x5024,o29x5056,o29x5449,o29x5292,o29x5000])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0263 : Tree := (.leaf [o29x5080,o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0264 : Tree := (.split [o29x5235, o29x5161, o29x5103,
    o29x5439, o29x5173, o29x4967, o29x5153, o29x5440,
   o29x5247, o29x5441, o29x5037, o29x5168, o29x5442, o29x5443, o29x5444] q29x4f0Part0260
    q29x4f0Part0261 q29x4f0Part0262 q29x4f0Part0263)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0265 : Tree := (.leaf [o29x5080, o29x4941, o29x5225])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0266 : Tree := (.leaf
    [o29x5191,o29x5018,o29x5173,o29x5153,o29x5175,o29x5451,o29x5444])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0267 : Tree := (.leaf
    [o29x4941,o29x5191,o29x5018,o29x5211,o29x5173,o29x5175,o29x5123,o29x5001])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0268 : Tree := (.leaf [o29x5080,o29x5235,o29x5225])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0269 : Tree := (.split [o29x5009, o29x4944, o29x5161,
    o29x5210, o29x5103, o29x4955, o29x4957, o29x5024,
   o29x4965, o29x4966, o29x5193, o29x4967, o29x4969, o29x4971, o29x5449, o29x5037, o29x4991,
   o29x4993, o29x5443, o29x5000] q29x4f0Part0265 q29x4f0Part0266 q29x4f0Part0267
    q29x4f0Part0268)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0270 : Tree := (.leaf
    [o29x5080,o29x5005,o29x5235,o29x5161,o29x5439])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0271 : Tree := (.split [o29x5294,
   o29x4940, o29x5411, o29x4943, o29x5136, o29x5186, o29x5073, o29x4945, o29x5100, o29x5012,
   o29x5427, o29x5076, o29x5019, o29x5021, o29x5022, o29x4956, o29x5428, o29x5026, o29x5027,
   o29x5180, o29x5029, o29x5110, o29x5429, o29x5089, o29x5430, o29x5154, o29x5431, o29x4968,
   o29x5432, o29x5082, o29x5433, o29x5434, o29x4973, o29x5435, o29x5213, o29x5229, o29x5083,
   o29x5125, o29x5436, o29x4995, o29x5047, o29x5437, o29x5224] q29x4f0Part0259 q29x4f0Part0264
    q29x4f0Part0269 q29x4f0Part0270)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0272 : Tree := (.leaf [o29x5411, o29x5439, o29x5449])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0273 : Tree := (.leaf [o29x5295,o29x5296])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0274 : Tree := (.leaf
    [o29x5296,o29x5411,o29x5238,o29x5439,o29x5077])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0275 : Tree := (.leaf [o29x5295,o29x5054])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0276 : Tree := (.split [o29x5445,
   o29x5100, o29x5076, o29x5103, o29x5022, o29x5026, o29x5110, o29x5461, o29x5431, o29x5432,
   o29x5082, o29x5443, o29x5224, o29x5444] q29x4f0Part0272 q29x4f0Part0273 q29x4f0Part0274
    q29x4f0Part0275)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0277 : Tree := (.leaf [o29x5022,o29x5082])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0278 : Tree := (.leaf [o29x5462])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0279 : Tree := (.leaf [o29x5082,o29x5256])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0280 : Tree := (.leaf [o29x5082,o29x5256])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0281 : Tree := (.split
    [o29x5295,o29x5296,o29x5110,o29x5077,o29x5249] q29x4f0Part0277 q29x4f0Part0278
    q29x4f0Part0279 q29x4f0Part0280)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0282 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0283 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0284 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0285 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0286 : Tree := (.split
    [o29x5295,o29x5296,o29x5022,o29x5110,o29x5077,o29x5082,o29x5249] q29x4f0Part0282
    q29x4f0Part0283 q29x4f0Part0284 q29x4f0Part0285)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0287 : Tree := (.leaf [o29x5464])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0288 : Tree := (.leaf [o29x5464])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0289 : Tree := (.leaf [o29x5022])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0290 : Tree := (.leaf [o29x5464])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0291 : Tree := (.split
    [o29x5295,o29x5296,o29x5076,o29x5082,o29x5463] q29x4f0Part0287 q29x4f0Part0288
    q29x4f0Part0289 q29x4f0Part0290)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0292 : Tree := (.split [o29x5294, o29x5235, o29x4940,
    o29x4943, o29x5136, o29x5237, o29x5452, o29x5161,
   o29x5170, o29x5186, o29x5450, o29x5101, o29x5021, o29x4956, o29x5241, o29x5428, o29x4960,
   o29x5244, o29x5173, o29x5453, o29x4967, o29x5153, o29x5454, o29x5440, o29x5455, o29x5056,
   o29x4968, o29x5247, o29x5441, o29x5175, o29x5456, o29x5037, o29x5391, o29x5059, o29x5457,
   o29x5125, o29x5458, o29x5087, o29x5459, o29x5168, o29x5460, o29x5262] q29x4f0Part0276
    q29x4f0Part0281 q29x4f0Part0286 q29x4f0Part0291)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0293 : Tree := (.leaf [o29x4941, o29x5009, o29x5076,
    o29x5101,
   o29x5024])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0294 : Tree := (.leaf
    [o29x4941,o29x5155,o29x5292,o29x5166,o29x5224,o29x5471])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0295 : Tree := (.leaf
    [o29x4941,o29x5009,o29x5101,o29x5024,o29x5155,o29x5166])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0296 : Tree := (.leaf [o29x5076,o29x5024,o29x4991])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0297 : Tree := (.split [o29x5099, o29x5411, o29x5136,
    o29x5186, o29x4945, o29x5012,
   o29x5018, o29x5019, o29x5021, o29x4957, o29x5026, o29x4966, o29x5077, o29x4968, o29x5434,
   o29x5470, o29x5229, o29x5047, o29x5000] q29x4f0Part0293 q29x4f0Part0294 q29x4f0Part0295
    q29x4f0Part0296)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0298 : Tree := (.leaf [o29x5411, o29x5452, o29x5018,
    o29x5026, o29x4968])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0299 : Tree := (.leaf
    [o29x5296,o29x5284,o29x4968,o29x5249,o29x5159,o29x5472])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0300 : Tree := (.leaf
    [o29x5284,o29x5285,o29x5018,o29x4968,o29x5249,o29x5156,o29x5258,o29x5159,o29x5315])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0301 : Tree := (.leaf
    [o29x5452,o29x5285,o29x5026,o29x4968,o29x5224,o29x5472])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0302 : Tree := (.split [o29x5235, o29x5099, o29x5136,
    o29x5237, o29x5186, o29x5012, o29x5447, o29x5450,
   o29x5101, o29x5287, o29x5021, o29x5440, o29x5455, o29x5077, o29x5155, o29x5292, o29x5166,
   o29x5442] q29x4f0Part0298 q29x4f0Part0299 q29x4f0Part0300 q29x4f0Part0301)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0303 : Tree := (.leaf [o29x5186,
   o29x5021, o29x5278, o29x5047])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0304 : Tree := (.leaf
    [o29x5237,o29x5170,o29x5186,o29x5285,o29x5021,o29x5249,o29x5258,o29x5292])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0305 : Tree := (.leaf
    [o29x5237,o29x5170,o29x5278,o29x5249,o29x5258])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0306 : Tree := (.leaf
    [o29x5237,o29x5186,o29x5447,o29x5021,o29x5026,o29x5474,o29x5292,o29x5047])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0307 : Tree := (.split [o29x4941, o29x5099, o29x5411,
    o29x5101, o29x5018, o29x5279, o29x5077, o29x4968,
   o29x5155, o29x5473, o29x5156, o29x5166, o29x5000, o29x5471, o29x5135] q29x4f0Part0303
    q29x4f0Part0304 q29x4f0Part0305 q29x4f0Part0306)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0308 : Tree := (.leaf [o29x5076, o29x5018, o29x5439,
    o29x5077, o29x5433,
   o29x5000, o29x5444])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0309 : Tree := (.leaf
    [o29x5099,o29x5237,o29x5452,o29x5076,o29x5101,o29x5475,o29x5077,o29x5444])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0310 : Tree := (.leaf
    [o29x5099,o29x5237,o29x5018,o29x5077,o29x5155,o29x5166,o29x5000])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0311 : Tree := (.leaf
    [o29x5446,o29x5076,o29x5439,o29x5433,o29x5444])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0312 : Tree := (.split [o29x5235, o29x5411, o29x5136,
    o29x5186, o29x5012, o29x5447, o29x5450, o29x5019,
   o29x5021, o29x5428, o29x5026, o29x5453, o29x5440, o29x5455, o29x4968, o29x5456, o29x5213,
   o29x5292, o29x5442, o29x5224] q29x4f0Part0308 q29x4f0Part0309 q29x4f0Part0310
    q29x4f0Part0311)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0313 : Tree := (.split [o29x5294, o29x4940, o29x5191,
    o29x4943, o29x4944, o29x5161, o29x5073, o29x5100,
   o29x5103, o29x5022, o29x4956, o29x5243, o29x5244, o29x5027, o29x5180, o29x5110, o29x5173,
   o29x5152, o29x4967, o29x5153, o29x5112, o29x5154, o29x5056, o29x5247, o29x5432, o29x4969,
   o29x5113, o29x5082, o29x5175, o29x5270, o29x5449, o29x5037, o29x4973, o29x5391, o29x5465,
   o29x5466, o29x4975, o29x5125, o29x5467, o29x5127, o29x4995, o29x5468, o29x5168, o29x5469,
   o29x5443, o29x5001] q29x4f0Part0297 q29x4f0Part0302 q29x4f0Part0307 q29x4f0Part0312)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0314 : Tree := (.leaf [o29x5479, o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0315 : Tree := (.leaf [o29x5479, o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0316 : Tree := (.leaf [o29x5479,o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0317 : Tree := (.leaf [o29x5479,o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0318 : Tree := (.leaf [o29x5479,o29x5295])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0319 : Tree := (.split [o29x5237, o29x5452, o29x5448,
    o29x5054, o29x5475, o29x5153, o29x5289, o29x5480,
   o29x5456, o29x5037, o29x5460] q29x4f0Part0315 q29x4f0Part0316 q29x4f0Part0317
    q29x4f0Part0318)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0320 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0321 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0322 : Tree := (.leaf [o29x5247])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0323 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0324 : Tree := (.split
    [o29x5005,o29x5448,o29x5103,o29x5153,o29x5037] q29x4f0Part0320 q29x4f0Part0321
    q29x4f0Part0322 q29x4f0Part0323)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0325 : Tree := (.leaf [o29x5479,o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0326 : Tree := (.split [o29x5294, o29x5235, o29x4940,
    o29x5411, o29x4943, o29x5445, o29x5136, o29x5161,
   o29x5170, o29x5186, o29x5073, o29x4945, o29x5100, o29x5012, o29x5076, o29x5021, o29x5022,
   o29x4956, o29x5439, o29x5428, o29x5026, o29x5027, o29x5180, o29x5110, o29x5461, o29x5173,
   o29x5453, o29x5154, o29x5440, o29x5431, o29x5455, o29x4968, o29x5432, o29x5476, o29x5441,
   o29x5082, o29x5213, o29x5229, o29x5125, o29x4991, o29x5458, o29x5168, o29x5477, o29x5224,
   o29x5444, o29x5478] q29x4f0Part0314 q29x4f0Part0319 q29x4f0Part0324 q29x4f0Part0325)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0327 : Tree := (.split [o29x5007, o29x5412, o29x5147,
    o29x5098, o29x5149, o29x5179, o29x5102, o29x4952,
   o29x5187, o29x4954, o29x5172, o29x5105, o29x5226, o29x5107, o29x5151, o29x5028, o29x5413,
   o29x5164, o29x5269, o29x5414, o29x5415, o29x5181, o29x5174, o29x5248, o29x5057, o29x5416,
   o29x5417, o29x5034, o29x5418, o29x5419, o29x5420, o29x5039, o29x5228, o29x4974, o29x5280,
   o29x5421, o29x5042, o29x5271, o29x5422, o29x5116, o29x4982, o29x4983, o29x5121, o29x5423,
   o29x5124, o29x5231, o29x5218, o29x5167, o29x5169, o29x5189, o29x5424, o29x5129, o29x4997,
   o29x5130, o29x5425, o29x5222, o29x5426, o29x5134, o29x5190, o29x5004] q29x4f0Part0271
    q29x4f0Part0292 q29x4f0Part0313 q29x4f0Part0326)
/-- Generated certificate helper. -/
noncomputable def q29x4f0Part0328 : Tree := (.split [] q29x4f0Part0084 q29x4f0Part0169
    q29x4f0Part0254 q29x4f0Part0327)

/-- Generated certificate tree. -/
noncomputable def q29x4f0 : Tree := q29x4f0Part0328
theorem okq29x4f0 : (covered 29 dirs29 (2, 1, 4) (1, 0, 0) (0, 1, 1) q29x4f0 |||
  (sunMask% [
      "804108z40/829z17/421z16/1000000002100000000a01z129/4z44/4000000018z22/40000008",
      "6054z120/4z12/20800004z25/4100000001208z16/1004000000004z190/80az21/1400000002",
      "804z153/1z531/8z212/5154001014z20/40000000028z13/28z11/8z145/1z11/1401z41/8000",
      "0000100604812z10/8z37/2z75/8z31/18z20/480000000904z19/a085114402z142/304z10/82",
      "z50/20801z49/3002z18/40080001z134/820048z10/4z509/cz13/10118730e408z121/2202z3",
      "1/880200000040401z16/1484z12/4z11/484000200008z124/1000200000884z13/8z39/8cz11",
      "/3000000004z116/8206z30/808z29/38z20/104400a001z139/1800020000000400010800021z",
      "27/1080000021z23/2z113/2028z18/1z17/108z22/14z26/4z487/1z331/22z20/4az20/14000",
      "0001000084008z22/2z38/21z12/84z21/6800000421028z101/80000001z58/20000000620800",
      "8z12/4430cb0000002404020002z482/1000000000140048z184/84904z23/5251z12/4z16/4z7",
      "9/4z56/1z41/8000414086z13/2z25/38z117/c0400200000001800004z24/80800404002z11/4",
      "21z18/20000002500000000az17/310044z24/11084008z25/8z11/2z11/1z20/3f20049000000",
      "3600081640092c801062000190024900208z11/92z29/1001z110/86z19/3z28/2z16/2000044z",
      "15/40000000020008z20/5z108/a00021z19/80000400000000108z49/8z150/2z41/4z41/3100",
      "04z24/11000408002z18/8z174/a2z418/98az47/629000000000220008z11/900008z22/4841z",
      "15/10024z15/b1z19/620440080020000000003880404z24/40148z49/880100000082z12/8000",
      "000000a408z108/140080004008z12/4z10/821z15/8408z23/204000000020000000030000008",
      "08z79/410004z10/1z311/1z75/2z197/401610401a000a00200000000684z14/100100000002z",
      "10/5000001z336/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
