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


/-- Subdivision tree `q29x4f2` for the tripleq29x4face2 case. -/
noncomputable def q29x4f2_part_0000 : Tree := (.leaf [o29x5072,
    o29x4949, o29x5804, o29x5036, o29x5065, o29x5044, o29x5074])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0001 : Tree := (.leaf
    [o29x5092,o29x4949,o29x4954,o29x5198,o29x5063,o29x5074])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0002 : Tree := (.leaf [o29x5092,o29x5586,o29x5072,o29x5366])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0003 : Tree := (.leaf
    [o29x5092,o29x5586,o29x5072,o29x5366,o29x5805])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0004 : Tree := (.split [o29x5236, o29x4943, o29x5052,
    o29x5053, o29x5018, o29x5054,
    o29x5026, o29x5029, o29x4967, o29x5112, o29x4968, o29x5057, o29x5058, o29x5059, o29x5060,
    o29x5042, o29x4983, o29x5064, o29x5393, o29x5803, o29x5067, o29x5070] q29x4f2_part_0000
    q29x4f2_part_0001 q29x4f2_part_0002 q29x4f2_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0005 : Tree := (.leaf [o29x4940, o29x4949, o29x5054,
    o29x5060])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0006 : Tree := (.leaf [o29x4940,o29x4949,o29x5093,o29x5079])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0007 : Tree := (.leaf
    [o29x5586,o29x4949,o29x5208,o29x5039,o29x5157])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0008 : Tree := (.leaf
    [o29x5586,o29x4949,o29x5054,o29x5039,o29x5060,o29x5062,o29x5803])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0009 : Tree := (.split [o29x5092, o29x4943, o29x5052,
    o29x5053, o29x5018, o29x4954, o29x5198, o29x5026,
   o29x4967, o29x5112, o29x4968, o29x5042, o29x5063, o29x5122, o29x5074, o29x5067] q29x4f2_part_0005
    q29x4f2_part_0006 q29x4f2_part_0007 q29x4f2_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0010 : Tree := (.leaf [o29x4943, o29x5062, o29x5808])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0011 : Tree := (.leaf [o29x5122,o29x5808])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0012 : Tree := (.leaf [o29x5122,o29x5808])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0013 : Tree := (.leaf [o29x5072,o29x5213,o29x5062,o29x5808])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0014 : Tree := (.split [o29x5092, o29x5586, o29x5052,
    o29x5208, o29x5366, o29x5053, o29x5198, o29x4967,
   o29x5293, o29x5060, o29x5806, o29x5123, o29x5199, o29x5803, o29x5807, o29x5074, o29x5275,
   o29x5067] q29x4f2_part_0010 q29x4f2_part_0011 q29x4f2_part_0012 q29x4f2_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0015 : Tree := (.leaf [o29x5236, o29x5053, o29x5042])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0016 : Tree := (.leaf [o29x5052,o29x5053,o29x5018,o29x5042])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0017 : Tree := (.leaf [o29x5052,o29x5208,o29x5053])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0018 : Tree := (.leaf [o29x5208,o29x5053])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0019 : Tree := (.split [o29x5092, o29x5586, o29x5072,
    o29x5809, o29x5366, o29x5810, o29x5805, o29x5026,
   o29x5112, o29x5213, o29x5062, o29x5803, o29x5808] q29x4f2_part_0015 q29x4f2_part_0016
    q29x4f2_part_0017 q29x4f2_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0020 : Tree := (.split [o29x5006, o29x4942,
    o29x5007, o29x5008, o29x5009, o29x4944, o29x5011, o29x4945, o29x5012, o29x5371, o29x4947,
    o29x4948, o29x5374, o29x5019, o29x4952, o29x5021, o29x5797, o29x5798, o29x5023, o29x4957,
    o29x4958, o29x5024, o29x5027, o29x5055, o29x4962, o29x5030, o29x4963, o29x5031, o29x4964,
    o29x5056, o29x4969, o29x5033, o29x5799, o29x5417, o29x5034, o29x5037, o29x5800, o29x5041,
    o29x5046, o29x5047, o29x4997, o29x5048, o29x5049, o29x5050, o29x5001, o29x5003, o29x5069,
    o29x5801, o29x5802] q29x4f2_part_0004 q29x4f2_part_0009 q29x4f2_part_0014 q29x4f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0021 : Tree := (.leaf [o29x4940, o29x5178, o29x5021,
    o29x5024, o29x5027,
   o29x5042, o29x5199, o29x5049])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0022 : Tree := (.leaf
    [o29x4940,o29x5178,o29x5150,o29x5155,o29x5042,o29x5121,o29x5199])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0023 : Tree := (.leaf
    [o29x5586,o29x5178,o29x5055,o29x5199,o29x5087])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0024 : Tree := (.leaf
    [o29x5586,o29x5178,o29x5021,o29x5024,o29x5055,o29x5039,o29x5121])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0025 : Tree := (.split [o29x4943,
   o29x4944, o29x4949, o29x5018, o29x4954, o29x5798, o29x5023, o29x5813, o29x4988, o29x5048,
   o29x5003, o29x5069, o29x5079] q29x4f2_part_0021 q29x4f2_part_0022 q29x4f2_part_0023
    q29x4f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0026 : Tree := (.leaf [o29x4943, o29x5003])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0027 : Tree := (.leaf [o29x4943,o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0028 : Tree := (.leaf [o29x5371,o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0029 : Tree := (.leaf [o29x5586,o29x4943,o29x5003])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0030 : Tree := (.split [o29x4940, o29x5207, o29x4944,
    o29x4949, o29x5178, o29x5150, o29x4954, o29x5155,
   o29x4988, o29x5205, o29x5199, o29x5048, o29x5079] q29x4f2_part_0026 q29x4f2_part_0027
    q29x4f2_part_0028 q29x4f2_part_0029)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0031 : Tree := (.leaf [o29x4944, o29x4954, o29x5798,
    o29x5023, o29x5087, o29x5003,
   o29x5079])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0032 : Tree := (.leaf
    [o29x5073,o29x5305,o29x5407,o29x4988,o29x5087,o29x5079])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0033 : Tree := (.leaf [o29x5305,o29x5798,o29x5815])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0034 : Tree := (.leaf
    [o29x5407,o29x5798,o29x5023,o29x5055,o29x5816])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0035 : Tree := (.split [o29x5586, o29x5207, o29x5371,
    o29x5178, o29x5150, o29x5814, o29x5205, o29x5199,
   o29x5048, o29x5069] q29x4f2_part_0031 q29x4f2_part_0032 q29x4f2_part_0033 q29x4f2_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0036 : Tree := (.leaf [o29x5009, o29x5726, o29x5024,
    o29x5121])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0037 : Tree := (.leaf [o29x5178,o29x4954])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0038 : Tree := (.leaf [o29x5205])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0039 : Tree := (.leaf
    [o29x5009,o29x5726,o29x5024,o29x5803,o29x5808])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0040 : Tree := (.split [o29x5586, o29x4944, o29x5371,
    o29x5798, o29x5023, o29x5055, o29x5806, o29x5199,
   o29x5048, o29x5003, o29x5069] q29x4f2_part_0036 q29x4f2_part_0037 q29x4f2_part_0038
    q29x4f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0041 : Tree := (.split [o29x5092, o29x5006, o29x5007,
    o29x5008, o29x5204, o29x5011, o29x4945, o29x4946,
   o29x5012, o29x5427, o29x5137, o29x5052, o29x5093, o29x5208, o29x5366, o29x5374, o29x5797,
   o29x4957, o29x5198, o29x4962, o29x5030, o29x4967, o29x5056, o29x5293, o29x5206, o29x5033,
   o29x5811, o29x5799, o29x5417, o29x5041, o29x5812, o29x5254, o29x5123, o29x5157, o29x5807,
   o29x4997, o29x5074, o29x5050, o29x5275, o29x5001, o29x5067, o29x5004] q29x4f2_part_0025
    q29x4f2_part_0030 q29x4f2_part_0035 q29x4f2_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0042 : Tree := (.leaf [o29x5009, o29x4944, o29x4945,
   o29x5669, o29x5726, o29x5550, o29x5799, o29x5417, o29x5060, o29x5123, o29x5808, o29x4997,
   o29x5003])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0043 : Tree := (.leaf [o29x4945, o29x5093, o29x5550,
    o29x5368, o29x5799, o29x5417, o29x5825, o29x5123,
   o29x5157, o29x4997, o29x5003])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0044 : Tree := (.leaf [o29x5826, o29x5669, o29x5550,
    o29x5060, o29x5742, o29x5825, o29x5123, o29x5827,
   o29x5828, o29x5829])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0045 : Tree := (.leaf [o29x5623, o29x5826, o29x5669,
    o29x5726, o29x5550, o29x5060, o29x5742, o29x5827,
   o29x5808, o29x5003, o29x5829])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0046 : Tree := (.split [o29x5006, o29x4946, o29x4957,
    o29x5055, o29x4962, o29x5431,
   o29x5041, o29x5807, o29x5049, o29x5050, o29x5001] q29x4f2_part_0042 q29x4f2_part_0043
    q29x4f2_part_0044 q29x4f2_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0047 : Tree := (.leaf [o29x5207, o29x4945, o29x4946,
    o29x5407, o29x5550, o29x5814, o29x5055, o29x4967, o29x5799,
   o29x5417, o29x5001])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0048 : Tree := (.leaf [o29x5207, o29x4945, o29x5305,
    o29x5725, o29x5150, o29x5815, o29x5814, o29x4967,
   o29x5001, o29x5341])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0049 : Tree := (.leaf [o29x5207, o29x5305, o29x5178,
    o29x5830, o29x5725, o29x5407, o29x5150, o29x5550,
   o29x5814, o29x5831, o29x5832, o29x5833])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0050 : Tree := (.leaf
    [o29x5207,o29x5305,o29x5669,o29x5725,o29x5407,o29x5550,o29x5814,o29x5055])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0051 : Tree := (.split [o29x5006, o29x5427, o29x5093,
    o29x4957, o29x5368, o29x4962, o29x5041, o29x5254,
   o29x5825, o29x5123, o29x5675, o29x5828, o29x5157, o29x5807, o29x4997, o29x5050] q29x4f2_part_0047
    q29x4f2_part_0048 q29x4f2_part_0049 q29x4f2_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0052 : Tree := (.leaf [o29x5006, o29x5431, o29x5041,
    o29x5050])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0053 : Tree := (.leaf [o29x5006, o29x5838, o29x5093,
    o29x5363, o29x5831, o29x5839, o29x5041, o29x5840,
   o29x5841, o29x5050])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0054 : Tree := (.leaf [o29x5842, o29x5587, o29x5838,
    o29x5826, o29x5363, o29x5843, o29x5553, o29x5605,
   o29x5370, o29x5603, o29x5844, o29x5831, o29x5845, o29x5127, o29x4993, o29x5424])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0055 : Tree := (.leaf [o29x5842, o29x5826, o29x5019,
    o29x5605, o29x5431, o29x5370, o29x5603, o29x5831,
   o29x5846, o29x5060, o29x5118])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0056 : Tree := (.split [o29x5305, o29x5669, o29x5725,
    o29x5407, o29x5550, o29x5368, o29x5055, o29x5834,
   o29x5742, o29x5835, o29x5576, o29x5577, o29x5825, o29x5836, o29x5827, o29x5828, o29x5807,
   o29x5833, o29x5837, o29x5829] q29x4f2_part_0052 q29x4f2_part_0053 q29x4f2_part_0054
    q29x4f2_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0057 : Tree := (.leaf [o29x5623, o29x5726, o29x5001])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0058 : Tree := (.leaf
    [o29x5623,o29x5847,o29x5834,o29x5825,o29x5828])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0059 : Tree := (.leaf
    [o29x5842,o29x5623,o29x5725,o29x5834,o29x5825,o29x5828])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0060 : Tree := (.leaf
    [o29x5096,o29x5623,o29x5726,o29x5847,o29x5834,o29x5626])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0061 : Tree := (.split [o29x5006, o29x5826, o29x5669,
    o29x5550, o29x5554, o29x5055, o29x5431, o29x5060,
   o29x5041, o29x5742, o29x5050, o29x5801, o29x5829] q29x4f2_part_0057 q29x4f2_part_0058
    q29x4f2_part_0059 q29x4f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0062 : Tree := (.split [o29x5092, o29x5586, o29x5817,
    o29x5007, o29x5008, o29x5204, o29x5371, o29x5137,
   o29x5052, o29x5208, o29x5366, o29x5374, o29x5797, o29x5798, o29x5023, o29x5198, o29x5818,
   o29x5030, o29x4965, o29x5819, o29x5820, o29x5056, o29x5811, o29x5821, o29x5816, o29x5806,
   o29x4986, o29x5822, o29x5199, o29x5823, o29x5048, o29x5074, o29x5469, o29x5067, o29x5824,
   o29x5069, o29x5802] q29x4f2_part_0046 q29x4f2_part_0051 q29x4f2_part_0056 q29x4f2_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0063 : Tree := (.leaf [o29x5024])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0064 : Tree := (.leaf [o29x5053,o29x5024,o29x5122])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0065 : Tree := (.leaf [o29x5550,o29x5742,o29x5122])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0066 : Tree := (.leaf
    [o29x5550,o29x5024,o29x5862,o29x5742,o29x5122])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0067 : Tree := (.split [o29x5092, o29x5072, o29x5809,
    o29x5009, o29x5623, o29x5804, o29x4952, o29x5797,
   o29x4957, o29x5413, o29x5056, o29x5799, o29x5861, o29x5213, o29x5062, o29x5003, o29x5802]
    q29x4f2_part_0063 q29x4f2_part_0064 q29x4f2_part_0065 q29x4f2_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0068 : Tree := (.leaf [o29x5072, o29x5623, o29x5052,
    o29x5799, o29x5213, o29x5062])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0069 : Tree := (.leaf
    [o29x5052,o29x5550,o29x5799,o29x5417,o29x5123,o29x5807])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0070 : Tree := (.leaf
    [o29x5623,o29x5052,o29x5826,o29x5550,o29x5818,o29x5799,o29x5816,o29x5742])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0071 : Tree := (.leaf
    [o29x5072,o29x5623,o29x5550,o29x5799,o29x5213,o29x5062,o29x5742])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0072 : Tree := (.split [o29x5092, o29x5009, o29x4944,
    o29x5374, o29x5053, o29x4952, o29x5805, o29x5797,
   o29x4957, o29x4962, o29x5413, o29x5056, o29x5861, o29x5122, o29x5074, o29x5275, o29x5003,
   o29x5802] q29x4f2_part_0068 q29x4f2_part_0069 q29x4f2_part_0070 q29x4f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0073 : Tree := (.leaf [o29x5009, o29x5053,
   o29x5213, o29x5062, o29x5003])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0074 : Tree := (.leaf [o29x5009,o29x5204,o29x5052,o29x5283])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0075 : Tree := (.leaf [o29x5204,o29x5096,o29x5702])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0076 : Tree := (.leaf
    [o29x5009,o29x5096,o29x5862,o29x5693,o29x5213,o29x5283,o29x5062])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0077 : Tree := (.split [o29x5092, o29x5072, o29x5623,
    o29x5826, o29x5804, o29x5592, o29x5550, o29x5797,
   o29x5818, o29x5056, o29x5742, o29x5122, o29x5626, o29x5829] q29x4f2_part_0073 q29x4f2_part_0074
    q29x4f2_part_0075 q29x4f2_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0078 : Tree := (.leaf [o29x5092, o29x5809, o29x5056,
    o29x5003])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0079 : Tree := (.leaf [o29x5092,o29x5056,o29x5003])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0080 : Tree := (.leaf
    [o29x5096,o29x5544,o29x5374,o29x5056,o29x5058,o29x5868])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0081 : Tree := (.leaf
    [o29x5809,o29x5096,o29x5869,o29x5870,o29x5056,o29x5596,o29x5058,o29x5868])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0082 : Tree := (.split [o29x5863, o29x5009, o29x5623,
    o29x5543, o29x5397, o29x5669, o29x5804, o29x5592,
   o29x5550, o29x4955, o29x5862, o29x5413, o29x5031, o29x5864, o29x5269, o29x5693, o29x5861,
   o29x5213, o29x5283, o29x5062, o29x5742, o29x5743, o29x5576, o29x5865, o29x5866, o29x5867]
    q29x4f2_part_0078 q29x4f2_part_0079 q29x4f2_part_0080 q29x4f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0083 : Tree := (.split [o29x5006, o29x5586, o29x5007,
    o29x5008, o29x5012, o29x5371, o29x5724, o29x5208,
   o29x5366, o29x5019, o29x5407, o29x5726, o29x5798, o29x5023, o29x4958, o29x5198, o29x5027,
   o29x5055, o29x5030, o29x4963, o29x5848, o29x5461, o29x4964, o29x5431, o29x5811, o29x5034,
   o29x5849, o29x5850, o29x5060, o29x5041, o29x5806, o29x5851, o29x5852, o29x5853, o29x5199,
   o29x5803, o29x5854, o29x5855, o29x5856, o29x5857, o29x5808, o29x5047, o29x5858, o29x5048,
   o29x5049, o29x5469, o29x5050, o29x5001, o29x5746, o29x5859, o29x5069, o29x5801, o29x5860]
    q29x4f2_part_0067 q29x4f2_part_0072 q29x4f2_part_0077 q29x4f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0084 : Tree := (.split [o29x5005, o29x5010, o29x5013,
    o29x5777, o29x5014, o29x5403, o29x5015,
    o29x5016, o29x5778, o29x5017, o29x5020, o29x5779, o29x5022, o29x5025, o29x5780, o29x5032,
    o29x5781, o29x5111, o29x5782, o29x5783, o29x5313, o29x5784, o29x5434, o29x5035, o29x5785,
    o29x5402, o29x5040, o29x5061, o29x5786, o29x4980, o29x5787, o29x5788, o29x5789, o29x5043,
    o29x5790, o29x5791, o29x5792, o29x5793, o29x5358, o29x5094, o29x5045, o29x5196, o29x5436,
    o29x5399, o29x5200, o29x5066, o29x5360, o29x5197, o29x5068, o29x5794, o29x5795, o29x5426,
    o29x5134, o29x5796, o29x5075, o29x5143, o29x5051, o29x5071] q29x4f2_part_0020 q29x4f2_part_0041
    q29x4f2_part_0062 q29x4f2_part_0083)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0085 : Tree := (.leaf [o29x4943, o29x4949])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0086 : Tree := (.leaf [o29x4949,o29x5882])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0087 : Tree := (.leaf [o29x5882])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0088 : Tree := (.leaf [o29x5016])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0089 : Tree := (.split [o29x5005, o29x5203, o29x5007,
   o29x5011, o29x5012, o29x5427, o29x4957, o29x5206, o29x4988, o29x5004, o29x5079] q29x4f2_part_0085
    q29x4f2_part_0086 q29x4f2_part_0087 q29x4f2_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0090 : Tree := (.leaf [o29x4951, o29x5102])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0091 : Tree := (.leaf [o29x5102])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0093 : Tree := (.leaf [o29x5007])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0094 : Tree := (.split [o29x5203, o29x5345, o29x5011,
    o29x5109, o29x5112, o29x5370, o29x5349, o29x5256] q29x4f2_part_0090 q29x4f2_part_0091
    q29x4f2_part_0092 q29x4f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0095 : Tree := (.leaf [o29x5007])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0098 : Tree := (.leaf [o29x5007])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0099 : Tree := (.split [o29x5203, o29x5345, o29x4950,
    o29x5112, o29x5370, o29x5883, o29x5349, o29x5256] q29x4f2_part_0095 q29x4f2_part_0096
    q29x4f2_part_0097 q29x4f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0100 : Tree := (.leaf [o29x5203, o29x5012, o29x5427,
    o29x5206, o29x5733, o29x4988,
   o29x5004, o29x5079])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0101 : Tree := (.leaf
    [o29x5203,o29x5012,o29x5427,o29x5206,o29x5882,o29x4988,o29x5079])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0102 : Tree := (.leaf [o29x5203,o29x5733,o29x5831,o29x5675])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0103 : Tree := (.leaf [o29x5012, o29x5427, o29x5405,
    o29x5206, o29x5733, o29x5799, o29x5828, o29x5087,
   o29x5050, o29x5001, o29x5004])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0104 : Tree := (.split [o29x5005, o29x5007, o29x5011,
    o29x5884, o29x5777, o29x5016, o29x5843, o29x4957,
   o29x5885, o29x5341] q29x4f2_part_0100 q29x4f2_part_0101 q29x4f2_part_0102 q29x4f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0105 : Tree := (.split [o29x5006, o29x5207, o29x5008,
    o29x5073, o29x5336, o29x5100, o29x4946, o29x5137,
   o29x5093, o29x5374, o29x5017, o29x5178, o29x5020, o29x5779, o29x5022, o29x5797, o29x5025,
   o29x5198, o29x5201, o29x5104, o29x5278, o29x5105, o29x4961, o29x5029, o29x5030, o29x4967,
   o29x5880, o29x5056, o29x5041, o29x5195, o29x5254, o29x5123, o29x5156, o29x5881, o29x5066,
   o29x5360, o29x5074, o29x5275, o29x5158, o29x5143] q29x4f2_part_0089 q29x4f2_part_0094
    q29x4f2_part_0099 q29x4f2_part_0104)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0106 : Tree := (.leaf [o29x5109])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0107 : Tree := (.leaf [o29x5109])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0109 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0110 : Tree := (.split [o29x5137, o29x5041, o29x5195]
    q29x4f2_part_0106 q29x4f2_part_0107 q29x4f2_part_0108 q29x4f2_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0111 : Tree := (.leaf [o29x5195])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0115 : Tree := (.split [o29x5405,o29x5041] q29x4f2_part_0111
    q29x4f2_part_0112 q29x4f2_part_0113 q29x4f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0116 : Tree := (.leaf [o29x5041])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0117 : Tree := (.leaf [o29x5888,o29x5889])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0118 : Tree := (.leaf [o29x5842])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0119 : Tree := (.leaf [o29x5842])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0120 : Tree := (.split [o29x5405] q29x4f2_part_0116
    q29x4f2_part_0117 q29x4f2_part_0118 q29x4f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0121 : Tree := (.leaf [o29x5195])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0122 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0123 : Tree := (.leaf [o29x5890])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0124 : Tree := (.leaf [o29x5890])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0125 : Tree := (.split [o29x5137,o29x5041] q29x4f2_part_0121
    q29x4f2_part_0122 q29x4f2_part_0123 q29x4f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0126 : Tree := (.split [o29x5203, o29x5006, o29x5345,
    o29x5336, o29x5403, o29x5178, o29x5022, o29x4955,
   o29x5025, o29x5198, o29x5278, o29x5105, o29x5106, o29x5112, o29x5370, o29x5251, o29x5886,
   o29x5123, o29x5256, o29x5156, o29x5066, o29x4998, o29x5360, o29x5074, o29x5143, o29x5135,
   o29x5887] q29x4f2_part_0110 q29x4f2_part_0115 q29x4f2_part_0120 q29x4f2_part_0125)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0127 : Tree := (.leaf [o29x5006, o29x5883])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0128 : Tree := (.leaf [o29x5006])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0129 : Tree := (.leaf [o29x5482,o29x5798,o29x5834,o29x5684])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0130 : Tree := (.leaf [o29x5482,o29x5137,o29x5017,o29x5834])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0131 : Tree := (.split [o29x5073,
   o29x5022, o29x5797, o29x5112, o29x5293, o29x5899, o29x5436, o29x5424, o29x5066] q29x4f2_part_0127
    q29x4f2_part_0128 q29x4f2_part_0129 q29x4f2_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0132 : Tree := (.leaf [o29x5006])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0133 : Tree := (.leaf [o29x5336,o29x5900,o29x5424,o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0134 : Tree := (.leaf [o29x5834])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0135 : Tree := (.leaf [o29x5834,o29x5424,o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0136 : Tree := (.split
    [o29x5482,o29x5073,o29x5022,o29x5798,o29x5112,o29x5293,o29x5436] q29x4f2_part_0132
    q29x4f2_part_0133 q29x4f2_part_0134 q29x4f2_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0137 : Tree := (.leaf [o29x5725, o29x5324,
   o29x5293])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0138 : Tree := (.leaf [o29x5324,o29x5293])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0139 : Tree := (.leaf [o29x5585])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0140 : Tree := (.leaf [o29x5748,o29x5725,o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0141 : Tree := (.split [o29x5482, o29x5489, o29x5798,
    o29x5834, o29x5888, o29x5436] q29x4f2_part_0137 q29x4f2_part_0138 q29x4f2_part_0139
    q29x4f2_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0142 : Tree := (.leaf [o29x5017, o29x5424, o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0143 : Tree := (.leaf [o29x5022,o29x5112,o29x5424])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0144 : Tree := (.leaf [o29x5489,o29x5017])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0145 : Tree := (.leaf [o29x5489,o29x5017,o29x5424])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0146 : Tree := (.split [o29x5482, o29x5725, o29x5798,
    o29x5834, o29x5324, o29x5889, o29x5436, o29x5684] q29x4f2_part_0142 q29x4f2_part_0143
    q29x4f2_part_0144 q29x4f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0147 : Tree := (.split [o29x5203, o29x5817, o29x5345,
    o29x5842, o29x5891, o29x5093, o29x5367, o29x5843,
   o29x5830, o29x5405, o29x5552, o29x5278, o29x5106, o29x5781, o29x4965, o29x5819, o29x5820,
   o29x5892, o29x5370, o29x5595, o29x5880, o29x5893, o29x5387, o29x5894, o29x5895, o29x5886,
   o29x5896, o29x5822, o29x5897, o29x5156, o29x5898, o29x5143, o29x5802] q29x4f2_part_0131
    q29x4f2_part_0136 q29x4f2_part_0141 q29x4f2_part_0146)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0148 : Tree := (.leaf [o29x5005, o29x5586, o29x4945,
    o29x4946, o29x5427,
   o29x4957, o29x4967])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0149 : Tree := (.leaf
    [o29x5005,o29x5203,o29x5336,o29x5100,o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0150 : Tree := (.leaf
    [o29x5005,o29x5586,o29x5725,o29x5553,o29x5844,o29x5906,o29x5469])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0151 : Tree := (.leaf
    [o29x5005,o29x5586,o29x5778,o29x5725,o29x4957,o29x5906])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0152 : Tree := (.split [o29x5006, o29x5207, o29x5007,
    o29x5777, o29x5093, o29x5016, o29x5178, o29x5830,
   o29x5025, o29x5104, o29x4962, o29x5733, o29x5041, o29x5254, o29x5123, o29x5881, o29x5066,
   o29x5360, o29x5074, o29x5341] q29x4f2_part_0148 q29x4f2_part_0149 q29x4f2_part_0150
    q29x4f2_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0153 : Tree := (.leaf [o29x5007, o29x5336,
   o29x5777, o29x5016, o29x5041])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0154 : Tree := (.leaf [o29x5336,o29x5112,o29x5041,o29x5195])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0155 : Tree := (.leaf [o29x5482,o29x5842])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0156 : Tree := (.leaf [o29x5842,o29x5777,o29x5016])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0157 : Tree := (.split [o29x5203, o29x5006, o29x5345,
    o29x5552, o29x5553, o29x5025, o29x5106, o29x5370,
   o29x5595, o29x5907, o29x5123, o29x5156, o29x5066, o29x5074] q29x4f2_part_0153 q29x4f2_part_0154
    q29x4f2_part_0155 q29x4f2_part_0156)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0158 : Tree := (.leaf [o29x5203, o29x5073, o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0159 : Tree := (.leaf [o29x5203,o29x5073,o29x5066])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0160 : Tree := (.leaf [o29x5203,o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0161 : Tree := (.leaf [o29x5586,o29x5577,o29x5912])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0162 : Tree := (.split [o29x5482, o29x5345, o29x5842,
    o29x5093, o29x5016, o29x5178, o29x5830, o29x5725,
   o29x5552, o29x5268, o29x5029, o29x5834, o29x5595, o29x5733, o29x5908, o29x5909, o29x5845,
   o29x5910, o29x5881, o29x5424, o29x5911, o29x5684] q29x4f2_part_0158 q29x4f2_part_0159
    q29x4f2_part_0160 q29x4f2_part_0161)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0163 : Tree := (.leaf [o29x5005, o29x5006, o29x5007,
   o29x5093, o29x5407, o29x5550])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0164 : Tree := (.leaf
    [o29x5482,o29x5207,o29x5007,o29x5073,o29x5595])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0165 : Tree := (.leaf
    [o29x5482,o29x5587,o29x5093,o29x5550,o29x5595,o29x5915])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0166 : Tree := (.leaf
    [o29x5482,o29x5007,o29x5587,o29x5550,o29x5603])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0167 : Tree := (.split [o29x5586, o29x5842, o29x5913,
    o29x5777, o29x5016, o29x5725, o29x5798, o29x5782,
   o29x5834, o29x5844, o29x5832, o29x5845, o29x5910, o29x5576, o29x5577, o29x5914, o29x5424,
   o29x5066, o29x5906, o29x5341, o29x5837, o29x5684] q29x4f2_part_0163 q29x4f2_part_0164
    q29x4f2_part_0165 q29x4f2_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0168 : Tree := (.split [o29x5817, o29x5008, o29x5884,
    o29x5013, o29x5014, o29x5901, o29x5137, o29x5374,
   o29x5017, o29x5843, o29x5020, o29x5779, o29x5022, o29x5797, o29x5405, o29x5198, o29x5818,
   o29x5030, o29x5781, o29x4965, o29x5902, o29x5819, o29x5820, o29x5056, o29x5885, o29x5883,
   o29x5811, o29x5831, o29x5846, o29x5040, o29x5903, o29x5886, o29x5806, o29x5787, o29x5788,
   o29x5822, o29x5899, o29x5675, o29x5828, o29x5196, o29x5127, o29x5823, o29x5436, o29x5841,
   o29x5904, o29x5158, o29x5833, o29x5824, o29x5905, o29x5134, o29x5796, o29x5143, o29x5071]
    q29x4f2_part_0152 q29x4f2_part_0157 q29x4f2_part_0162 q29x4f2_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0169 : Tree := (.split [o29x5092, o29x5099, o29x5309,
    o29x5204, o29x5010, o29x5305, o29x5371, o29x5397,
   o29x5838, o29x5052, o29x5208, o29x5366, o29x5363, o29x5150, o29x5815, o29x5368, o29x5814,
   o29x5783, o29x5362, o29x5247, o29x5033, o29x5155, o29x5398, o29x5270, o29x5356, o29x5146,
   o29x5821, o29x5871, o29x5061, o29x5872, o29x5314, o29x5873, o29x4986, o29x5835, o29x5358,
   o29x5359, o29x5825, o29x5853, o29x5874, o29x5836, o29x5199, o29x5875, o29x5094, o29x5876,
   o29x5877, o29x4993, o29x5878, o29x5399, o29x5200, o29x5807, o29x5048, o29x5879, o29x5075]
    q29x4f2_part_0105 q29x4f2_part_0126 q29x4f2_part_0147 q29x4f2_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0170 : Tree := (.leaf [o29x5150, o29x5605, o29x5056,
    o29x4986, o29x5066, o29x5837, o29x5134])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0171 : Tree := (.leaf
    [o29x5928,o29x5150,o29x5029,o29x5873,o29x4986,o29x5889,o29x5134])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0172 : Tree := (.leaf [o29x5929, o29x5722, o29x5543,
    o29x5489, o29x5928, o29x5150, o29x5609, o29x5702,
   o29x4986, o29x5930])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0173 : Tree := (.leaf
    [o29x5722,o29x5543,o29x5489,o29x5928,o29x5040,o29x5702,o29x5930,o29x5931])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0174 : Tree := (.split [o29x5587, o29x5137, o29x5208,
   o29x5016, o29x5669, o29x5493, o29x5198, o29x5814, o29x5030, o29x4965, o29x5362, o29x5811,
   o29x5821, o29x5787, o29x5094, o29x5927, o29x5067, o29x5068, o29x5075, o29x5143, o29x5071]
    q29x4f2_part_0170 q29x4f2_part_0171 q29x4f2_part_0172 q29x4f2_part_0173)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0175 : Tree := (.leaf [o29x5587, o29x5137, o29x5093,
    o29x5016,
   o29x5029, o29x5030, o29x5075])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0176 : Tree := (.leaf [o29x5203,o29x5542,o29x5562])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0177 : Tree := (.leaf [o29x5203,o29x5542,o29x5562])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0178 : Tree := (.leaf
    [o29x5587,o29x5137,o29x5016,o29x5030,o29x5522])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0179 : Tree := (.split [o29x5345, o29x5208, o29x5489,
    o29x5367, o29x5928, o29x5493, o29x5150, o29x5609,
   o29x5814, o29x4965, o29x5362, o29x5880, o29x5873, o29x4986, o29x5889, o29x5094, o29x5436,
   o29x4998, o29x5932, o29x5341, o29x5158] q29x4f2_part_0175 q29x4f2_part_0176 q29x4f2_part_0177
    q29x4f2_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0180 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0181 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0182 : Tree := (.split [o29x5586, o29x5204,
   o29x5913, o29x5305, o29x5013, o29x5371, o29x5397, o29x5923, o29x5891, o29x5366, o29x5374,
   o29x5017, o29x5924, o29x5843, o29x5355, o29x5779, o29x5797, o29x5818, o29x5780, o29x5781,
   o29x5819, o29x5820, o29x5501, o29x5603, o29x5831, o29x5832, o29x5925, o29x5061, o29x5788,
   o29x5835, o29x5577, o29x5359, o29x5836, o29x5199, o29x5914, o29x5823, o29x4993, o29x5200,
   o29x5926, o29x5824, o29x5796, o29x5912, o29x5802] q29x4f2_part_0174 q29x4f2_part_0179
    q29x4f2_part_0180 q29x4f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0183 : Tree := (.leaf [o29x5577])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0184 : Tree := (.leaf [o29x5896])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0185 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0186 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0187 : Tree := (.split [o29x5208, o29x5017, o29x5928,
    o29x5797, o29x5501, o29x5199, o29x5824] q29x4f2_part_0183 q29x4f2_part_0184 q29x4f2_part_0185
    q29x4f2_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0189 : Tree := (.leaf [o29x5585])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0190 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0191 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0192 : Tree := (.split
    [o29x5397,o29x5208,o29x5319,o29x5928,o29x4986,o29x5896] q29x4f2_part_0188 q29x4f2_part_0189
    q29x4f2_part_0190 q29x4f2_part_0191)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0193 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0194 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0195 : Tree := (.split [o29x5203, o29x5345, o29x5542,
    o29x5371, o29x5923, o29x5366, o29x5489, o29x5367,
   o29x5053, o29x5924, o29x5843, o29x5491, o29x5830, o29x5493, o29x5150, o29x5798, o29x5609,
   o29x5781, o29x5819, o29x5820, o29x5404, o29x5562, o29x5081, o29x5362, o29x5061, o29x5835,
   o29x5359, o29x5933, o29x5889, o29x5934, o29x5935, o29x5143, o29x5912, o29x5802] q29x4f2_part_0187
    q29x4f2_part_0192 q29x4f2_part_0193 q29x4f2_part_0194)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0196 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0197 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0198 : Tree := (.split [o29x5482, o29x5541, o29x5817,
    o29x5842, o29x5884, o29x5014, o29x5901, o29x5748,
   o29x5838, o29x5725, o29x5405, o29x5552, o29x5553, o29x5815, o29x5663, o29x5916, o29x5902,
   o29x5892, o29x5834, o29x5917, o29x5139, o29x5370, o29x5844, o29x5908, o29x5846, o29x5845,
   o29x5910, o29x5918, o29x5822, o29x5358, o29x5825, o29x5874, o29x5828, o29x5184, o29x5196,
   o29x5840, o29x5919, o29x5878, o29x5920, o29x5921, o29x5922] q29x4f2_part_0182 q29x4f2_part_0195
    q29x4f2_part_0196 q29x4f2_part_0197)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0199 : Tree := (.leaf [o29x5809, o29x5870,
   o29x5413, o29x5624, o29x5958, o29x5358, o29x5001, o29x5959, o29x5859, o29x5795])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0200 : Tree := (.leaf
    [o29x5818,o29x5413,o29x5958,o29x5358,o29x5001,o29x5859,o29x5795])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0201 : Tree := (.leaf
    [o29x5591,o29x5366,o29x5671,o29x5603,o29x5624,o29x5958])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0202 : Tree := (.leaf
    [o29x5479,o29x5006,o29x5413,o29x5671,o29x5624,o29x5960,o29x5959])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0203 : Tree := (.split [o29x5817, o29x5007, o29x5869,
    o29x5661, o29x5027, o29x5862,
   o29x5864, o29x5596, o29x5213, o29x5062, o29x5957, o29x5047] q29x4f2_part_0199 q29x4f2_part_0200
    q29x4f2_part_0201 q29x4f2_part_0202)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0204 : Tree := (.leaf [o29x5006, o29x5007, o29x5869,
    o29x5027, o29x5961, o29x5213, o29x5062,
   o29x5358, o29x5859, o29x5795])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0205 : Tree := (.leaf
    [o29x5006,o29x5007,o29x5027,o29x5961,o29x5056,o29x5358,o29x5859,o29x5795])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0206 : Tree := (.leaf [o29x5585,o29x5007,o29x5961,o29x5505])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0207 : Tree := (.leaf
    [o29x5007,o29x5869,o29x5027,o29x5505,o29x5062,o29x5958])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0208 : Tree := (.split [o29x5817, o29x5366, o29x5818,
    o29x5862, o29x5864, o29x5781, o29x5041, o29x5047,
   o29x5829] q29x4f2_part_0204 q29x4f2_part_0205 q29x4f2_part_0206 q29x4f2_part_0207)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0209 : Tree := (.leaf [o29x5591,o29x5596])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0210 : Tree := (.leaf [o29x5591,o29x5840])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0211 : Tree := (.leaf
    [o29x5488,o29x5591,o29x5493,o29x5962,o29x5596,o29x5840])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0212 : Tree := (.leaf [o29x5479])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0213 : Tree := (.split
    [o29x5585,o29x5817,o29x5604,o29x5862,o29x5671,o29x5505] q29x4f2_part_0209 q29x4f2_part_0210
    q29x4f2_part_0211 q29x4f2_part_0212)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0214 : Tree := (.leaf [o29x4941, o29x5692, o29x5781,
    o29x4966, o29x5965])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0215 : Tree := (.leaf [o29x5817,o29x5781])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0216 : Tree := (.leaf [o29x5585,o29x5622,o29x5817])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0217 : Tree := (.leaf [o29x5585,o29x5622,o29x5966,o29x5501])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0218 : Tree := (.split [o29x5479, o29x5591, o29x5869,
    o29x5015, o29x5661, o29x5027, o29x5671, o29x5603,
   o29x5505, o29x5596, o29x5963, o29x5062, o29x5624, o29x5958, o29x5964, o29x5959] q29x4f2_part_0214
    q29x4f2_part_0215 q29x4f2_part_0216 q29x4f2_part_0217)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0219 : Tree := (.split [o29x5005,
   o29x5863, o29x5949, o29x5723, o29x5096, o29x5623, o29x5543, o29x5544, o29x5777, o29x5014,
   o29x5371, o29x5016, o29x5778, o29x5810, o29x5804, o29x5019, o29x5020, o29x5726, o29x5555,
   o29x5950, o29x4963, o29x5951, o29x5848, o29x5031, o29x5461, o29x5952, o29x4964, o29x5091,
   o29x5605, o29x5193, o29x5693, o29x5431, o29x5811, o29x5785, o29x5953, o29x5402, o29x5868,
   o29x5849, o29x5114, o29x5060, o29x5702, o29x5787, o29x5954, o29x5743, o29x5852, o29x5126,
   o29x5875, o29x5045, o29x5196, o29x5626, o29x5854, o29x5865, o29x5955, o29x5808, o29x5048,
   o29x5131, o29x5197, o29x5866, o29x5746, o29x5721, o29x5956, o29x5075, o29x5069, o29x5801,
   o29x5860, o29x5071] q29x4f2_part_0203 q29x4f2_part_0208 q29x4f2_part_0213 q29x4f2_part_0218)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0220 : Tree := (.leaf [o29x5092, o29x5007, o29x5052,
    o29x4965,
   o29x5056, o29x5041, o29x5358])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0221 : Tree := (.leaf [o29x5585,o29x5092,o29x5604,o29x5821])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0222 : Tree := (.leaf [o29x5585,o29x5541,o29x5604])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0223 : Tree := (.leaf
    [o29x5585,o29x5949,o29x5604,o29x5390,o29x5031,o29x5953,o29x5047])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0224 : Tree := (.split [o29x5005, o29x5365, o29x5204,
    o29x5623, o29x5544, o29x5777, o29x5015,
   o29x5019, o29x5951, o29x5848, o29x5461, o29x4964, o29x5111, o29x5431, o29x5060, o29x5738,
   o29x5702, o29x4980, o29x5954, o29x5743, o29x5852, o29x5126, o29x5828, o29x5045, o29x5436,
   o29x5955, o29x5721, o29x5134, o29x5069] q29x4f2_part_0220 q29x4f2_part_0221 q29x4f2_part_0222
    q29x4f2_part_0223)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0225 : Tree := (.leaf [o29x5623,
   o29x5544, o29x5056, o29x5821, o29x5702, o29x5955, o29x5134])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0226 : Tree := (.leaf
    [o29x5363,o29x5843,o29x5056,o29x5844,o29x5821,o29x4986,o29x5836,o29x5134])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0227 : Tree := (.leaf [o29x5722, o29x5623, o29x5544,
    o29x5488, o29x5924, o29x5843, o29x5493, o29x5056,
   o29x5702, o29x5921])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0228 : Tree := (.leaf
    [o29x5585,o29x5604,o29x5623,o29x5544,o29x5488])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0229 : Tree := (.split [o29x5482, o29x5092, o29x5204,
    o29x5587, o29x5305, o29x5777, o29x5137, o29x5838,
   o29x5052, o29x5725, o29x5022, o29x4965, o29x5902, o29x5831, o29x5846, o29x5061, o29x5845,
   o29x5359, o29x5828, o29x5045, o29x5197, o29x5067, o29x5143, o29x5973] q29x4f2_part_0225
    q29x4f2_part_0226 q29x4f2_part_0227 q29x4f2_part_0228)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0230 : Tree := (.leaf [o29x5671])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0231 : Tree := (.leaf [o29x5924,o29x5928])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0232 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0233 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0234 : Tree := (.split [o29x5585, o29x5482, o29x5541,
    o29x5604, o29x5722, o29x5204, o29x5587, o29x5623,
   o29x5544, o29x5488, o29x5499, o29x5908, o29x5045] q29x4f2_part_0230 q29x4f2_part_0231
    q29x4f2_part_0232 q29x4f2_part_0233)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0235 : Tree := (.leaf [o29x5365, o29x5949, o29x5488,
   o29x5031])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0236 : Tree := (.leaf [o29x5541,o29x5488])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0237 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0238 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0239 : Tree := (.split [o29x5585, o29x5005, o29x5604,
    o29x5587, o29x5623, o29x5544, o29x5777, o29x5019,
   o29x5725, o29x5493, o29x5390, o29x5848, o29x4964, o29x5499, o29x5693, o29x5671, o29x5505,
   o29x5953, o29x5849, o29x5045, o29x5840, o29x5626] q29x4f2_part_0235 q29x4f2_part_0236
    q29x4f2_part_0237 q29x4f2_part_0238)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0240 : Tree := (.split [o29x5223, o29x5817, o29x5842,
    o29x5723, o29x5096, o29x5901, o29x5371, o29x5366,
   o29x5016, o29x5017, o29x5847, o29x5211, o29x5818, o29x5961, o29x4963, o29x5781, o29x5605,
   o29x5501, o29x5834, o29x5370, o29x5603, o29x5811, o29x5035, o29x5967, o29x5785, o29x5402,
   o29x5787, o29x5968, o29x5969, o29x5393, o29x5822, o29x5970, o29x5196, o29x5857, o29x5823,
   o29x5200, o29x5927, o29x5971, o29x5972, o29x5746, o29x5794, o29x5956, o29x5796, o29x5075,
   o29x5071] q29x4f2_part_0224 q29x4f2_part_0229 q29x4f2_part_0234 q29x4f2_part_0239)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0241 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0242 : Tree := (.leaf [o29x5481])
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0243 : Tree := (.split [o29x5586, o29x5008, o29x5913,
    o29x5013, o29x5397, o29x5748, o29x5208, o29x5826,
   o29x5374, o29x5669, o29x5592, o29x5407, o29x5779, o29x5550, o29x4955, o29x5798, o29x5023,
   o29x5936, o29x5554, o29x5198, o29x5815, o29x5780, o29x5030, o29x5593, o29x5819, o29x5782,
   o29x5139, o29x5883, o29x5937, o29x5938, o29x5861, o29x5939, o29x5058, o29x5141, o29x5850,
   o29x5940, o29x5832, o29x5233, o29x5040, o29x5357, o29x5941, o29x5742, o29x5788, o29x5790,
   o29x5118, o29x5122, o29x5577, o29x5942, o29x5943, o29x5944, o29x5066, o29x5858, o29x5220,
   o29x5945, o29x5946, o29x5068, o29x5867, o29x5682, o29x5947, o29x5948] q29x4f2_part_0219
    q29x4f2_part_0240 q29x4f2_part_0241 q29x4f2_part_0242)
/-- Generated certificate helper. -/
noncomputable def q29x4f2_part_0244 : Tree := (.split [] q29x4f2_part_0084 q29x4f2_part_0169
    q29x4f2_part_0198 q29x4f2_part_0243)

/-- Generated certificate tree. -/
noncomputable def q29x4f2 : Tree := q29x4f2_part_0244
theorem okq29x4f2 : (covered 29 dirs29 (2, 1, 4) (0, 1, 0) (1, 0, 1) q29x4f2 |||
  (sunMask% [
      "22z27/1z24/8z398/12z21/40012z512/2z174/10a8600074300002101z17/d8c0021800c60000",
      "0003000202z10/80002z482/8z325/2192z41/200000000e084110402z479/4022z24/11z31/4z",
      "142/c40392a329c94219cb4z17/462500048z11/101100248000000248928b40001a002z443/1z",
      "327/2c4z55/20000001100020000000001z502/8z68/88z35/1z70/1c37018z30/184e03423000",
      "23z21/808a0000030020100cz135/8008z29/8z281/2z52/220000000118z14/4z155/4z67/880",
      "0004z15/401z51/451z16/44z11/1944000820000008804z497/184040000000010808101z13/4",
      "1z79/2z41/4z19/2100c000cc78z23/131e006z12/410002z17/8z193/10040008z57/134z62/6",
      "80000282201z167/202z30/2004z18/4z215/21z42/4020000000033z20/1000000000142004z4",
      "53/141z73/808z12/2080004z74/1z21/2000002z14/100404z21/4z28/84z20/202z14/2z42/2",
      "z80/2001z73/808z14/8z33/8z22/20000200001z177/c2001z13/1z16/20000810008z20/4z24",
      "7/8z11/2124z38/9z21/90800000002100000004z447/10808z72/404z14/4z25/100000800000",
      "000484z34/108z11/8z28/50060800000000010cd02z10/2z25/668z18/1340890000000010040",
      "00004z240/a08z11/1z15/2280800000104000000002020000000002c008000001840004z13/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
