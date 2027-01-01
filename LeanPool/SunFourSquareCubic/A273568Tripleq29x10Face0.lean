/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x10 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x10f0` for the tripleq29x10face0 case. -/
noncomputable def q29x10f0_part_0000 : Tree := (.leaf [o29x9359, o29x6099, o29x9304])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0001 : Tree := (.leaf [o29x8996,o29x9635,o29x9304])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0002 : Tree := (.leaf [o29x9359,o29x9108,o29x5918,o29x9304])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0003 : Tree := (.leaf [o29x5080,o29x9635])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0004 : Tree := (.split [o29x9223, o29x9332, o29x9431,
    o29x5062, o29x5956, o29x5796, o29x5069,
    o29x9396] q29x10f0_part_0000 q29x10f0_part_0001 q29x10f0_part_0002 q29x10f0_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0005 : Tree := (.leaf [o29x8982])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0006 : Tree := (.leaf [o29x8982,o29x8986,o29x8992])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0007 : Tree := (.leaf [o29x8982,o29x8992,o29x9138])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0008 : Tree := (.leaf [o29x8982,o29x9001])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0009 : Tree := (.split
    [o29x8983,o29x8985,o29x5336,o29x9049,o29x5091] q29x10f0_part_0005 q29x10f0_part_0006
    q29x10f0_part_0007 q29x10f0_part_0008)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0010 : Tree := (.leaf [o29x9359, o29x9108,
   o29x9332, o29x9431, o29x5062, o29x9636])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0011 : Tree := (.leaf
    [o29x8985,o29x9108,o29x9008,o29x5091,o29x9636,o29x9398,o29x9002])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0012 : Tree := (.leaf
    [o29x5092,o29x8985,o29x9359,o29x9008,o29x9398,o29x9002])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0013 : Tree := (.leaf [o29x8985,o29x5091,o29x5062,o29x9398])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0014 : Tree := (.split [o29x5336, o29x8998, o29x9133,
    o29x5122, o29x9138, o29x5069] q29x10f0_part_0010 q29x10f0_part_0011 q29x10f0_part_0012
    q29x10f0_part_0013)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0015 : Tree := (.leaf [o29x5080,o29x9635,o29x9001,o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0016 : Tree := (.split [o29x8978, o29x5005, o29x9156,
    o29x5008, o29x5009,
    o29x9005, o29x5144, o29x8979, o29x5778, o29x9276, o29x8980, o29x5019, o29x5021, o29x5022,
    o29x5023, o29x5025, o29x5026, o29x9441, o29x8991, o29x5781, o29x9009, o29x9173, o29x9388,
    o29x9407, o29x5787, o29x5954, o29x9576, o29x5118, o29x9279, o29x9469, o29x5121, o29x5358,
    o29x5123, o29x8994, o29x9342, o29x9012, o29x9439, o29x9118, o29x5047, o29x9068, o29x9634,
    o29x5051] q29x10f0_part_0004 q29x10f0_part_0009 q29x10f0_part_0014 q29x10f0_part_0015)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0017 : Tree := (.leaf [o29x5009, o29x8998, o29x5019,
    o29x5025,
   o29x5145, o29x5047])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0018 : Tree := (.leaf
    [o29x5412,o29x5148,o29x8998,o29x9002,o29x5167,o29x5047])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0019 : Tree := (.leaf [o29x8998,o29x5025,o29x5145,o29x9002])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0020 : Tree := (.leaf [o29x5009,o29x5412,o29x5019,o29x9001])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0021 : Tree := (.split [o29x8978,
   o29x9156, o29x5008, o29x8996, o29x8979] q29x10f0_part_0017 q29x10f0_part_0018 q29x10f0_part_0019
    q29x10f0_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0022 : Tree := (.leaf [o29x5008, o29x9005, o29x5013,
    o29x8998,
   o29x8999, o29x9389, o29x5046])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0023 : Tree := (.leaf [o29x9213,o29x9023,o29x5025,o29x9638])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0024 : Tree := (.leaf
    [o29x5008,o29x9005,o29x9213,o29x8998,o29x9023,o29x5025,o29x9389,o29x9002])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0025 : Tree := (.leaf
    [o29x5008,o29x5021,o29x9023,o29x9001,o29x9638])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0026 : Tree := (.split [o29x5412, o29x5334, o29x5148,
    o29x9007, o29x9216, o29x8997, o29x5155, o29x5182,
   o29x5097, o29x5167, o29x9506, o29x9530] q29x10f0_part_0022 q29x10f0_part_0023 q29x10f0_part_0024
    q29x10f0_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0027 : Tree := (.leaf [o29x8978, o29x9156, o29x5358])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0028 : Tree := (.leaf
    [o29x5412,o29x5334,o29x5148,o29x8997,o29x9034,o29x9530])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0029 : Tree := (.leaf
    [o29x8978,o29x9156,o29x5148,o29x5358,o29x9034,o29x6152])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0030 : Tree := (.leaf
    [o29x5412,o29x5334,o29x8996,o29x5148,o29x5021,o29x5046,o29x6152])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0031 : Tree := (.split [o29x5008, o29x9005, o29x5013,
    o29x8998, o29x5025, o29x9007, o29x8999, o29x9211,
   o29x5036, o29x5182, o29x9389, o29x5065, o29x9002] q29x10f0_part_0027 q29x10f0_part_0028
    q29x10f0_part_0029 q29x10f0_part_0030)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0032 : Tree := (.leaf [o29x5009,
   o29x5013, o29x9211, o29x5160])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0033 : Tree := (.leaf
    [o29x5009,o29x9023,o29x5182,o29x9506,o29x9530])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0034 : Tree := (.leaf [o29x5013,o29x9211,o29x5182,o29x9389])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0035 : Tree := (.leaf [o29x5009,o29x5013,o29x9506])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0036 : Tree := (.split [o29x5008, o29x9005, o29x5412,
    o29x5334, o29x8996, o29x8979, o29x5019, o29x5021,
   o29x5180, o29x8999, o29x9216, o29x9001, o29x5167, o29x5046, o29x5047] q29x10f0_part_0032
    q29x10f0_part_0033 q29x10f0_part_0034 q29x10f0_part_0035)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0037 : Tree := (.split [o29x8983, o29x8984, o29x8982,
    o29x8985, o29x8986, o29x5336, o29x5100, o29x8987,
   o29x5101, o29x8980, o29x8988, o29x9064, o29x5278, o29x5105, o29x8989, o29x5106, o29x8990,
   o29x6042, o29x8991, o29x9008, o29x8992, o29x5088, o29x5091, o29x5112, o29x5033, o29x8993,
   o29x5035, o29x5115, o29x5117, o29x9637, o29x5122, o29x5123, o29x5124, o29x8994, o29x5989,
   o29x5257, o29x5217, o29x5130, o29x5131, o29x5222, o29x5079, o29x9634] q29x10f0_part_0021
    q29x10f0_part_0026 q29x10f0_part_0031 q29x10f0_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0038 : Tree := (.leaf [o29x5009, o29x9359, o29x9398,
    o29x5069])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0039 : Tree := (.leaf [o29x8983])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0040 : Tree := (.leaf [o29x9077,o29x9359,o29x9398,o29x9034])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0041 : Tree := (.leaf [o29x5009,o29x9068])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0042 : Tree := (.split [o29x5005, o29x5092, o29x5144,
    o29x9276, o29x8980,
   o29x5023, o29x8991, o29x5786, o29x9407, o29x5787, o29x9279, o29x9469, o29x9342, o29x9012]
    q29x10f0_part_0038 q29x10f0_part_0039 q29x10f0_part_0040 q29x10f0_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0043 : Tree := (.leaf [o29x5005, o29x5092, o29x8983,
    o29x9034])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0044 : Tree := (.leaf
    [o29x5203,o29x5324,o29x6156,o29x9279,o29x9469,o29x5124,o29x6183])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0045 : Tree := (.leaf
    [o29x5005,o29x5203,o29x5092,o29x9077,o29x9069,o29x5324,o29x6183,o29x5796])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0046 : Tree := (.leaf [o29x8983,o29x8982,o29x9340,o29x5124])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0047 : Tree := (.split [o29x8986, o29x8980, o29x5106,
    o29x8991, o29x5091, o29x9533, o29x9636, o29x9639,
   o29x5133] q29x10f0_part_0043 q29x10f0_part_0044 q29x10f0_part_0045 q29x10f0_part_0046)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0048 : Tree := (.leaf [o29x5207, o29x9359, o29x8980,
    o29x5023, o29x9469, o29x9401])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0049 : Tree := (.leaf
    [o29x5203,o29x9069,o29x8986,o29x8980,o29x5324,o29x6183,o29x9639])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0050 : Tree := (.leaf
    [o29x5203,o29x9069,o29x5923,o29x5383,o29x5815,o29x6183])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0051 : Tree := (.leaf
    [o29x8980,o29x8991,o29x9279,o29x9469,o29x5124,o29x9012])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0052 : Tree := (.split [o29x5005, o29x5092, o29x9077,
    o29x9276, o29x5320, o29x9157, o29x9533, o29x9034,
   o29x9342] q29x10f0_part_0048 q29x10f0_part_0049 q29x10f0_part_0050 q29x10f0_part_0051)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0053 : Tree := (.leaf [o29x5009, o29x5954, o29x9636,
    o29x9342])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0054 : Tree := (.leaf [o29x8982,o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0055 : Tree := (.leaf [o29x5005,o29x9636,o29x9342])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0056 : Tree := (.leaf [o29x8982,o29x5009,o29x5047])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0057 : Tree := (.split [o29x8983, o29x9223, o29x5144,
    o29x5023, o29x5145, o29x8991, o29x5091, o29x9012,
   o29x9640, o29x9641] q29x10f0_part_0053 q29x10f0_part_0054 q29x10f0_part_0055 q29x10f0_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0058 : Tree := (.split [o29x8978, o29x9156, o29x8985,
    o29x5008, o29x9005, o29x5336, o29x8998, o29x9064,
   o29x5025, o29x8989, o29x9007, o29x9441, o29x8999, o29x9008, o29x8992, o29x5781, o29x9128,
   o29x9009, o29x9388, o29x5357, o29x9389, o29x5872, o29x9061, o29x9576, o29x9637, o29x5065,
   o29x9133, o29x5358, o29x5122, o29x5123, o29x9002, o29x8994, o29x9138, o29x9439, o29x6159,
   o29x9577, o29x9634, o29x5051] q29x10f0_part_0042 q29x10f0_part_0047 q29x10f0_part_0052
    q29x10f0_part_0057)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0059 : Tree := (.leaf [o29x8978, o29x5080,
   o29x9635, o29x9634, o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0060 : Tree := (.leaf [o29x8978, o29x5080, o29x9635,
   o29x9634])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0061 : Tree := (.leaf [o29x5336,o29x5088,o29x8994,o29x5257])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0062 : Tree := (.leaf
    [o29x5336,o29x5023,o29x5088,o29x9211,o29x8994,o29x5257,o29x9634])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0063 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0064 : Tree := (.split [o29x9123, o29x8986, o29x5412,
    o29x5013, o29x5076, o29x9006, o29x5226, o29x6042,
   o29x5244, o29x8992, o29x5227, o29x5058, o29x5123] q29x10f0_part_0060 q29x10f0_part_0061
    q29x10f0_part_0062 q29x10f0_part_0063)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0065 : Tree := (.leaf [o29x9276])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0066 : Tree := (.leaf [o29x5412,o29x8992,o29x9637])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0067 : Tree := (.leaf [o29x9276,o29x8992,o29x9637])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0068 : Tree := (.leaf [o29x5080,o29x9635])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0069 : Tree := (.split [o29x8978, o29x8986, o29x5336,
    o29x5025, o29x5145, o29x5123, o29x8994, o29x5257,
   o29x9634] q29x10f0_part_0065 q29x10f0_part_0066 q29x10f0_part_0067 q29x10f0_part_0068)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0070 : Tree := (.leaf [o29x8978, o29x9305])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0071 : Tree := (.leaf [o29x9305,o29x5037])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0072 : Tree := (.leaf [o29x8978,o29x9634])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0073 : Tree := (.leaf [o29x8978,o29x9305])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0074 : Tree := (.split [o29x5080, o29x5223, o29x8986,
    o29x5412, o29x5013, o29x5076, o29x9635, o29x5023] q29x10f0_part_0070 q29x10f0_part_0071
    q29x10f0_part_0072 q29x10f0_part_0073)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0075 : Tree := (.split [o29x8983, o29x8984, o29x8982,
    o29x8985, o29x9308, o29x5009, o29x9005, o29x5334,
   o29x5100, o29x5012, o29x8996, o29x9223, o29x8987, o29x8979, o29x8980, o29x5019, o29x5021,
   o29x9064, o29x5105, o29x8989, o29x5026, o29x9049, o29x8999, o29x8991, o29x5091, o29x9173,
   o29x9584, o29x8993, o29x5035, o29x9001, o29x9061, o29x9225, o29x9011, o29x5124, o29x9012,
   o29x5989, o29x5217, o29x5046, o29x5047, o29x5222, o29x5070] q29x10f0_part_0059 q29x10f0_part_0064
    q29x10f0_part_0069 q29x10f0_part_0074)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0076 : Tree := (.split [o29x4940, o29x8939, o29x5411,
    o29x4943, o29x4944, o29x8940, o29x8941,
    o29x8942, o29x4946, o29x8943, o29x8944, o29x8945, o29x4952, o29x4953, o29x4955, o29x4958,
    o29x8946, o29x8947, o29x8949, o29x8950, o29x4965, o29x5966, o29x4967, o29x8952, o29x5293,
    o29x4969, o29x4970, o29x8953, o29x8954, o29x8955, o29x4973, o29x5419, o29x5466, o29x4975,
    o29x4978, o29x6114, o29x9575, o29x8960, o29x5393, o29x4986, o29x8961, o29x8962, o29x8963,
    o29x4988, o29x8965, o29x8966, o29x8967, o29x4989, o29x8968, o29x8969, o29x4990, o29x6135,
    o29x4992, o29x4993, o29x4994, o29x8970, o29x8971, o29x9633, o29x8972, o29x5000, o29x5001,
    o29x5002, o29x5003, o29x5004] q29x10f0_part_0016 q29x10f0_part_0037 q29x10f0_part_0058
    q29x10f0_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0077 : Tree := (.leaf [o29x8941,
   o29x4946, o29x8944, o29x9064, o29x5369, o29x9065, o29x8949, o29x5091, o29x8994, o29x9638,
   o29x9066, o29x8973, o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0078 : Tree := (.leaf
    [o29x9069,o29x9065,o29x9644,o29x9072,o29x5932,o29x9066])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0079 : Tree := (.leaf
    [o29x5203,o29x9069,o29x9064,o29x9145,o29x9644,o29x9072,o29x5324,o29x9130,o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0080 : Tree := (.leaf
    [o29x5294,o29x5285,o29x8944,o29x9644,o29x5091,o29x9068,o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0081 : Tree := (.split [o29x4944, o29x8942,
   o29x9213, o29x8980, o29x5179, o29x5025, o29x9181, o29x5278, o29x9060, o29x5105, o29x8989,
   o29x9216, o29x5164, o29x8997, o29x9643, o29x5228, o29x4975, o29x9575, o29x9468, o29x8966,
   o29x5124, o29x5217, o29x9506, o29x5135, o29x5070, o29x6152, o29x9063] q29x10f0_part_0077
    q29x10f0_part_0078 q29x10f0_part_0079 q29x10f0_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0082 : Tree := (.leaf [o29x5203, o29x5100, o29x5105,
    o29x5164, o29x9204, o29x5776, o29x5135,
   o29x9063])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0083 : Tree := (.leaf
    [o29x5203,o29x5316,o29x5302,o29x9077,o29x5317,o29x9553,o29x5164,o29x5328])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0084 : Tree := (.leaf [o29x5203, o29x5316, o29x5318,
    o29x9553, o29x9082, o29x5164, o29x9204, o29x5123,
   o29x5328, o29x9105, o29x9063])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0085 : Tree := (.leaf [o29x5294,o29x8980])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0086 : Tree := (.split [o29x9069, o29x5298, o29x9070,
    o29x9071, o29x5179, o29x5025, o29x9060, o29x5306,
   o29x6068, o29x5369, o29x9067, o29x9065, o29x9216, o29x8997, o29x5440, o29x5610, o29x5324,
   o29x9073, o29x5228, o29x5290, o29x6061, o29x9645, o29x5169, o29x5459, o29x9506, o29x9066,
   o29x5380] q29x10f0_part_0082 q29x10f0_part_0083 q29x10f0_part_0084 q29x10f0_part_0085)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0087 : Tree := (.leaf [o29x9064,
   o29x9145, o29x9216, o29x5164, o29x8997, o29x9130, o29x5785, o29x4975, o29x8966, o29x5459,
   o29x9506, o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0088 : Tree := (.leaf [o29x5318, o29x5179, o29x9145,
    o29x9216, o29x8997, o29x9130, o29x5785, o29x5169,
   o29x5459, o29x9506, o29x6028, o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0089 : Tree := (.leaf
    [o29x5318,o29x9144,o29x9145,o29x9130,o29x5785,o29x4975,o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0090 : Tree := (.leaf [o29x5179, o29x9216, o29x5164,
    o29x8997, o29x5642, o29x4975, o29x5169, o29x5459,
   o29x9506, o29x5070])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0091 : Tree := (.split [o29x5203, o29x9069, o29x8942,
    o29x5100, o29x5285, o29x5363, o29x9082, o29x5025,
   o29x9181, o29x5278, o29x5306, o29x5105, o29x8989, o29x5369, o29x9067, o29x9204, o29x5324,
   o29x9643, o29x9194, o29x5228, o29x9066, o29x5380, o29x5135, o29x9063] q29x10f0_part_0087
    q29x10f0_part_0088 q29x10f0_part_0089 q29x10f0_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0092 : Tree := (.leaf [o29x5452, o29x4944, o29x8944,
    o29x9213, o29x5025, o29x5091, o29x9068, o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0093 : Tree := (.leaf
    [o29x5452,o29x5298,o29x4946,o29x9070,o29x9213,o29x5025,o29x9068,o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0094 : Tree := (.leaf
    [o29x4946,o29x9213,o29x5025,o29x9065,o29x4975,o29x9066])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0095 : Tree := (.leaf
    [o29x5452,o29x4944,o29x8944,o29x5091,o29x9068])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0096 : Tree := (.split [o29x5294, o29x5285, o29x9071,
    o29x8980, o29x5179, o29x9060, o29x5369, o29x9216,
   o29x9644, o29x8997, o29x9224, o29x9645, o29x5459, o29x9506, o29x5070, o29x9063]
    q29x10f0_part_0092 q29x10f0_part_0093 q29x10f0_part_0094 q29x10f0_part_0095)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0097 : Tree := (.split [o29x4940, o29x8982, o29x8939,
    o29x4943, o29x8985, o29x8986, o29x5412, o29x8940,
   o29x5334, o29x5267, o29x8987, o29x5101, o29x8988, o29x9046, o29x5102, o29x9047, o29x5106,
   o29x8990, o29x8991, o29x9008, o29x5088, o29x5112, o29x5270, o29x9050, o29x8993, o29x5182,
   o29x9642, o29x5097, o29x9052, o29x5115, o29x9637, o29x5156, o29x9054, o29x9583, o29x9055,
   o29x9057, o29x9174, o29x5130, o29x9059, o29x8977, o29x5004] q29x10f0_part_0081 q29x10f0_part_0086
    q29x10f0_part_0091 q29x10f0_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0098 : Tree := (.leaf [o29x5102])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0099 : Tree := (.leaf [o29x9099,o29x5524,o29x9472])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0100 : Tree := (.leaf [o29x9082,o29x6149])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0101 : Tree := (.leaf [o29x5294,o29x5452,o29x9099,o29x9472])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0102 : Tree := (.split [o29x8982, o29x4943, o29x9077,
    o29x9069,
   o29x9101, o29x8988, o29x9093, o29x9418, o29x8997, o29x5564, o29x9647, o29x5156, o29x9174]
    q29x10f0_part_0098 q29x10f0_part_0099 q29x10f0_part_0100 q29x10f0_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0103 : Tree := (.leaf [o29x9174])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0104 : Tree := (.leaf [o29x9329])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0105 : Tree := (.leaf [o29x9329,o29x9082,o29x9174])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0106 : Tree := (.leaf [o29x5294,o29x5512])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0107 : Tree := (.split [o29x8982, o29x9077, o29x9069,
    o29x9101, o29x8988, o29x9093, o29x9099, o29x9418,
   o29x5564, o29x9002, o29x5524, o29x9472, o29x6149, o29x5660, o29x9648] q29x10f0_part_0103
    q29x10f0_part_0104 q29x10f0_part_0105 q29x10f0_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0108 : Tree := (.leaf [o29x8982, o29x8988, o29x9647,
    o29x5156])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0109 : Tree := (.leaf [o29x9099,o29x9472,o29x9648])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0110 : Tree := (.leaf [o29x9046,o29x9650,o29x5156,o29x9648])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0111 : Tree := (.leaf
    [o29x8982,o29x8988,o29x9099,o29x9472,o29x9648])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0112 : Tree := (.split [o29x9329, o29x9077, o29x9069,
    o29x9101, o29x9082, o29x9093, o29x5564, o29x9649,
   o29x9002, o29x6149, o29x9174, o29x5275] q29x10f0_part_0108 q29x10f0_part_0109 q29x10f0_part_0110
    q29x10f0_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0113 : Tree := (.leaf [o29x9647, o29x5156, o29x9174])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0114 : Tree := (.leaf [o29x9522,o29x9100,o29x5512])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0115 : Tree := (.leaf [o29x9093,o29x9174])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0116 : Tree := (.leaf
    [o29x8980,o29x4952,o29x5618,o29x9100,o29x5512])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0117 : Tree := (.split [o29x5294, o29x4943, o29x9077,
    o29x5452, o29x9101, o29x8988, o29x5760, o29x9099,
   o29x8997, o29x5564, o29x9472, o29x5660] q29x10f0_part_0113 q29x10f0_part_0114 q29x10f0_part_0115
    q29x10f0_part_0116)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0118 : Tree := (.split [o29x5316, o29x5302, o29x8939,
    o29x8985, o29x5317, o29x9084, o29x5186, o29x8940,
   o29x4946, o29x9070, o29x5318, o29x9085, o29x5267, o29x8987, o29x9086, o29x5101, o29x9071,
   o29x5975, o29x9078, o29x9119, o29x5303, o29x9553, o29x9087, o29x5337, o29x9067, o29x5322,
   o29x5980, o29x9008, o29x5299, o29x5088, o29x9204, o29x5610, o29x5324, o29x5456, o29x9612,
   o29x5182, o29x9463, o29x9088, o29x9642, o29x9112, o29x5642, o29x5097, o29x6171, o29x5290,
   o29x5462, o29x9486, o29x5169, o29x5459, o29x9506, o29x9210, o29x9646, o29x9090, o29x6043,
   o29x9091, o29x5312, o29x9092, o29x5380] q29x10f0_part_0102 q29x10f0_part_0107 q29x10f0_part_0112
    q29x10f0_part_0117)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0119 : Tree := (.leaf [o29x4943, o29x4953, o29x9067,
    o29x8952, o29x9210])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0120 : Tree := (.leaf
    [o29x5316,o29x9553,o29x5456,o29x9112,o29x5459,o29x9210,o29x9113])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0121 : Tree := (.leaf [o29x9107,o29x9553,o29x9612,o29x5459])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0122 : Tree := (.leaf [o29x5316, o29x4943, o29x5412,
    o29x5334, o29x8988, o29x5179, o29x9553, o29x9112,
   o29x5459, o29x9210])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0123 : Tree := (.split [o29x5203, o29x8987,
   o29x5346, o29x5102, o29x9144, o29x9181, o29x5278, o29x5105, o29x5384, o29x9130, o29x5217]
    q29x10f0_part_0119 q29x10f0_part_0120 q29x10f0_part_0121 q29x10f0_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0124 : Tree := (.leaf [o29x5203, o29x9210])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0125 : Tree := (.leaf
    [o29x5975,o29x5184,o29x9179,o29x9210,o29x9648])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0126 : Tree := (.leaf [o29x5203])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0127 : Tree := (.leaf [o29x5975,o29x5184,o29x9179,o29x9210])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0128 : Tree := (.split [o29x5316, o29x9329, o29x5302,
    o29x5317, o29x9144, o29x9650, o29x5980, o29x9418,
   o29x6002, o29x5610, o29x5456, o29x9612, o29x9088, o29x5290, o29x5459, o29x9506, o29x9646,
   o29x9092] q29x10f0_part_0124 q29x10f0_part_0125 q29x10f0_part_0126 q29x10f0_part_0127)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0129 : Tree := (.leaf [o29x9193, o29x9161, o29x5392])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0130 : Tree := (.leaf [o29x5929,o29x9329,o29x9616,o29x9418])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0131 : Tree := (.leaf [o29x5929,o29x9329,o29x9616,o29x9443])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0132 : Tree := (.leaf [o29x9329,o29x5317])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0133 : Tree := (.split [o29x5203, o29x9107, o29x5346,
    o29x9108, o29x5102, o29x9144, o29x9553, o29x5278,
   o29x5105, o29x5384, o29x9130, o29x9612, o29x9088, o29x9606, o29x5933, o29x5459, o29x9506]
    q29x10f0_part_0129 q29x10f0_part_0130 q29x10f0_part_0131 q29x10f0_part_0132)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0134 : Tree := (.leaf [o29x5203, o29x4943, o29x5334,
    o29x8997, o29x5169, o29x9063])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0135 : Tree := (.leaf [o29x9144,o29x9418,o29x9088])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0136 : Tree := (.leaf [o29x5203,o29x9144,o29x9088])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0137 : Tree := (.leaf [o29x4943,o29x5334,o29x8997,o29x5169])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0138 : Tree := (.split [o29x5316, o29x8982, o29x5302,
    o29x5412, o29x5346, o29x8988, o29x5179, o29x5102,
   o29x9553, o29x9067, o29x5322, o29x8991, o29x5299, o29x5610, o29x5290, o29x5459, o29x9506,
   o29x9210, o29x5352] q29x10f0_part_0134 q29x10f0_part_0135 q29x10f0_part_0136 q29x10f0_part_0137)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0139 : Tree := (.split [o29x8939, o29x8985, o29x9069,
    o29x5298, o29x8986, o29x9101, o29x5310, o29x5318,
   o29x5267, o29x5101, o29x9071, o29x9078, o29x9046, o29x9047, o29x9082, o29x9087, o29x5306,
   o29x6068, o29x5106, o29x8990, o29x5369, o29x5337, o29x9065, o29x9093, o29x9103, o29x9008,
   o29x5088, o29x9204, o29x5112, o29x5324, o29x9643, o29x5999, o29x9647, o29x5036, o29x5182,
   o29x9194, o29x9642, o29x9651, o29x6171, o29x5340, o29x9083, o29x9649, o29x5123, o29x5462,
   o29x5156, o29x9054, o29x9583, o29x5328, o29x9174, o29x5159, o29x5932, o29x5275, o29x9090,
   o29x9066, o29x9059, o29x9105, o29x8977, o29x9094, o29x9081] q29x10f0_part_0123 q29x10f0_part_0128
    q29x10f0_part_0133 q29x10f0_part_0138)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0140 : Tree := (.leaf [o29x8944, o29x5021, o29x9008,
    o29x5091,
   o29x9117, o29x5156, o29x5458])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0141 : Tree := (.leaf
    [o29x9078,o29x9008,o29x9117,o29x5156,o29x5458,o29x9486,o29x9472,o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0142 : Tree := (.leaf [o29x5025,o29x9008,o29x5156,o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0143 : Tree := (.leaf
    [o29x8944,o29x5021,o29x6003,o29x9117,o29x5458,o29x9486,o29x9004])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0144 : Tree := (.split [o29x8939, o29x9075, o29x5102,
    o29x5106,
   o29x9647, o29x9136, o29x9068, o29x9059] q29x10f0_part_0140 q29x10f0_part_0141 q29x10f0_part_0142
    q29x10f0_part_0143)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0145 : Tree := (.leaf [o29x8939, o29x5317,
   o29x9008, o29x9647, o29x5156, o29x5275])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0146 : Tree := (.leaf
    [o29x8939,o29x5317,o29x9652,o29x9008,o29x9463,o29x9162,o29x5156,o29x5275,o29x9090])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0147 : Tree := (.leaf
    [o29x8939,o29x5317,o29x9008,o29x9647,o29x9463,o29x9162,o29x5156,o29x5275,o29x9090])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0148 : Tree := (.leaf
    [o29x5317,o29x9652,o29x5105,o29x9647,o29x9463,o29x5512])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0149 : Tree := (.split [o29x4946, o29x9086, o29x9078,
    o29x5618, o29x9099, o29x6003, o29x9117, o29x5458,
   o29x9486, o29x9472, o29x5533, o29x5660, o29x5003, o29x5380] q29x10f0_part_0145 q29x10f0_part_0146
    q29x10f0_part_0147 q29x10f0_part_0148)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0150 : Tree := (.leaf [o29x9069, o29x9075, o29x9065])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0151 : Tree := (.leaf
    [o29x9077,o29x5317,o29x9069,o29x9099,o29x5324,o29x9472])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0152 : Tree := (.leaf [o29x9077,o29x5317,o29x9069,o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0153 : Tree := (.leaf
    [o29x9075,o29x9086,o29x9117,o29x5458,o29x9472])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0154 : Tree := (.split [o29x8939, o29x4946, o29x9078,
    o29x5102, o29x9008, o29x9647, o29x5156, o29x9486,
   o29x5275, o29x6039, o29x5380] q29x10f0_part_0150 q29x10f0_part_0151 q29x10f0_part_0152
    q29x10f0_part_0153)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0155 : Tree := (.leaf [o29x8944,
   o29x9124, o29x5021, o29x9125, o29x5270, o29x9004, o29x5533])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0156 : Tree := (.leaf
    [o29x9652,o29x5636,o29x9125,o29x9004,o29x5533])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0157 : Tree := (.leaf [o29x8939,o29x5533,o29x5660])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0158 : Tree := (.leaf
    [o29x8944,o29x5636,o29x9124,o29x5021,o29x9125,o29x9463,o29x9004,o29x5533,o29x9141])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0159 : Tree := (.split [o29x9123, o29x9075, o29x9078,
    o29x5102, o29x5105, o29x9647, o29x6003, o29x9117,
   o29x5458, o29x9136, o29x9486, o29x9472, o29x9068, o29x5425, o29x5380] q29x10f0_part_0155
    q29x10f0_part_0156 q29x10f0_part_0157 q29x10f0_part_0158)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0160 : Tree := (.split [o29x5294, o29x4943, o29x8985,
    o29x5452, o29x5298, o29x5412, o29x8940, o29x5334,
   o29x9070, o29x5101, o29x9071, o29x8980, o29x8988, o29x5179, o29x5288, o29x9060, o29x5107,
   o29x9067, o29x5322, o29x8991, o29x9216, o29x5164, o29x8997, o29x5440, o29x5610, o29x9073,
   o29x9111, o29x5799, o29x5034, o29x5182, o29x9224, o29x5228, o29x5989, o29x9054, o29x9055,
   o29x5459, o29x9506, o29x9210, o29x9115] q29x10f0_part_0144 q29x10f0_part_0149 q29x10f0_part_0154
    q29x10f0_part_0159)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0161 : Tree := (.split [o29x5235, o29x9017, o29x5237,
    o29x9158, o29x9000, o29x9019, o29x5147, o29x9020,
   o29x9021, o29x9022, o29x8945, o29x5149, o29x5976, o29x9126, o29x5187, o29x9023, o29x5240,
   o29x9024, o29x9025, o29x8947, o29x6042, o29x5245, o29x9026, o29x8950, o29x9027, o29x8992,
   o29x5246, o29x4967, o29x5153, o29x5056, o29x9029, o29x5251, o29x9031, o29x9032, o29x5253,
   o29x9477, o29x9034, o29x8968, o29x9036, o29x9037, o29x9038, o29x9039, o29x5166, o29x5167,
   o29x9219, o29x5261, o29x9042, o29x9044, o29x5264, o29x5222, o29x9045, o29x5265, o29x9634]
    q29x10f0_part_0097 q29x10f0_part_0118 q29x10f0_part_0139 q29x10f0_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0162 : Tree := (.leaf [o29x5363, o29x9388, o29x8967])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0163 : Tree := (.leaf [o29x5235,o29x8986,o29x5363])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0164 : Tree := (.leaf [o29x8986,o29x5363])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0165 : Tree := (.leaf [o29x5235,o29x8986,o29x8967])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0166 : Tree := (.split [o29x8978,
   o29x5092, o29x4943, o29x9077, o29x9297, o29x4944, o29x5923, o29x5015, o29x5208, o29x5383,
   o29x5966, o29x9157, o29x8952, o29x5872, o29x5002, o29x5796, o29x5004, o29x9654]
    q29x10f0_part_0162 q29x10f0_part_0163 q29x10f0_part_0164 q29x10f0_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0167 : Tree := (.leaf [o29x8978, o29x5092, o29x4943,
    o29x9297, o29x4944,
   o29x5004])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0168 : Tree := (.leaf [o29x5237,o29x5015,o29x9168,o29x6141])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0169 : Tree := (.leaf [o29x8978,o29x5092,o29x5374,o29x9579])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0170 : Tree := (.leaf
    [o29x5411,o29x4943,o29x5148,o29x9168,o29x8952,o29x9211,o29x5872,o29x5004])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0171 : Tree := (.split [o29x5235, o29x5365, o29x8986,
    o29x5383, o29x5363, o29x8946, o29x5815, o29x9048,
   o29x5106, o29x9346, o29x4969, o29x9643, o29x9161, o29x9164, o29x9165, o29x5340, o29x5394,
   o29x9422, o29x9059, o29x9166] q29x10f0_part_0167 q29x10f0_part_0168 q29x10f0_part_0169
    q29x10f0_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0172 : Tree := (.leaf [o29x9159, o29x5796,
   o29x5004, o29x9654])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0173 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0174 : Tree := (.leaf [o29x9176,o29x9159,o29x5796,o29x9654])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0175 : Tree := (.leaf [o29x5235,o29x4944,o29x5004,o29x9654])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0176 : Tree := (.split [o29x8978, o29x5092, o29x9077,
    o29x9297, o29x8986, o29x5923, o29x5015, o29x5208,
   o29x5374, o29x5383, o29x5363, o29x5966, o29x9157, o29x9422] q29x10f0_part_0172 q29x10f0_part_0173
    q29x10f0_part_0174 q29x10f0_part_0175)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0177 : Tree := (.leaf [o29x9654])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0178 : Tree := (.leaf [o29x5363])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0179 : Tree := (.leaf [o29x5923,o29x5363])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0180 : Tree := (.leaf [o29x5130])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0181 : Tree := (.split [o29x8978, o29x5092, o29x5235,
    o29x4943, o29x9297, o29x4944, o29x8986, o29x8952,
   o29x5872, o29x8966, o29x8967, o29x5004] q29x10f0_part_0177 q29x10f0_part_0178 q29x10f0_part_0179
    q29x10f0_part_0180)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0182 : Tree := (.split [o29x5203, o29x5817,
   o29x8939, o29x5008, o29x9069, o29x8940, o29x8941, o29x8942, o29x5100, o29x5838, o29x9143,
   o29x9108, o29x5320, o29x8998, o29x5354, o29x9358, o29x5102, o29x4952, o29x4953, o29x4955,
   o29x9144, o29x4958, o29x9064, o29x5107, o29x8947, o29x9145, o29x8992, o29x5088, o29x9412,
   o29x4965, o29x9147, o29x9009, o29x4967, o29x5324, o29x9029, o29x5033, o29x5248, o29x8953,
   o29x8993, o29x5036, o29x4975, o29x5357, o29x9389, o29x4978, o29x9061, o29x6114, o29x5393,
   o29x9637, o29x5065, o29x5376, o29x8963, o29x5358, o29x5122, o29x5123, o29x8968, o29x5257,
   o29x5919, o29x9010, o29x8973, o29x8974, o29x9081, o29x5079, o29x5051] q29x10f0_part_0166
    q29x10f0_part_0171 q29x10f0_part_0176 q29x10f0_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0183 : Tree := (.leaf [o29x5365, o29x5008, o29x9184,
    o29x9167, o29x4958,
   o29x9579, o29x5390, o29x5033, o29x4975, o29x9389])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0184 : Tree := (.leaf [o29x9017, o29x5365, o29x9184,
    o29x9167, o29x9027, o29x5390, o29x9204, o29x9655,
   o29x9194, o29x5933, o29x9097])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0185 : Tree := (.leaf [o29x5365, o29x9311, o29x9184,
    o29x9101, o29x5403, o29x9167, o29x4958, o29x9579,
   o29x9204, o29x5595, o29x5033, o29x9655, o29x6141, o29x9194, o29x9389])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0186 : Tree := (.leaf [o29x9017, o29x5365, o29x9000,
    o29x8987, o29x9167, o29x4958, o29x9027, o29x5390,
   o29x9204, o29x9655, o29x9194, o29x4975, o29x9192, o29x9097])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0187 : Tree := (.split [o29x8940, o29x5100, o29x8945,
    o29x8998,
   o29x5354, o29x5102, o29x4953, o29x9064, o29x9181, o29x9168, o29x4969, o29x9161, o29x9182,
   o29x9164, o29x4978, o29x5392, o29x5393, o29x5065, o29x5381, o29x5122, o29x5394, o29x9583,
   o29x9174, o29x8974, o29x5075] q29x10f0_part_0183 q29x10f0_part_0184 q29x10f0_part_0185
    q29x10f0_part_0186)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0188 : Tree := (.leaf [o29x8998, o29x9167, o29x9064,
    o29x9168, o29x9583, o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0189 : Tree := (.leaf
    [o29x5929,o29x9329,o29x9616,o29x9024,o29x9651,o29x9583,o29x9506,o29x9174])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0190 : Tree := (.leaf
    [o29x5929,o29x5383,o29x8998,o29x9167,o29x9616,o29x5390,o29x9168,o29x5654,o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0191 : Tree := (.leaf
    [o29x5298,o29x9024,o29x9612,o29x9088,o29x9651,o29x9583,o29x9174])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0192 : Tree := (.split [o29x9017, o29x9193, o29x9077,
    o29x9000, o29x9101, o29x9107, o29x5310, o29x5318,
   o29x5346, o29x8945, o29x9078, o29x5306, o29x9027, o29x9204, o29x9161, o29x9194, o29x9031,
   o29x5392, o29x9606, o29x5394, o29x5933, o29x5328, o29x9443, o29x5459, o29x9097, o29x9092]
    q29x10f0_part_0188 q29x10f0_part_0189 q29x10f0_part_0190 q29x10f0_part_0191)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0193 : Tree := (.leaf [o29x5365, o29x9311,
   o29x5891, o29x6141, o29x5122])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0194 : Tree := (.leaf
    [o29x5929,o29x9311,o29x9193,o29x9203,o29x5318,o29x5459])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0195 : Tree := (.leaf [o29x9197,o29x5365,o29x9311,o29x6141])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0196 : Tree := (.leaf [o29x5365,o29x9311,o29x5318,o29x5122])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0197 : Tree := (.split [o29x9017, o29x9184, o29x5100,
    o29x9101, o29x5310, o29x5383, o29x8998, o29x9167,
   o29x9064, o29x9616, o29x9027, o29x5390, o29x5384, o29x9204, o29x9168, o29x5595, o29x9655,
   o29x9161, o29x9194, o29x9182, o29x9164, o29x9031, o29x5392, o29x5065, o29x9606, o29x5381,
   o29x5394, o29x5328, o29x9189, o29x6037, o29x8974, o29x5075] q29x10f0_part_0193 q29x10f0_part_0194
    q29x10f0_part_0195 q29x10f0_part_0196)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0198 : Tree := (.leaf [o29x8940, o29x8987, o29x8998,
    o29x5354, o29x4953, o29x9064, o29x9161, o29x9199,
   o29x4975, o29x9164, o29x5392, o29x5065, o29x5122, o29x5394])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0199 : Tree := (.leaf [o29x9107, o29x5310, o29x5318,
    o29x8987, o29x5346, o29x9078, o29x5976, o29x9024,
   o29x9161, o29x5392, o29x5394, o29x5933, o29x5328])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0200 : Tree := (.leaf [o29x9184, o29x9107, o29x5310,
    o29x5318, o29x5346, o29x8998, o29x5354, o29x4953,
   o29x9064, o29x9161, o29x9164, o29x5392, o29x9606, o29x5122, o29x5394, o29x5328])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0201 : Tree := (.leaf [o29x8940, o29x5318, o29x8987,
    o29x5976, o29x5354, o29x4953, o29x9064, o29x9024,
   o29x4975, o29x5122, o29x8968, o29x5328, o29x9210])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0202 : Tree := (.split [o29x9017, o29x5100, o29x9000,
    o29x9101, o29x5147, o29x9021, o29x8945, o29x5102,
   o29x9047, o29x5306, o29x9027, o29x9204, o29x9194, o29x9031, o29x9583, o29x9174, o29x9097]
    q29x10f0_part_0198 q29x10f0_part_0199 q29x10f0_part_0200 q29x10f0_part_0201)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0203 : Tree := (.split [o29x5203, o29x5235, o29x8939,
    o29x9069, o29x5237, o29x8986, o29x9108, o29x9022,
   o29x5363, o29x9175, o29x5187, o29x9144, o29x9082, o29x9098, o29x9087, o29x9048, o29x5106,
   o29x8990, o29x5369, o29x9102, o29x6042, o29x5337, o29x9145, o29x8992, o29x5088, o29x5324,
   o29x9029, o29x5174, o29x5248, o29x9643, o29x5036, o29x9547, o29x5340, o29x9083, o29x9637,
   o29x5253, o29x9477, o29x5123, o29x9422, o29x9036, o29x9057, o29x9487, o29x5379, o29x9045,
   o29x9059, o29x9105, o29x9094, o29x9081] q29x10f0_part_0187 q29x10f0_part_0192 q29x10f0_part_0197
    q29x10f0_part_0202)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0204 : Tree := (.leaf [o29x8978, o29x9197, o29x8968,
    o29x9159])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0205 : Tree := (.leaf [o29x9197,o29x9311,o29x9616])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0206 : Tree := (.leaf [o29x8978,o29x9197,o29x9311])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0207 : Tree := (.leaf [o29x8978,o29x9197,o29x8968])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0208 : Tree := (.split [o29x5092, o29x5309, o29x5008,
    o29x9184, o29x5891, o29x4952,
   o29x4955, o29x4958, o29x5815, o29x9410, o29x9346, o29x4965, o29x9157, o29x5381, o29x5358,
   o29x9414, o29x9657] q29x10f0_part_0204 q29x10f0_part_0205 q29x10f0_part_0206 q29x10f0_part_0207)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0210 : Tree := (.leaf [o29x9101,o29x9194])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0211 : Tree := (.leaf [o29x9101,o29x9194])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0212 : Tree := (.leaf [o29x9101,o29x9194])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0213 : Tree := (.split [o29x9197, o29x5235, o29x9311,
    o29x8939, o29x5237, o29x9203, o29x9184, o29x9616,
   o29x5595, o29x9094] q29x10f0_part_0209 q29x10f0_part_0210 q29x10f0_part_0211 q29x10f0_part_0212)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0214 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0215 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0216 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0217 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0218 : Tree := (.split [o29x9197, o29x5092, o29x9311,
    o29x8939, o29x9203, o29x9184, o29x9616, o29x5595,
   o29x9612] q29x10f0_part_0214 q29x10f0_part_0215 q29x10f0_part_0216 q29x10f0_part_0217)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0219 : Tree := (.leaf [o29x5092, o29x5237,
   o29x5891, o29x4969, o29x4975, o29x8968])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0220 : Tree := (.leaf
    [o29x9311,o29x5237,o29x5891,o29x9621,o29x5595,o29x4969])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0221 : Tree := (.leaf
    [o29x9197,o29x5092,o29x9311,o29x5237,o29x9410])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0222 : Tree := (.leaf [o29x5237,o29x9082,o29x4969,o29x4975])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0223 : Tree := (.split [o29x5235, o29x8939, o29x5008,
    o29x9184, o29x5354, o29x5102, o29x4952, o29x4955,
   o29x4958, o29x5815, o29x5369, o29x5088, o29x5381, o29x9094] q29x10f0_part_0219 q29x10f0_part_0220
    q29x10f0_part_0221 q29x10f0_part_0222)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0224 : Tree := (.split [o29x5203, o29x5817, o29x5365,
    o29x9077, o29x9069, o29x8986, o29x8940, o29x8941,
   o29x8942, o29x5838, o29x5208, o29x9108, o29x5320, o29x5383, o29x5363, o29x8998, o29x5187,
   o29x9167, o29x9144, o29x8946, o29x9064, o29x9087, o29x9579, o29x5106, o29x5107, o29x5390,
   o29x8992, o29x9168, o29x9412, o29x9176, o29x9147, o29x9169, o29x9029, o29x5033, o29x5248,
   o29x9161, o29x6141, o29x5036, o29x6142, o29x5391, o29x9162, o29x9164, o29x5340, o29x9389,
   o29x9031, o29x5392, o29x5393, o29x9637, o29x9033, o29x5122, o29x5394, o29x9422, o29x5257,
   o29x9037, o29x6187, o29x9010, o29x9656, o29x9045, o29x9059, o29x8974, o29x5075, o29x9105,
   o29x9081, o29x5887] q29x10f0_part_0208 q29x10f0_part_0213 q29x10f0_part_0218 q29x10f0_part_0223)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0225 : Tree := (.leaf [o29x9005, o29x8941, o29x8944,
    o29x9211, o29x8954, o29x8960, o29x5358])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0226 : Tree := (.leaf
    [o29x9143,o29x8987,o29x5363,o29x5369,o29x9487])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0227 : Tree := (.leaf
    [o29x9143,o29x8944,o29x5363,o29x5369,o29x9211,o29x9164])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0228 : Tree := (.leaf
    [o29x9005,o29x8941,o29x5334,o29x8987,o29x8944,o29x8954])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0229 : Tree := (.split [o29x5203, o29x5411, o29x4943,
    o29x5008, o29x9069, o29x4944, o29x5015, o29x9108, o29x8988,
   o29x8998, o29x4955, o29x9144, o29x4958, o29x8952, o29x5324, o29x5113, o29x5248, o29x8993,
   o29x9389, o29x5065, o29x8966, o29x8967, o29x8968, o29x8971, o29x5130, o29x5004]
    q29x10f0_part_0225 q29x10f0_part_0226 q29x10f0_part_0227 q29x10f0_part_0228)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0230 : Tree := (.leaf [o29x5412, o29x5334,
   o29x9108, o29x8988, o29x8998, o29x9023, o29x4958, o29x9389, o29x5065, o29x8966, o29x9530,
   o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0231 : Tree := (.leaf [o29x9017, o29x5412, o29x5334,
    o29x9108, o29x8988, o29x9023, o29x9082, o29x9024,
   o29x5306, o29x9204, o29x9194, o29x8968, o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0232 : Tree := (.leaf [o29x9017, o29x9108, o29x8998,
    o29x4958, o29x9082, o29x5306, o29x9204, o29x9194,
   o29x5065, o29x8974, o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0233 : Tree := (.leaf [o29x9017, o29x5412, o29x5334,
    o29x8988, o29x9023, o29x4958, o29x9024, o29x5306,
   o29x9204, o29x8966, o29x8968, o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0234 : Tree := (.split [o29x5203, o29x4943, o29x9069,
    o29x9000, o29x8987, o29x5363, o29x5976, o29x5187,
   o29x9047, o29x9144, o29x5369, o29x9027, o29x8952, o29x5324, o29x5113, o29x5248, o29x8993,
   o29x9057, o29x9219, o29x9487, o29x9210, o29x9105, o29x5004] q29x10f0_part_0230 q29x10f0_part_0231
    q29x10f0_part_0232 q29x10f0_part_0233)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0235 : Tree := (.leaf [o29x5365, o29x4943, o29x5008,
    o29x5015, o29x9143, o29x9358, o29x9167,
   o29x5390, o29x8952, o29x9161, o29x8993, o29x9164, o29x5394, o29x8966, o29x8968, o29x9210,
   o29x5004])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0236 : Tree := (.leaf [o29x4943, o29x5008, o29x9000,
    o29x8987, o29x9082, o29x9168, o29x8952, o29x5113,
   o29x9161, o29x9164, o29x5394, o29x9219, o29x9487, o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0237 : Tree := (.leaf [o29x5365, o29x5008, o29x9358,
    o29x9167, o29x5390, o29x9168, o29x9161, o29x9164,
   o29x9165, o29x5394, o29x8968, o29x9487, o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0238 : Tree := (.leaf [o29x4943, o29x5008, o29x9000,
    o29x8987, o29x8988, o29x8952, o29x5113, o29x8993,
   o29x9164, o29x8966, o29x8967, o29x8968, o29x9487, o29x5130, o29x8973, o29x5004])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0239 : Tree := (.split [o29x5203, o29x9069, o29x9108,
    o29x5363, o29x8998, o29x5187, o29x4955, o29x9144,
   o29x4958, o29x5369, o29x5324, o29x5033, o29x5248, o29x9389, o29x5065, o29x9057, o29x8974,
   o29x9105] q29x10f0_part_0235 q29x10f0_part_0236 q29x10f0_part_0237 q29x10f0_part_0238)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0240 : Tree := (.leaf [o29x5203, o29x5411, o29x5008,
    o29x8943, o29x8944, o29x8998,
   o29x9216, o29x5091, o29x8997, o29x5324, o29x9389, o29x8971])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0241 : Tree := (.leaf [o29x5203, o29x9017, o29x9069,
    o29x9000, o29x9060, o29x5369, o29x9216, o29x9027,
   o29x8997, o29x5324, o29x5097, o29x9055, o29x9506])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0242 : Tree := (.leaf [o29x5203, o29x5008, o29x9069,
    o29x9000, o29x8998, o29x9144, o29x5369, o29x5324,
   o29x5248, o29x9389, o29x5065])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0243 : Tree := (.leaf [o29x5411, o29x9000, o29x8944,
    o29x9024, o29x9060, o29x9216, o29x5091, o29x8997,
   o29x5097, o29x9506])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0244 : Tree := (.split [o29x8982, o29x4943, o29x4944,
    o29x5412, o29x5334, o29x8987, o29x9213, o29x8988,
   o29x5187, o29x9023, o29x4955, o29x4958, o29x8991, o29x5164, o29x5113, o29x8993, o29x8966,
   o29x5124, o29x8994, o29x8968, o29x6135, o29x9057, o29x5130, o29x9530, o29x5000, o29x8973,
   o29x8974, o29x5004] q29x10f0_part_0240 q29x10f0_part_0241 q29x10f0_part_0242 q29x10f0_part_0243)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0245 : Tree := (.split [o29x5235, o29x8939, o29x8986,
    o29x8940, o29x8942, o29x5100, o29x9022, o29x5148,
   o29x8945, o29x5354, o29x5102, o29x4953, o29x8946, o29x9064, o29x9181, o29x9087, o29x9048,
   o29x5106, o29x8990, o29x6042, o29x9065, o29x9008, o29x9145, o29x8992, o29x5088, o29x4967,
   o29x5293, o29x4969, o29x9643, o29x4972, o29x9642, o29x4975, o29x5340, o29x4978, o29x5115,
   o29x5393, o29x9637, o29x5253, o29x5122, o29x8965, o29x5123, o29x9422, o29x5257, o29x9583,
   o29x9174, o29x5001, o29x5158, o29x5222, o29x9045, o29x9059, o29x5135, o29x5079]
    q29x10f0_part_0229 q29x10f0_part_0234 q29x10f0_part_0239 q29x10f0_part_0244)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0246 : Tree := (.split [o29x4940, o29x8985, o29x5336,
    o29x4946, o29x9019, o29x5267, o29x5101, o29x5149,
   o29x9126, o29x9046, o29x5103, o29x5025, o29x5278, o29x5105, o29x8989, o29x8949, o29x9103,
   o29x9128, o29x9129, o29x5112, o29x9130, o29x5056, o29x5313, o29x5155, o29x5185, o29x5182,
   o29x9051, o29x5785, o29x9510, o29x9131, o29x9132, o29x5349, o29x9653, o29x9133, o29x9135,
   o29x9034, o29x5273, o29x9035, o29x5156, o29x9038, o29x5217, o29x9136, o29x9137, o29x9138,
   o29x4994, o29x6159, o29x6138, o29x6183, o29x9139, o29x5159, o29x9140, o29x9141, o29x5352,
   o29x5275, o29x9142, o29x8977, o29x9634, o29x6152, o29x5353] q29x10f0_part_0182 q29x10f0_part_0203
    q29x10f0_part_0224 q29x10f0_part_0245)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0247 : Tree := (.leaf [o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0248 : Tree := (.leaf [o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0249 : Tree := (.leaf [o29x5223])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0250 : Tree := (.leaf [o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0251 : Tree := (.split [o29x5080, o29x8984]
    q29x10f0_part_0247 q29x10f0_part_0248 q29x10f0_part_0249 q29x10f0_part_0250)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0252 : Tree := (.leaf [o29x5080, o29x8984])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0253 : Tree := (.leaf [o29x9017,o29x8984,o29x9305,o29x9230])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0254 : Tree := (.leaf
    [o29x8984,o29x8939,o29x9305,o29x4944,o29x9230])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0255 : Tree := (.leaf [o29x5080,o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0256 : Tree := (.split [o29x8940, o29x9158, o29x5103,
    o29x9024, o29x9025, o29x6042, o29x8992, o29x5153,
   o29x9125, o29x9240, o29x9506] q29x10f0_part_0252 q29x10f0_part_0253 q29x10f0_part_0254
    q29x10f0_part_0255)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0257 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0258 : Tree := (.leaf [o29x9024,o29x9506])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0259 : Tree := (.leaf [o29x9506])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0260 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0261 : Tree := (.split [o29x8984, o29x8939, o29x5009,
    o29x4944, o29x8940, o29x8942, o29x9158, o29x8999,
   o29x8992, o29x5293, o29x5046, o29x9416] q29x10f0_part_0257 q29x10f0_part_0258 q29x10f0_part_0259
    q29x10f0_part_0260)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0262 : Tree := (.leaf [o29x5080,o29x5005,o29x8984])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0263 : Tree := (.split [o29x5294, o29x4940, o29x5411,
    o29x4943, o29x9123, o29x8941,
   o29x5100, o29x5012, o29x5427, o29x5076, o29x8945, o29x8988, o29x9124, o29x5021, o29x9573,
   o29x8989, o29x9102, o29x5026, o29x5091, o29x9173, o29x5154, o29x5431, o29x9584, o29x5433,
   o29x5270, o29x8954, o29x4973, o29x9224, o29x5229, o29x8967, o29x9014, o29x9226, o29x5047,
   o29x8971, o29x6105, o29x5224] q29x10f0_part_0251 q29x10f0_part_0256 q29x10f0_part_0261
    q29x10f0_part_0262)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0264 : Tree := (.leaf [o29x5411, o29x9226, o29x8971])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0265 : Tree := (.leaf [o29x9084,o29x9071,o29x9614])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0266 : Tree := (.leaf [o29x5411,o29x5257])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0267 : Tree := (.leaf [o29x5411,o29x9084])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0268 : Tree := (.split [o29x9234,
   o29x5103, o29x5026, o29x5091, o29x9229, o29x5112, o29x5431, o29x9125, o29x9029, o29x9463]
    q29x10f0_part_0264 q29x10f0_part_0265 q29x10f0_part_0266 q29x10f0_part_0267)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0269 : Tree := (.leaf [o29x9234, o29x5103,
   o29x9229, o29x5112])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0270 : Tree := (.leaf [o29x9234,o29x5636])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0271 : Tree := (.leaf [o29x9234])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0272 : Tree := (.leaf [o29x9234,o29x9229])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0273 : Tree := (.split [o29x9084, o29x9070, o29x9071,
    o29x5026, o29x5610, o29x9125, o29x9029, o29x9463,
   o29x9614, o29x9136, o29x5166, o29x9486, o29x9472, o29x5264] q29x10f0_part_0269 q29x10f0_part_0270
    q29x10f0_part_0271 q29x10f0_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0274 : Tree := (.leaf [o29x8939, o29x5026, o29x9463,
    o29x8976])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0275 : Tree := (.leaf [o29x9084,o29x5106,o29x5026,o29x9463])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0276 : Tree := (.leaf [o29x8939,o29x5106])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0277 : Tree := (.leaf
    [o29x9084,o29x5026,o29x9229,o29x5610,o29x9463])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0278 : Tree := (.split [o29x9070, o29x9071, o29x9234,
    o29x5103, o29x5112, o29x9125, o29x9029, o29x9614,
   o29x9136] q29x10f0_part_0274 q29x10f0_part_0275 q29x10f0_part_0276 q29x10f0_part_0277)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0279 : Tree := (.leaf [o29x9305, o29x5103])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0280 : Tree := (.leaf [o29x9305,o29x5610])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0281 : Tree := (.leaf [o29x9305,o29x5103,o29x5610])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0282 : Tree := (.leaf [o29x9305,o29x5610])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0283 : Tree := (.split [o29x9084, o29x9086, o29x9071,
    o29x9234, o29x9229, o29x5431, o29x9125, o29x9463,
   o29x9614, o29x9472, o29x9658] q29x10f0_part_0279 q29x10f0_part_0280 q29x10f0_part_0281
    q29x10f0_part_0282)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0284 : Tree := (.split [o29x5294, o29x9017, o29x4940,
    o29x4943, o29x9123, o29x5237, o29x5452, o29x8940,
   o29x9158, o29x9230, o29x5101, o29x8945, o29x8988, o29x9124, o29x5021, o29x9023, o29x9573,
   o29x9024, o29x9025, o29x9060, o29x9067, o29x5982, o29x5453, o29x4967, o29x5153, o29x5455,
   o29x5056, o29x5270, o29x5182, o29x5037, o29x5391, o29x9224, o29x5059, o29x9557, o29x9054,
   o29x9037, o29x6187, o29x9055, o29x5458, o29x5459, o29x9506, o29x9004] q29x10f0_part_0268
    q29x10f0_part_0273 q29x10f0_part_0278 q29x10f0_part_0283)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0285 : Tree := (.leaf [o29x5009, o29x5076, o29x9224,
    o29x5046])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0286 : Tree := (.leaf [o29x5106,o29x9224])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0287 : Tree := (.leaf [o29x5009,o29x5106])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0288 : Tree := (.leaf [o29x5076,o29x9224,o29x5046])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0289 : Tree := (.split [o29x8984, o29x5411, o29x9123,
    o29x9124, o29x5021, o29x4958,
   o29x5293, o29x5257, o29x9014, o29x9226] q29x10f0_part_0285 q29x10f0_part_0286 q29x10f0_part_0287
    q29x10f0_part_0288)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0290 : Tree := (.leaf [o29x5411])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0291 : Tree := (.leaf [o29x9071])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0292 : Tree := (.leaf [o29x9057])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0293 : Tree := (.leaf [o29x5026,o29x9463])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0294 : Tree := (.split [o29x9017, o29x5450, o29x5101,
    o29x5021, o29x9060, o29x5106, o29x5982, o29x5455,
   o29x9029, o29x5182, o29x9224, o29x9614, o29x9118] q29x10f0_part_0290 q29x10f0_part_0291
    q29x10f0_part_0292 q29x10f0_part_0293)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0295 : Tree := (.leaf [o29x8984, o29x9213, o29x5021,
    o29x8949])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0296 : Tree := (.leaf
    [o29x9017,o29x5285,o29x9213,o29x5021,o29x9224])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0297 : Tree := (.leaf
    [o29x9213,o29x5025,o29x8949,o29x8994,o29x8971])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0298 : Tree := (.leaf
    [o29x9017,o29x9123,o29x5021,o29x5982,o29x9072,o29x9224,o29x9226])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0299 : Tree := (.split [o29x5411, o29x9000, o29x5101,
    o29x9022, o29x9060, o29x5106, o29x9029, o29x5182] q29x10f0_part_0295 q29x10f0_part_0296
    q29x10f0_part_0297 q29x10f0_part_0298)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0300 : Tree := (.leaf [o29x8984, o29x5076])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0301 : Tree := (.leaf [o29x9017,o29x5076,o29x9029])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0302 : Tree := (.leaf [o29x9017,o29x9029,o29x8971])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0303 : Tree := (.leaf [o29x9017,o29x5076,o29x9029,o29x8971])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0304 : Tree := (.split [o29x5411, o29x9123, o29x9000,
    o29x9230, o29x9124, o29x5021, o29x9060, o29x5784,
   o29x5182, o29x9224, o29x9226] q29x10f0_part_0300 q29x10f0_part_0301 q29x10f0_part_0302
    q29x10f0_part_0303)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0305 : Tree := (.split [o29x5294, o29x4940, o29x8939,
    o29x4943, o29x4944, o29x8940, o29x8941, o29x9158,
   o29x5100, o29x8945, o29x8988, o29x5103, o29x9023, o29x8946, o29x9024, o29x9025, o29x8989,
   o29x6042, o29x8992, o29x5091, o29x4967, o29x5153, o29x8997, o29x5112, o29x5154, o29x5247,
   o29x4969, o29x5113, o29x5270, o29x5391, o29x4975, o29x8969, o29x9136, o29x9506, o29x9638,
   o29x8976, o29x9634] q29x10f0_part_0289 q29x10f0_part_0294 q29x10f0_part_0299 q29x10f0_part_0304)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0306 : Tree := (.leaf [o29x5080, o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0307 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0308 : Tree := (.leaf [o29x9071,o29x9037])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0309 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0310 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0311 : Tree := (.split [o29x9017, o29x5237, o29x9084,
    o29x9158, o29x8988, o29x9024, o29x5153, o29x5270,
   o29x5037, o29x6187] q29x10f0_part_0307 q29x10f0_part_0308 q29x10f0_part_0309 q29x10f0_part_0310)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0312 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0313 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0314 : Tree := (.leaf [o29x9226])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0315 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0316 : Tree := (.split
    [o29x5005,o29x9017,o29x9158,o29x5103,o29x9024,o29x5153,o29x5112] q29x10f0_part_0312
    q29x10f0_part_0313 q29x10f0_part_0314 q29x10f0_part_0315)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0317 : Tree := (.leaf [o29x5080,o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0318 : Tree := (.split [o29x5294, o29x4940, o29x5411,
    o29x9305, o29x4943, o29x9123, o29x5100, o29x5012,
   o29x9230, o29x5076, o29x9086, o29x9126, o29x9234, o29x9124, o29x9573, o29x9025, o29x9060,
   o29x5461, o29x5091, o29x5154, o29x9235, o29x5431, o29x9125, o29x9240, o29x9224, o29x9151,
   o29x9506, o29x9659, o29x5668, o29x6105, o29x5224] q29x10f0_part_0306 q29x10f0_part_0311
    q29x10f0_part_0316 q29x10f0_part_0317)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0319 : Tree := (.split [o29x8983, o29x8982, o29x8986,
    o29x5412, o29x5334, o29x5147, o29x9075, o29x8987,
   o29x8979, o29x8944, o29x8980, o29x5149, o29x5179, o29x5102, o29x4952, o29x5187, o29x9215,
   o29x5105, o29x5226, o29x8990, o29x9116, o29x9049, o29x9026, o29x8991, o29x5028, o29x9216,
   o29x5164, o29x5174, o29x5248, o29x8955, o29x8993, o29x5799, o29x9647, o29x5034, o29x5228,
   o29x9217, o29x9061, o29x5121, o29x9218, o29x5124, o29x8968, o29x5989, o29x5231, o29x5218,
   o29x5167, o29x9219, o29x9068, o29x5130, o29x9141, o29x5425, o29x9221, o29x5222, o29x9222,
   o29x5004, o29x5070] q29x10f0_part_0263 q29x10f0_part_0284 q29x10f0_part_0305 q29x10f0_part_0318)
/-- Generated certificate helper. -/
noncomputable def q29x10f0_part_0320 : Tree := (.split [] q29x10f0_part_0076
    q29x10f0_part_0161 q29x10f0_part_0246 q29x10f0_part_0319)

/-- Generated certificate tree. -/
noncomputable def q29x10f0 : Tree := q29x10f0_part_0320
theorem okq29x10f0 : (covered 29 dirs29 (5, 2, 5) (1, 0, 0) (0, 1, 1) q29x10f0 |||
  (sunMask% [
      "400400001z47/4z121/80040200004z34/400401z29/1z20/2z115/20201880020188z26/1004z",
      "14/188z31/11004z162/84000204z12/21041000002082z15/208z11/1z153/2344z27/a2z12/2",
      "8808800004z447/4808440082a4dz15/8a93400000000422z17/14180000009340000006800000",
      "00040000001404z209/a008z124/12z78/5000000003006030101z115/1000c80000048z66/240",
      "01400000000c01z170/2z46/280004z127/104z40/800014z31/402008z46/8z73/1z137/601z2",
      "0/8040010dz13/4z16/1z128/4009ez24/6788z46/3002c00000001c03008808z164/5z46/4z12",
      "4/18cz73/460018z10/2z125/25z38/8z39/az40/44z34/2z108/4z204/18000022z113/308000",
      "0000004000000420002z193/82z163/1202c340200834z16/b2dz19/20a1z15/12c4000025a016",
      "2000000062000541z170/11z41/8z48/102z17/100008z12/2z18/5z18/8z16/2z33/4z19/4z20",
      "/a0804040000008z48/2z59/400260000006z41/124z23/200000000020020002z152/12z18/40",
      "04z12/22z26/200000001z20/2z122/144z20/1z36/1z39/1z12/80008z10/4z93/1z219/1z30/",
      "3z31/80000000019841c4z20/20106100116z21/4z20/c2z10/300002101z265/24z15/8z54/40",
      "008z38/a8a41z10/2884100001008200000804z11/10000200001z22/102z26/11z43/1z17/431",
      "82z33/2280000000001002z15/400044200c1z898/88a0c008020dz16/28b4z19/az18/8100000",
      "0068z10/180001404z183/228z14/az11/800001z44/3z15/8c00484z11/21z10/181000000000",
      "20002z80/c80100009422508800000008c0319090000008z49/8z47/1z14/caz47/4218z22/250",
      "0141000000040000064z55/1z332/8z73/8z29/8z220/25z29/a100000002100002z119/401963",
      "z23/658z46/4b182c00000000c00008c0000001z27/40000000004z32/4z40/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
