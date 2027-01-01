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


/-- Subdivision tree `q29x10f2` for the tripleq29x10face2 case. -/
noncomputable def q29x10f2Part0000 : Tree := (.leaf [o29x9223])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0001 : Tree := (.leaf [o29x5092,o29x9223])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0002 : Tree := (.leaf [o29x5092])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0003 : Tree := (.leaf [o29x5092,o29x9223,o29x5805])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0004 : Tree := (.split [o29x4943, o29x8979, o29x9332,
    o29x9046,
    o29x8991, o29x8950, o29x5730, o29x4967, o29x5062, o29x9575, o29x5393, o29x5918, o29x8963,
    o29x8965, o29x5123, o29x5956] q29x10f2Part0000 q29x10f2Part0001 q29x10f2Part0002
    q29x10f2Part0003)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0005 : Tree := (.leaf [o29x9332, o29x5062])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0006 : Tree := (.leaf [o29x9144])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0007 : Tree := (.leaf [o29x9332,o29x9144])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0008 : Tree := (.leaf [o29x9332,o29x5062,o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0009 : Tree := (.split [o29x5092, o29x4943, o29x8991,
    o29x8950, o29x4967, o29x8962, o29x8963, o29x5122,
   o29x8965, o29x8966, o29x5123, o29x8970] q29x10f2Part0005 q29x10f2Part0006 q29x10f2Part0007
    q29x10f2Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0010 : Tree := (.leaf [o29x4943, o29x8950,
   o29x5062, o29x8963, o29x8965, o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0011 : Tree := (.leaf
    [o29x8950,o29x9202,o29x8963,o29x5122,o29x8965])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0012 : Tree := (.leaf
    [o29x8950,o29x9435,o29x9202,o29x8963,o29x5122])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0013 : Tree := (.leaf
    [o29x5805,o29x9435,o29x5062,o29x9202,o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0014 : Tree := (.split [o29x5092, o29x5208, o29x9332,
    o29x5593, o29x5918, o29x9081] q29x10f2Part0010 q29x10f2Part0011 q29x10f2Part0012
    q29x10f2Part0013)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0016 : Tree := (.leaf [o29x8963])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0017 : Tree := (.leaf [o29x9202])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0018 : Tree := (.leaf [o29x9223])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0019 : Tree := (.split [o29x5092, o29x8979, o29x5804,
    o29x5805, o29x8991, o29x5593, o29x5730, o29x9435,
   o29x5062, o29x5956] q29x10f2Part0015 q29x10f2Part0016 q29x10f2Part0017 q29x10f2Part0018)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0020 : Tree := (.split [o29x5411, o29x5009, o29x5723,
    o29x4944, o29x9276, o29x5374, o29x9126, o29x8998, o29x9277, o29x4952, o29x5021, o29x5023,
    o29x4958, o29x8946, o29x8949, o29x5966, o29x5193, o29x9009, o29x8951, o29x8952, o29x5056,
    o29x9407, o29x5954, o29x9576, o29x8960, o29x5118, o29x9279, o29x6077, o29x5121, o29x9398,
    o29x8967, o29x8968, o29x9012, o29x5046, o29x4993, o29x5047, o29x8971, o29x9068, o29x9633,
    o29x8972, o29x5003, o29x5069, o29x9634] q29x10f2Part0004 q29x10f2Part0009 q29x10f2Part0014
    q29x10f2Part0019)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0021 : Tree := (.leaf [o29x5009, o29x5021, o29x8991,
    o29x9008, o29x9133, o29x9012])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0022 : Tree := (.leaf
    [o29x9077,o29x8985,o29x9008,o29x9147,o29x9034,o29x6159,o29x9401])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0023 : Tree := (.leaf
    [o29x9077,o29x9082,o29x9008,o29x9147,o29x9034,o29x9401])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0024 : Tree := (.leaf
    [o29x5009,o29x9082,o29x8991,o29x9202,o29x5121,o29x9012])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0025 : Tree := (.split [o29x4943, o29x4944, o29x5023,
    o29x8950, o29x9279, o29x6077, o29x8967,
   o29x9633, o29x5069] q29x10f2Part0021 q29x10f2Part0022 q29x10f2Part0023 q29x10f2Part0024)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0026 : Tree := (.leaf [o29x8985, o29x5023])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0027 : Tree := (.leaf [o29x8985,o29x9069,o29x6183])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0028 : Tree := (.leaf [o29x8985,o29x9069,o29x9082])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0029 : Tree := (.leaf [o29x8985,o29x5023,o29x9082,o29x5069])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0030 : Tree := (.split [o29x5207, o29x9077, o29x4944,
    o29x9147, o29x9034, o29x8967, o29x6159, o29x9401,
   o29x9633, o29x9142] q29x10f2Part0026 q29x10f2Part0027 q29x10f2Part0028 q29x10f2Part0029)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0031 : Tree := (.leaf [o29x4944, o29x5023, o29x9034,
    o29x8967])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0032 : Tree := (.leaf [o29x9069,o29x6159])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0033 : Tree := (.leaf [o29x9069,o29x9416])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0034 : Tree := (.leaf [o29x9213,o29x5023,o29x5816])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0035 : Tree := (.split [o29x5207, o29x9077, o29x5923,
    o29x9082, o29x8981, o29x9401, o29x9633, o29x9142,
   o29x5069] q29x10f2Part0031 q29x10f2Part0032 q29x10f2Part0033 q29x10f2Part0034)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0036 : Tree := (.leaf [o29x5009, o29x5021, o29x6077,
    o29x5918])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0037 : Tree := (.leaf [o29x9147,o29x9142])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0038 : Tree := (.leaf [o29x5923,o29x9435,o29x5918])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0039 : Tree := (.leaf [o29x5009,o29x5021,o29x9435,o29x5918])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0040 : Tree := (.split [o29x4944, o29x5397, o29x5023,
    o29x9082, o29x8950, o29x5806, o29x9202, o29x8967,
   o29x9401, o29x9633, o29x5069] q29x10f2Part0036 q29x10f2Part0037 q29x10f2Part0038
    q29x10f2Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0041 : Tree := (.split [o29x5092, o29x8940, o29x5144,
    o29x5208, o29x9276, o29x5374, o29x5383, o29x9046,
   o29x8998, o29x4952, o29x9144, o29x4958, o29x8946, o29x9007, o29x8948, o29x8949, o29x9128,
   o29x5966, o29x9009, o29x8951, o29x4967, o29x9157, o29x9407, o29x5118, o29x8963, o29x5122,
   o29x8965, o29x9398, o29x5123, o29x8968, o29x4993, o29x9097, o29x8972, o29x5002, o29x9081,
   o29x9634] q29x10f2Part0025 q29x10f2Part0030 q29x10f2Part0035 q29x10f2Part0040)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0042 : Tree := (.leaf [o29x5009, o29x4944, o29x5669,
    o29x5021, o29x9693,
   o29x8965])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0043 : Tree := (.leaf
    [o29x5923,o29x9144,o29x8963,o29x8965,o29x9428,o29x9633])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0044 : Tree := (.leaf
    [o29x5724,o29x5923,o29x5669,o29x9144,o29x5605,o29x8965,o29x9428])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0045 : Tree := (.leaf [o29x5623,o29x5724,o29x5669,o29x5605])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0046 : Tree := (.split [o29x9213, o29x9126, o29x9277,
    o29x4952, o29x4958, o29x5593,
   o29x9128, o29x5966, o29x8951, o29x8952, o29x9029, o29x5118, o29x8967, o29x8968, o29x9226,
   o29x9337, o29x8972, o29x9634] q29x10f2Part0042 q29x10f2Part0043 q29x10f2Part0044
    q29x10f2Part0045)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0047 : Tree := (.leaf [o29x5207, o29x9277, o29x8963,
    o29x9633, o29x8972])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0048 : Tree := (.leaf
    [o29x9069,o29x8963,o29x9416,o29x8972,o29x9142])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0049 : Tree := (.leaf [o29x9069,o29x9277,o29x9425,o29x9416])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0050 : Tree := (.leaf [o29x5207,o29x5669,o29x9277])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0051 : Tree := (.split [o29x9077, o29x9213, o29x8998,
    o29x4952, o29x9144, o29x9128, o29x9147, o29x5966,
   o29x8951, o29x5118, o29x8965, o29x8968, o29x9428, o29x5157, o29x9097, o29x9634]
    q29x10f2Part0047 q29x10f2Part0048 q29x10f2Part0049 q29x10f2Part0050)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0052 : Tree := (.leaf [o29x9077, o29x8940, o29x4958,
    o29x5605, o29x8951,
   o29x5118, o29x8965, o29x9226, o29x9097, o29x9634])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0053 : Tree := (.leaf [o29x9077, o29x8940, o29x5838,
    o29x5363, o29x5843, o29x9617, o29x9434, o29x9425,
   o29x8951, o29x9634])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0054 : Tree := (.leaf
    [o29x5842,o29x5838,o29x5363,o29x5843,o29x9434,o29x5605,o29x9425])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0055 : Tree := (.leaf
    [o29x5842,o29x4958,o29x9434,o29x5605,o29x5193,o29x8951,o29x9416,o29x9097,o29x9634])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0056 : Tree := (.split [o29x9069, o29x5923, o29x5669,
    o29x9277, o29x9144, o29x9147, o29x9431, o29x9029,
   o29x9428, o29x5837, o29x9694] q29x10f2Part0052 q29x10f2Part0053 q29x10f2Part0054
    q29x10f2Part0055)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0057 : Tree := (.leaf [o29x5623, o29x5957, o29x5852,
    o29x8967, o29x9226, o29x8972])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0058 : Tree := (.leaf
    [o29x5623,o29x9029,o29x8967,o29x9226,o29x9337])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0059 : Tree := (.leaf [o29x5842,o29x5623])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0060 : Tree := (.leaf [o29x5623,o29x5852,o29x8967])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0061 : Tree := (.split [o29x5724, o29x5923, o29x9213,
    o29x5669, o29x9277, o29x4958, o29x5593, o29x5605,
   o29x5193, o29x8951, o29x9431, o29x5118, o29x9428, o29x9097, o29x9694, o29x9634]
    q29x10f2Part0057 q29x10f2Part0058 q29x10f2Part0059 q29x10f2Part0060)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0062 : Tree := (.split [o29x5092, o29x5723, o29x8942,
    o29x5397, o29x5208, o29x5374, o29x9315, o29x5023,
   o29x8946, o29x5198, o29x8948, o29x9227, o29x5819, o29x9435, o29x9009, o29x8981, o29x9157,
   o29x5816, o29x9454, o29x5806, o29x9407, o29x9202, o29x5122, o29x9398, o29x9461, o29x9401,
   o29x5069, o29x9081] q29x10f2Part0046 q29x10f2Part0051 q29x10f2Part0056 q29x10f2Part0061)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0063 : Tree := (.leaf [o29x8968, o29x4993])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0064 : Tree := (.leaf [o29x8968,o29x4993])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0065 : Tree := (.leaf [o29x5949,o29x8968])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0066 : Tree := (.leaf [o29x5863,o29x5949])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0067 : Tree := (.split [o29x5092, o29x5009, o29x4944,
    o29x5623, o29x9223, o29x5374,
   o29x4952, o29x5021, o29x8991, o29x5730, o29x5062, o29x6077, o29x9012, o29x5219, o29x8972,
   o29x5956, o29x5003] q29x10f2Part0063 q29x10f2Part0064 q29x10f2Part0065 q29x10f2Part0066)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0068 : Tree := (.leaf [o29x8998, o29x5062,
   o29x9012, o29x4993, o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0069 : Tree := (.leaf [o29x8998,o29x5121,o29x9012,o29x4993])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0070 : Tree := (.leaf [o29x9029,o29x9337,o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0071 : Tree := (.leaf
    [o29x5949,o29x5062,o29x9012,o29x5219,o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0072 : Tree := (.split [o29x5092, o29x5009, o29x4944,
    o29x5374, o29x5669, o29x4952, o29x5021, o29x5805,
   o29x9157, o29x5122, o29x8968, o29x8972, o29x5003, o29x9081] q29x10f2Part0068 q29x10f2Part0069
    q29x10f2Part0070 q29x10f2Part0071)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0073 : Tree := (.leaf [o29x4944, o29x9157, o29x5062,
   o29x9012, o29x5219])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0074 : Tree := (.leaf [o29x9157,o29x8972])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0075 : Tree := (.leaf [o29x5863,o29x9157])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0076 : Tree := (.leaf [o29x5863,o29x5062])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0077 : Tree := (.split [o29x5092, o29x5949, o29x5550,
    o29x5956, o29x9515] q29x10f2Part0073 q29x10f2Part0074 q29x10f2Part0075 q29x10f2Part0076)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0078 : Tree := (.leaf [o29x5092])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0079 : Tree := (.leaf [o29x5092])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0080 : Tree := (.leaf [o29x9167,o29x9292])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0081 : Tree := (.leaf [o29x9677,o29x9292])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0082 : Tree := (.split [o29x5863, o29x5949, o29x4944,
    o29x5623, o29x5397, o29x5021, o29x5550, o29x8949,
   o29x5693, o29x5941, o29x5062, o29x9484, o29x9695, o29x5121, o29x9678, o29x5956]
    q29x10f2Part0078 q29x10f2Part0079 q29x10f2Part0080 q29x10f2Part0081)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0083 : Tree := (.split [o29x5723, o29x5724, o29x5208,
    o29x9276, o29x9332, o29x9277, o29x5023, o29x4958,
   o29x8946, o29x5198, o29x5848, o29x5461, o29x5593, o29x5819, o29x9435, o29x5193, o29x9009,
   o29x8951, o29x9431, o29x8981, o29x8952, o29x5806, o29x9407, o29x9202, o29x5954, o29x9576,
   o29x8960, o29x5118, o29x9279, o29x9693, o29x5957, o29x5852, o29x8967, o29x9599, o29x9461,
   o29x5854, o29x5955, o29x5047, o29x5858, o29x9638, o29x5746, o29x8973, o29x5859, o29x8976,
   o29x5069, o29x9634] q29x10f2Part0067 q29x10f2Part0072 q29x10f2Part0077 q29x10f2Part0082)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0084 : Tree := (.split [o29x8978, o29x5005, o29x9156,
    o29x9297, o29x9308, o29x9302, o29x9005,
    o29x8941, o29x9359, o29x5015, o29x5778, o29x9108, o29x4953, o29x5022, o29x5025, o29x9098,
    o29x8999, o29x5781, o29x5782, o29x9173, o29x9388, o29x5786, o29x5787, o29x9692, o29x5358,
    o29x9590, o29x9159, o29x9342, o29x5196, o29x5436, o29x5399, o29x9598, o29x9363, o29x9395,
    o29x9304, o29x5796, o29x5051, o29x5071, o29x9396] q29x10f2Part0020 q29x10f2Part0041
    q29x10f2Part0062 q29x10f2Part0083)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0085 : Tree := (.leaf [o29x9388, o29x8952, o29x5002])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0086 : Tree := (.leaf [o29x5102,o29x5386,o29x5002])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0087 : Tree := (.leaf [o29x5843,o29x5002])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0088 : Tree := (.leaf [o29x9388,o29x5002])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0089 : Tree := (.split [o29x5005, o29x9302, o29x9005,
    o29x5267, o29x5320, o29x5149, o29x4952, o29x8946, o29x5966,
   o29x8951, o29x6159, o29x6183, o29x9633] q29x10f2Part0085 q29x10f2Part0086 q29x10f2Part0087
    q29x10f2Part0088)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0090 : Tree := (.leaf [o29x5102])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0091 : Tree := (.leaf [o29x8986,o29x5102,o29x9176,o29x9422])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0092 : Tree := (.leaf [o29x9176,o29x9422])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0093 : Tree := (.leaf [o29x5102])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0094 : Tree := (.split [o29x5267, o29x5320, o29x5149,
    o29x4952, o29x5966, o29x5324, o29x9035, o29x5386,
   o29x6159, o29x6183, o29x9657, o29x5079] q29x10f2Part0090 q29x10f2Part0091 q29x10f2Part0092
    q29x10f2Part0093)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0095 : Tree := (.leaf [o29x9005, o29x5149, o29x5966,
    o29x9035])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0096 : Tree := (.leaf [o29x9197,o29x5149,o29x9176,o29x9035])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0097 : Tree := (.leaf [o29x9197,o29x9176,o29x9679])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0098 : Tree := (.leaf
    [o29x9005,o29x5966,o29x9388,o29x9035,o29x9679])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0099 : Tree := (.split [o29x5320, o29x5843, o29x4952,
    o29x9617, o29x5324, o29x5251, o29x5349, o29x5896,
   o29x6159, o29x6183] q29x10f2Part0095 q29x10f2Part0096 q29x10f2Part0097 q29x10f2Part0098)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0100 : Tree := (.leaf [o29x5723,
   o29x9359, o29x5320, o29x5149, o29x8951, o29x9388, o29x6159, o29x9212, o29x9633, o29x5002])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0101 : Tree := (.leaf
    [o29x5320,o29x5149,o29x9617,o29x6159,o29x6183])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0102 : Tree := (.leaf
    [o29x9359,o29x5320,o29x9617,o29x9388,o29x9212])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0103 : Tree := (.leaf
    [o29x5723,o29x9359,o29x4958,o29x8951,o29x9388,o29x5069])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0104 : Tree := (.split [o29x5005, o29x9302, o29x9005,
    o29x5843, o29x4952, o29x5966, o29x9035] q29x10f2Part0100 q29x10f2Part0101 q29x10f2Part0102
    q29x10f2Part0103)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0105 : Tree := (.split [o29x8978, o29x5207, o29x9156,
    o29x9297, o29x5008, o29x8940,
   o29x9158, o29x5015, o29x5374, o29x4953, o29x5022, o29x9064, o29x5025, o29x5278, o29x5105,
   o29x4965, o29x9169, o29x9009, o29x5357, o29x9389, o29x5195, o29x5118, o29x5122, o29x8968,
   o29x5436, o29x4994, o29x9139, o29x9142, o29x9696, o29x5796, o29x9654, o29x9634]
    q29x10f2Part0089 q29x10f2Part0094 q29x10f2Part0099 q29x10f2Part0104)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0106 : Tree := (.leaf [o29x8978,
   o29x9197, o29x5149, o29x5187, o29x9035, o29x8968, o29x9654])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0109 : Tree := (.leaf [o29x5929])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0110 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0111 : Tree := (.split
    [o29x9197,o29x9311,o29x5149,o29x8989,o29x9035,o29x9037] q29x10f2Part0107 q29x10f2Part0108
    q29x10f2Part0109 q29x10f2Part0110)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0112 : Tree := (.leaf [o29x5149,o29x8989,o29x5257])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0113 : Tree := (.leaf [o29x5929,o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0114 : Tree := (.leaf [o29x5929,o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0115 : Tree := (.leaf [o29x5929,o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0116 : Tree := (.split [o29x9197,o29x9311,o29x9388,o29x9679]
    q29x10f2Part0112 q29x10f2Part0113 q29x10f2Part0114 q29x10f2Part0115)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0117 : Tree := (.leaf [o29x8978,o29x9197,o29x9311])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0118 : Tree := (.split [o29x5203, o29x5817, o29x9203,
    o29x8940, o29x9158, o29x9019, o29x9020, o29x5403,
   o29x5891, o29x9108, o29x5320, o29x9617, o29x5022, o29x4955, o29x9064, o29x9087, o29x9424,
   o29x9579, o29x5278, o29x5105, o29x5106, o29x9176, o29x4965, o29x9169, o29x5324, o29x9161,
   o29x9164, o29x9183, o29x5886, o29x5896, o29x9309, o29x5381, o29x5122, o29x5386, o29x9422,
   o29x9455, o29x5436, o29x6159, o29x6183, o29x9139, o29x9696, o29x5887] q29x10f2Part0106
    q29x10f2Part0111 q29x10f2Part0116 q29x10f2Part0117)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0119 : Tree := (.leaf [o29x8978])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0120 : Tree := (.leaf [o29x5929])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0121 : Tree := (.leaf [o29x5929])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0122 : Tree := (.leaf [o29x8978])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0123 : Tree := (.split [o29x9158,
   o29x5320, o29x5324, o29x9675, o29x5436, o29x9696] q29x10f2Part0119 q29x10f2Part0120
    q29x10f2Part0121 q29x10f2Part0122)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0124 : Tree := (.leaf [o29x5929,o29x5324,o29x5436,o29x9696])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0125 : Tree := (.leaf [o29x5929,o29x5436,o29x9401,o29x9440])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0126 : Tree := (.leaf [o29x5929,o29x5324,o29x5436,o29x9696])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0127 : Tree := (.split [o29x9197, o29x5203, o29x5817,
    o29x9340, o29x5842, o29x9297, o29x9330, o29x5843,
   o29x9425, o29x9176, o29x4965, o29x9388, o29x5880, o29x9212, o29x9679] q29x10f2Part0123
    q29x10f2Part0124 q29x10f2Part0125 q29x10f2Part0126)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0128 : Tree := (.leaf [o29x5723, o29x9158,
   o29x4952, o29x8946, o29x9435, o29x8981])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0129 : Tree := (.leaf [o29x9158,o29x4952,o29x5896])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0130 : Tree := (.leaf
    [o29x5723,o29x9158,o29x5552,o29x9435,o29x5896])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0131 : Tree := (.leaf
    [o29x5723,o29x5778,o29x4952,o29x9435,o29x8981])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0132 : Tree := (.split [o29x5207, o29x9302, o29x9005,
    o29x8940, o29x5015, o29x5966,
   o29x9009, o29x5118, o29x8968, o29x9679, o29x9142, o29x9634] q29x10f2Part0128 q29x10f2Part0129
    q29x10f2Part0130 q29x10f2Part0131)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0133 : Tree := (.leaf [o29x9005, o29x5015, o29x5320,
    o29x5966, o29x5118, o29x8968,
   o29x9634])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0134 : Tree := (.leaf [o29x9197,o29x9311])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0135 : Tree := (.leaf [o29x9197,o29x5842])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0136 : Tree := (.leaf [o29x9197,o29x5842])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0137 : Tree := (.split [o29x5203, o29x8940, o29x9158,
    o29x5552, o29x9009, o29x5595, o29x5896, o29x9212,
   o29x9679, o29x9142] q29x10f2Part0133 q29x10f2Part0134 q29x10f2Part0135 q29x10f2Part0136)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0138 : Tree := (.leaf [o29x9197,o29x5842,o29x9679,o29x5615])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0139 : Tree := (.leaf [o29x5778])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0140 : Tree := (.leaf [o29x5207,o29x9330,o29x8940,o29x9142])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0141 : Tree := (.leaf [o29x9197,o29x5615])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0142 : Tree := (.leaf [o29x9330,o29x9277,o29x5501,o29x5968])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0143 : Tree := (.split [o29x5842, o29x5723, o29x9302,
    o29x9005, o29x9359, o29x5015, o29x9449, o29x9434,
   o29x9009, o29x8981, o29x9679] q29x10f2Part0139 q29x10f2Part0140 q29x10f2Part0141
    q29x10f2Part0142)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0144 : Tree := (.split [o29x8978, o29x9340, o29x9156,
    o29x9297, o29x5008, o29x9203, o29x5374, o29x5843,
   o29x4953, o29x9617, o29x5022, o29x9064, o29x5198, o29x5818, o29x9425, o29x4965, o29x9169,
   o29x9388, o29x5806, o29x5787, o29x9427, o29x5122, o29x9428, o29x5196, o29x5436, o29x9401,
   o29x9696, o29x5796] q29x10f2Part0132 q29x10f2Part0137 q29x10f2Part0138 q29x10f2Part0143)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0145 : Tree := (.split [o29x5092, o29x5309, o29x9077,
    o29x9069, o29x8941, o29x8942, o29x5838, o29x5923,
   o29x5208, o29x5383, o29x5363, o29x9315, o29x9306, o29x9144, o29x9082, o29x5815, o29x9410,
   o29x9346, o29x5814, o29x8948, o29x9411, o29x9412, o29x9146, o29x9147, o29x9148, o29x9173,
   o29x9157, o29x9029, o29x9317, o29x5155, o29x5185, o29x5871, o29x9642, o29x4978, o29x5872,
   o29x9413, o29x9202, o29x4986, o29x5358, o29x5825, o29x5836, o29x9159, o29x9414, o29x5217,
   o29x9415, o29x9179, o29x9439, o29x9180, o29x5399, o29x9416, o29x9417, o29x5879, o29x5075,
   o29x9081, o29x5051] q29x10f2Part0105 q29x10f2Part0118 q29x10f2Part0127 q29x10f2Part0144)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0146 : Tree := (.leaf [o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0147 : Tree := (.leaf [o29x9197,o29x5615])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0148 : Tree := (.leaf [o29x9197,o29x5615])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0149 : Tree := (.leaf [o29x5670])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0150 : Tree := (.split [o29x8978, o29x5092, o29x5309,
   o29x5723, o29x8941, o29x5208, o29x5669, o29x9277, o29x5550, o29x5022, o29x9144, o29x5198,
   o29x5814, o29x5968] q29x10f2Part0146 q29x10f2Part0147 q29x10f2Part0148 q29x10f2Part0149)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0151 : Tree := (.leaf [o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0152 : Tree := (.leaf [o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0153 : Tree := (.leaf [o29x5135])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0154 : Tree := (.leaf [o29x9703])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0155 : Tree := (.split [o29x8978,o29x9197,o29x5615]
    q29x10f2Part0151 q29x10f2Part0152 q29x10f2Part0153 q29x10f2Part0154)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0156 : Tree := (.leaf [o29x9077, o29x8941, o29x9314,
    o29x5106, o29x5895, o29x9416])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0157 : Tree := (.leaf [o29x9197,o29x9077,o29x8941])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0158 : Tree := (.leaf
    [o29x9314,o29x9360,o29x5106,o29x9668,o29x9065,o29x5895,o29x5518])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0159 : Tree := (.leaf
    [o29x5722,o29x5383,o29x9668,o29x9211,o29x5895])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0160 : Tree := (.split [o29x5092, o29x5929, o29x9338,
    o29x5309, o29x5488, o29x5669, o29x5670, o29x9650,
   o29x9318, o29x9161, o29x9664, o29x5575, o29x5930, o29x9350, o29x9703, o29x5927, o29x5615]
    q29x10f2Part0156 q29x10f2Part0157 q29x10f2Part0158 q29x10f2Part0159)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0161 : Tree := (.leaf [o29x5223, o29x9015])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0162 : Tree := (.leaf [o29x9338,o29x5615])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0163 : Tree := (.leaf [o29x5622,o29x9668,o29x9318])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0164 : Tree := (.leaf [o29x5622,o29x9391,o29x9324])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0165 : Tree := (.split [o29x5092, o29x5929, o29x5722,
    o29x9275, o29x5723, o29x5488, o29x5208, o29x5669,
   o29x9277, o29x9300, o29x5550, o29x5670, o29x5198, o29x9211, o29x5895, o29x5968, o29x5930,
   o29x9397, o29x5927, o29x9270, o29x9271] q29x10f2Part0161 q29x10f2Part0162 q29x10f2Part0163
    q29x10f2Part0164)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0166 : Tree := (.split [o29x9156, o29x9308, o29x9069,
    o29x8942,
   o29x9359, o29x5397, o29x5923, o29x5891, o29x5374, o29x5363, o29x5843, o29x9175, o29x9666,
   o29x9315, o29x9185, o29x9617, o29x9449, o29x9082, o29x9424, o29x9410, o29x9430, o29x9441,
   o29x9334, o29x5818, o29x8948, o29x5780, o29x9411, o29x5390, o29x9412, o29x5501, o29x5202,
   o29x9701, o29x6141, o29x9182, o29x9260, o29x9673, o29x5941, o29x9202, o29x5393, o29x6170,
   o29x5376, o29x9442, o29x5122, o29x5577, o29x8994, o29x9415, o29x9179, o29x9180, o29x9577,
   o29x9401, o29x9403, o29x9354, o29x5796, o29x9702] q29x10f2Part0150 q29x10f2Part0155
    q29x10f2Part0160 q29x10f2Part0165)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0167 : Tree := (.leaf [o29x9401, o29x9702,
   o29x5135])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0168 : Tree := (.leaf [o29x9702])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0171 : Tree := (.leaf [o29x9702])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0172 : Tree := (.split [o29x9401,o29x9081]
    q29x10f2Part0168 q29x10f2Part0169 q29x10f2Part0170 q29x10f2Part0171)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0173 : Tree := (.leaf [o29x9401,o29x9702])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0175 : Tree := (.leaf [o29x5630])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0176 : Tree := (.leaf [o29x5630])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0177 : Tree := (.split [o29x6195] q29x10f2Part0173
    q29x10f2Part0174 q29x10f2Part0175 q29x10f2Part0176)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0178 : Tree := (.leaf [o29x5135])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0179 : Tree := (.leaf [o29x5135])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0180 : Tree := (.leaf [o29x6195])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0181 : Tree := (.leaf [o29x5808])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0182 : Tree := (.split [o29x9401,o29x9702]
    q29x10f2Part0178 q29x10f2Part0179 q29x10f2Part0180 q29x10f2Part0181)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0183 : Tree := (.split [o29x9197, o29x5203, o29x5092,
    o29x5929, o29x9193, o29x9077, o29x9069, o29x8942,
   o29x5363, o29x8998, o29x9315, o29x9412, o29x5615, o29x9446] q29x10f2Part0167 q29x10f2Part0172
    q29x10f2Part0177 q29x10f2Part0182)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0184 : Tree := (.leaf [o29x5397])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0185 : Tree := (.leaf [o29x9197,o29x5203])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0186 : Tree := (.leaf [o29x5203,o29x9604])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0187 : Tree := (.leaf [o29x5207,o29x5397])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0188 : Tree := (.split [o29x9175, o29x9449, o29x9333,
    o29x8948,
   o29x9411, o29x9431, o29x5202, o29x5742, o29x6195, o29x9702] q29x10f2Part0184 q29x10f2Part0185
    q29x10f2Part0186 q29x10f2Part0187)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0190 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0193 : Tree := (.split [o29x5203,o29x9604,o29x9175,o29x6195]
    q29x10f2Part0189 q29x10f2Part0190 q29x10f2Part0191 q29x10f2Part0192)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0194 : Tree := (.leaf [o29x5808])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0197 : Tree := (.leaf [o29x5808])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0198 : Tree := (.split [o29x5203,o29x9604,o29x6052,o29x6195]
    q29x10f2Part0194 q29x10f2Part0195 q29x10f2Part0196 q29x10f2Part0197)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0199 : Tree := (.leaf [o29x5622, o29x9366])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0200 : Tree := (.leaf [o29x9348,o29x5094])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0201 : Tree := (.leaf [o29x5622,o29x5759,o29x9348,o29x9366])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0202 : Tree := (.leaf [o29x5622,o29x9366])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0203 : Tree := (.split [o29x5207, o29x9277, o29x9449,
    o29x5651, o29x9333, o29x8948, o29x9431, o29x8981,
   o29x5580, o29x6195] q29x10f2Part0199 q29x10f2Part0200 q29x10f2Part0201 q29x10f2Part0202)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0204 : Tree := (.split [o29x5092, o29x5929, o29x9338,
    o29x9193, o29x9069, o29x9275, o29x9302, o29x5543,
   o29x5488, o29x9313, o29x9359, o29x5923, o29x5891, o29x9360, o29x9251, o29x5367, o29x5669,
   o29x5363, o29x5843, o29x9332, o29x9300, o29x9315, o29x5550, o29x5670, o29x9668, o29x9430,
   o29x5337, o29x9065, o29x9334, o29x5780, o29x5781, o29x5782, o29x9318, o29x9319, o29x9161,
   o29x9556, o29x9664, o29x5895, o29x9630, o29x9704, o29x9165, o29x5575, o29x9673, o29x6118,
   o29x9442, o29x5518, o29x5577, o29x5852, o29x5930, o29x9350, o29x9685, o29x9415, o29x9271,
   o29x9681, o29x5615, o29x9446, o29x9688] q29x10f2Part0188 q29x10f2Part0193 q29x10f2Part0198
    q29x10f2Part0203)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0205 : Tree := (.leaf [o29x9366, o29x9391, o29x5968])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0206 : Tree := (.leaf [o29x5575])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0207 : Tree := (.leaf [o29x9664,o29x9366,o29x5575])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0208 : Tree := (.leaf [o29x9664,o29x9366,o29x5575])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0209 : Tree := (.split [o29x5622, o29x9338, o29x9005,
    o29x5397,
   o29x5923, o29x5843, o29x9211] q29x10f2Part0205 q29x10f2Part0206 q29x10f2Part0207
    q29x10f2Part0208)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0210 : Tree := (.leaf [o29x5622, o29x9411, o29x9211])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0211 : Tree := (.leaf
    [o29x9360,o29x9065,o29x9411,o29x9556,o29x9446])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0212 : Tree := (.leaf
    [o29x5622,o29x9360,o29x9065,o29x9411,o29x9556])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0213 : Tree := (.leaf [o29x5622,o29x9211,o29x9366])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0214 : Tree := (.split [o29x9338, o29x9069, o29x5397,
    o29x5923, o29x5363, o29x5843, o29x9175, o29x9253,
   o29x9412, o29x9664, o29x5575, o29x5518, o29x5615] q29x10f2Part0210 q29x10f2Part0211
    q29x10f2Part0212 q29x10f2Part0213)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0215 : Tree := (.leaf [o29x5397, o29x9211])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0216 : Tree := (.leaf [o29x5397,o29x9556])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0217 : Tree := (.leaf [o29x5207,o29x5651,o29x9556])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0218 : Tree := (.leaf [o29x5397,o29x9556])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0219 : Tree := (.split [o29x5622, o29x9338, o29x5923,
    o29x5843, o29x9664, o29x9320, o29x9366, o29x5575] q29x10f2Part0215 q29x10f2Part0216
    q29x10f2Part0217 q29x10f2Part0218)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0220 : Tree := (.leaf [o29x5923])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0221 : Tree := (.leaf [o29x5923,o29x5843])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0222 : Tree := (.leaf [o29x5923,o29x9320])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0223 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0224 : Tree := (.split [o29x5622, o29x9338, o29x9005,
    o29x5397, o29x9211, o29x9664, o29x9366, o29x5575] q29x10f2Part0220 q29x10f2Part0221
    q29x10f2Part0222 q29x10f2Part0223)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0225 : Tree := (.split [o29x5092, o29x5929, o29x9156,
    o29x9193, o29x9308, o29x9275, o29x9302, o29x5543,
   o29x5488, o29x9314, o29x9359, o29x5891, o29x9251, o29x5367, o29x5669, o29x9332, o29x9277,
   o29x9300, o29x9315, o29x5550, o29x9449, o29x5670, o29x5198, o29x9430, o29x9334, o29x5780,
   o29x9290, o29x5782, o29x5501, o29x9431, o29x8981, o29x9318, o29x9161, o29x5895, o29x9186,
   o29x9165, o29x9673, o29x9324, o29x5786, o29x5742, o29x9690, o29x9442, o29x5852, o29x5930,
   o29x5931, o29x5927, o29x9270, o29x9271] q29x10f2Part0209 q29x10f2Part0214 q29x10f2Part0219
    q29x10f2Part0224)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0226 : Tree := (.split [o29x5817, o29x9340, o29x5365,
    o29x5842, o29x9297, o29x9203, o29x9330, o29x9247,
   o29x9609, o29x9208, o29x5748, o29x5838, o29x9331, o29x9697, o29x9306, o29x5405, o29x5552,
   o29x5815, o29x9432, o29x9698, o29x9361, o29x9433, o29x5727, o29x5961, o29x9357, o29x9434,
   o29x5916, o29x9425, o29x9426, o29x9147, o29x9435, o29x5917, o29x9388, o29x5033, o29x9699,
   o29x5846, o29x9683, o29x9437, o29x9700, o29x5392, o29x5065, o29x9427, o29x9438, o29x5358,
   o29x5825, o29x9342, o29x9428, o29x5828, o29x5184, o29x5196, o29x5840, o29x9439, o29x5919,
   o29x5878, o29x5920, o29x9405, o29x9440] q29x10f2Part0166 q29x10f2Part0183 q29x10f2Part0204
    q29x10f2Part0225)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0227 : Tree := (.leaf [o29x4944, o29x5021, o29x5121])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0228 : Tree := (.leaf [o29x5121])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0229 : Tree := (.leaf [o29x5520])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0230 : Tree := (.leaf [o29x5651,o29x5520])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0231 : Tree := (.split [o29x8978, o29x5009, o29x9231,
   o29x5864, o29x9173, o29x5062, o29x9677, o29x9484, o29x8960, o29x5047, o29x5051]
    q29x10f2Part0227 q29x10f2Part0228 q29x10f2Part0229 q29x10f2Part0230)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0232 : Tree := (.leaf [o29x8978, o29x9231, o29x5022,
    o29x5062, o29x9677, o29x8960])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0233 : Tree := (.leaf
    [o29x8978,o29x8942,o29x5022,o29x9636,o29x8960,o29x5859])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0234 : Tree := (.leaf
    [o29x5842,o29x9203,o29x8942,o29x9231,o29x9331,o29x9428])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0235 : Tree := (.leaf
    [o29x8978,o29x8942,o29x9231,o29x5062,o29x9484,o29x8960])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0236 : Tree := (.split [o29x5724, o29x5864, o29x9173,
    o29x9675, o29x9323, o29x9368, o29x5047, o29x5051] q29x10f2Part0232 q29x10f2Part0233
    q29x10f2Part0234 q29x10f2Part0235)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0237 : Tree := (.leaf [o29x8978, o29x9484])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0238 : Tree := (.leaf [o29x5842,o29x5591,o29x9428])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0239 : Tree := (.leaf [o29x5842,o29x5488,o29x5591])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0240 : Tree := (.leaf [o29x8978,o29x5624,o29x9484])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0241 : Tree := (.split [o29x5604, o29x9203, o29x8942,
    o29x9231, o29x9331, o29x9573, o29x5864, o29x9675,
   o29x9323, o29x9368] q29x10f2Part0237 q29x10f2Part0238 q29x10f2Part0239 q29x10f2Part0240)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0242 : Tree := (.leaf [o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0243 : Tree := (.leaf [o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0244 : Tree := (.leaf [o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0245 : Tree := (.leaf [o29x5622])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0246 : Tree := (.split [o29x8978, o29x9231, o29x9250,
    o29x9573, o29x5651, o29x5864, o29x5062, o29x5624,
   o29x9677, o29x9484, o29x5047, o29x8973] q29x10f2Part0242 q29x10f2Part0243 q29x10f2Part0244
    q29x10f2Part0245)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0247 : Tree := (.split [o29x5005,
   o29x5863, o29x5949, o29x5723, o29x5623, o29x5543, o29x9015, o29x9457, o29x5777, o29x9359,
   o29x8943, o29x5778, o29x9108, o29x5804, o29x9358, o29x9167, o29x4953, o29x9181, o29x5555,
   o29x5950, o29x5951, o29x5848, o29x5461, o29x9307, o29x5091, o29x5605, o29x9435, o29x8951,
   o29x9388, o29x9130, o29x5868, o29x5702, o29x9413, o29x5954, o29x5852, o29x5196, o29x5854,
   o29x5955, o29x5808, o29x5956, o29x9515, o29x5069] q29x10f2Part0231 q29x10f2Part0236
    q29x10f2Part0241 q29x10f2Part0246)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0248 : Tree := (.leaf [o29x8978, o29x5092, o29x5724,
    o29x5923, o29x9634])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0249 : Tree := (.leaf
    [o29x8978,o29x5092,o29x5604,o29x5724,o29x5923])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0250 : Tree := (.leaf
    [o29x8978,o29x5604,o29x5923,o29x9331,o29x9636])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0251 : Tree := (.leaf
    [o29x5863,o29x5949,o29x5604,o29x9331,o29x9307,o29x5091,o29x5047])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0252 : Tree := (.split [o29x5005, o29x5365, o29x5623,
    o29x5543, o29x9015, o29x9457,
   o29x5777, o29x5015, o29x5778, o29x5022, o29x9181, o29x8948, o29x5951, o29x5193, o29x5820,
   o29x8951, o29x9173, o29x9368, o29x9706, o29x5954, o29x9653, o29x5852, o29x9707, o29x9342,
   o29x5069] q29x10f2Part0248 q29x10f2Part0249 q29x10f2Part0250 q29x10f2Part0251)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0253 : Tree := (.leaf [o29x5623, o29x5015,
   o29x5778, o29x5193, o29x8951])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0254 : Tree := (.leaf [o29x5015,o29x5363,o29x5843,o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0255 : Tree := (.leaf
    [o29x5623,o29x5363,o29x5843,o29x5670,o29x9657])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0256 : Tree := (.leaf [o29x5604,o29x5193])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0257 : Tree := (.split [o29x8978, o29x5005, o29x5092,
    o29x9297, o29x9069, o29x8941, o29x5838, o29x5923,
   o29x5022, o29x8948, o29x9434, o29x9173, o29x9342, o29x5069] q29x10f2Part0253 q29x10f2Part0254
    q29x10f2Part0255 q29x10f2Part0256)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0258 : Tree := (.leaf [o29x5005, o29x9069, o29x9015,
    o29x5777, o29x9181, o29x8948, o29x5193,
   o29x9325, o29x4989])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0259 : Tree := (.leaf
    [o29x5309,o29x9069,o29x9015,o29x5777,o29x5363,o29x5843,o29x5022,o29x9181])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0260 : Tree := (.leaf
    [o29x5622,o29x9069,o29x5363,o29x5843,o29x9300,o29x9262,o29x9325,o29x5930])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0261 : Tree := (.leaf
    [o29x5622,o29x9015,o29x5777,o29x9300,o29x9181,o29x8957,o29x5930])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0262 : Tree := (.split [o29x5365, o29x5604, o29x9297,
    o29x9330, o29x5543, o29x9184, o29x5488, o29x9247,
   o29x5838, o29x5923, o29x9185, o29x5405, o29x5670, o29x5820, o29x9342, o29x9447, o29x9271,
   o29x9671] q29x10f2Part0258 q29x10f2Part0259 q29x10f2Part0260 q29x10f2Part0261)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0263 : Tree := (.leaf [o29x5863, o29x5365, o29x5949,
    o29x5488,
   o29x9231, o29x5864])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0264 : Tree := (.leaf
    [o29x5365,o29x9330,o29x5488,o29x8948,o29x5820,o29x9707,o29x9342])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0265 : Tree := (.leaf
    [o29x5622,o29x5365,o29x9330,o29x5488,o29x9300,o29x5405,o29x5862,o29x5864])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0266 : Tree := (.leaf
    [o29x5863,o29x5949,o29x5488,o29x5591,o29x9231,o29x5862,o29x5864])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0267 : Tree := (.split [o29x5005, o29x5604, o29x9297,
    o29x5623, o29x5543, o29x9015, o29x9457, o29x9247,
   o29x5777, o29x9331, o29x9181, o29x5390, o29x5951, o29x9307, o29x5193, o29x8957, o29x9368,
   o29x9706, o29x9700, o29x5852, o29x4989] q29x10f2Part0263 q29x10f2Part0264 q29x10f2Part0265
    q29x10f2Part0266)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0268 : Tree := (.split [o29x5223, o29x9340, o29x5842,
    o29x5723, o29x9203, o29x8942, o29x9359, o29x9108,
   o29x9332, o29x9358, o29x4953, o29x9315, o29x5211, o29x9441, o29x5961, o29x9357, o29x5605,
   o29x9435, o29x5501, o29x9376, o29x9388, o29x9130, o29x9675, o29x9186, o29x9323, o29x9367,
   o29x9390, o29x9619, o29x5968, o29x5969, o29x5393, o29x9159, o29x9461, o29x9428, o29x5196,
   o29x9703, o29x5956] q29x10f2Part0252 q29x10f2Part0257 q29x10f2Part0262 q29x10f2Part0267)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0269 : Tree := (.leaf [o29x5863, o29x5949, o29x9015,
    o29x9457, o29x9231,
   o29x8959, o29x9409])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0270 : Tree := (.leaf
    [o29x5365,o29x9231,o29x5405,o29x5930,o29x9462])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0271 : Tree := (.leaf
    [o29x5863,o29x5365,o29x5949,o29x9231,o29x9256,o29x9409])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0272 : Tree := (.leaf
    [o29x5863,o29x5949,o29x9457,o29x9231,o29x9256,o29x9409])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0273 : Tree := (.split [o29x5223,
   o29x9340, o29x5591, o29x5144, o29x5950, o29x5862, o29x5951, o29x9307, o29x5864, o29x5193,
   o29x9700, o29x4984, o29x5393] q29x10f2Part0269 q29x10f2Part0270 q29x10f2Part0271
    q29x10f2Part0272)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0274 : Tree := (.leaf [o29x9307, o29x5820,
   o29x9342])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0275 : Tree := (.leaf [o29x5092,o29x5923,o29x9185,o29x9342])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0276 : Tree := (.leaf
    [o29x5092,o29x9185,o29x9318,o29x9342,o29x9337])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0277 : Tree := (.leaf [o29x9307,o29x9256])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0278 : Tree := (.split [o29x5223, o29x9340, o29x5365,
    o29x9330, o29x9184, o29x5838, o29x5405, o29x5670,
   o29x9334, o29x5392, o29x5393, o29x5930, o29x5196, o29x5878] q29x10f2Part0274 q29x10f2Part0275
    q29x10f2Part0276 q29x10f2Part0277)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0279 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0280 : Tree := (.leaf [o29x9342,o29x9337])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0281 : Tree := (.leaf [o29x9284,o29x9245])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0282 : Tree := (.leaf [o29x9245,o29x9246])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0283 : Tree := (.split [o29x5092, o29x9340, o29x9330,
    o29x9249, o29x5405, o29x5670, o29x9334, o29x9256,
   o29x9318, o29x9664, o29x9585, o29x5930, o29x5196] q29x10f2Part0279 q29x10f2Part0280
    q29x10f2Part0281 q29x10f2Part0282)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0284 : Tree := (.leaf [o29x9340, o29x9231, o29x4984])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0285 : Tree := (.leaf [o29x9340,o29x9231,o29x4984])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0286 : Tree := (.leaf [o29x5092])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0287 : Tree := (.leaf [o29x9231,o29x9708,o29x9640])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0288 : Tree := (.split [o29x9245, o29x5223, o29x5863,
    o29x5949, o29x9249, o29x6122, o29x9663, o29x5864,
   o29x5872, o29x5970, o29x9266, o29x5707, o29x9295] q29x10f2Part0284 q29x10f2Part0285
    q29x10f2Part0286 q29x10f2Part0287)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0289 : Tree := (.split [o29x5622, o29x5842, o29x9297,
    o29x5722, o29x5623, o29x9203, o29x5543, o29x5488,
   o29x9247, o29x9609, o29x9359, o29x9251, o29x9331, o29x9332, o29x5650, o29x5552, o29x5555,
   o29x9333, o29x9361, o29x9253, o29x9430, o29x9289, o29x5390, o29x5227, o29x9254, o29x9434,
   o29x9435, o29x5501, o29x5696, o29x9186, o29x9366, o29x5868, o29x9262, o29x9673, o29x9368,
   o29x9325, o29x9265, o29x9270, o29x9271, o29x9671, o29x5681, o29x5956] q29x10f2Part0273
    q29x10f2Part0278 q29x10f2Part0283 q29x10f2Part0288)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0290 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0291 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0292 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0293 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0294 : Tree := (.split [o29x8978, o29x5005, o29x8943,
    o29x9573, o29x5651, o29x5624, o29x9484, o29x9515] q29x10f2Part0290 q29x10f2Part0291
    q29x10f2Part0292 q29x10f2Part0293)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0295 : Tree := (.leaf [o29x5005, o29x9015, o29x5777,
    o29x5624])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0296 : Tree := (.leaf [o29x5005,o29x9015,o29x5777])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0297 : Tree := (.leaf [o29x9245,o29x9340,o29x9256,o29x5393])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0298 : Tree := (.leaf [o29x5005,o29x9245,o29x5778])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0299 : Tree := (.split [o29x5223, o29x5842, o29x5488,
    o29x9251, o29x5650, o29x8957, o29x8959, o29x5954,
   o29x5707, o29x9674, o29x9515] q29x10f2Part0295 q29x10f2Part0296 q29x10f2Part0297
    q29x10f2Part0298)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0300 : Tree := (.leaf [o29x8959, o29x5954, o29x9515])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0301 : Tree := (.leaf [o29x5954])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0302 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0303 : Tree := (.leaf [o29x6127,o29x8959,o29x5954,o29x9515])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0304 : Tree := (.split [o29x9245, o29x5223, o29x5842,
    o29x5488, o29x9249, o29x9251, o29x5650, o29x9333,
   o29x9256, o29x9266, o29x5707, o29x9326, o29x9271] q29x10f2Part0300 q29x10f2Part0301
    q29x10f2Part0302 q29x10f2Part0303)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0305 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0306 : Tree := (.split [o29x5622, o29x5863, o29x5949,
    o29x5722, o29x5623, o29x9203, o29x5543, o29x9457,
   o29x9247, o29x9609, o29x5591, o29x5144, o29x9231, o29x9331, o29x9332, o29x5555, o29x6066,
   o29x5211, o29x9253, o29x9430, o29x5950, o29x5862, o29x9289, o29x5951, o29x9254, o29x9307,
   o29x5864, o29x9435, o29x9585, o29x5696, o29x5868, o29x9262, o29x4979, o29x9437, o29x9368,
   o29x9409, o29x9677, o29x5968, o29x9383, o29x4984, o29x9670, o29x9640, o29x9270, o29x5956]
    q29x10f2Part0294 q29x10f2Part0299 q29x10f2Part0304 q29x10f2Part0305)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0307 : Tree := (.split [o29x9450, o29x8984, o29x9156,
    o29x5008, o29x9275, o29x9302, o29x9005, o29x5013,
   o29x5397, o29x5748, o29x5208, o29x9451, o29x5826, o29x5374, o29x5669, o29x9277, o29x5550,
   o29x9306, o29x4955, o29x5023, o29x5936, o29x5198, o29x5815, o29x9579, o29x5780, o29x9621,
   o29x9412, o29x5593, o29x5819, o29x5782, o29x9431, o29x8981, o29x5733, o29x9211, o29x9452,
   o29x9453, o29x6141, o29x5058, o29x9182, o29x5357, o29x9419, o29x9391, o29x5941, o29x9202,
   o29x9399, o29x5118, o29x9309, o29x9427, o29x9442, o29x9678, o29x5943, o29x9397, o29x9292,
   o29x5858, o29x9403, o29x5946, o29x9405, o29x9705, o29x5867, o29x9280] q29x10f2Part0247
    q29x10f2Part0268 q29x10f2Part0289 q29x10f2Part0306)
/-- Generated certificate helper. -/
noncomputable def q29x10f2Part0308 : Tree := (.split [] q29x10f2Part0084
    q29x10f2Part0145 q29x10f2Part0226 q29x10f2Part0307)

/-- Generated certificate tree. -/
noncomputable def q29x10f2 : Tree := q29x10f2Part0308
theorem okq29x10f2 : (covered 29 dirs29 (5, 2, 5) (0, 1, 0) (1, 0, 1) q29x10f2 |||
  (sunMask% [
      "2z75/88000008z30/91z68/11000001z17/2z12/1208z67/208000008z317/15000005002z352/",
      "8096z41/9z26/16000004004z660/8000000001000522800148az63/100008800000800008z221",
      "/88z74/4z481/12z28/11z46/cz1103/1208z82/2080000002z1120/212200000000111z30/2z1",
      "0/122z11/1020000002z149/252200000000022z13/21z14/24000000800000308z17/23z21/4z",
      "26/2z32/20800020000000084z153/8z307/1z58/2z14/60001081z40/1004z14/c4z13/280000",
      "00000220008z47/40582z40/58z26/8z80/1z108/4z92/2400000008010002z18/42z15/4z288/",
      "222z10/22z12/8z23/14cc8000101z26/2091000000004c800000022z10/244019000000009z17",
      "/228z46/20002028z276/204008z38/4008z28/1z374/1z151/cz158/812z44/122z12/8z14/2z",
      "394/4288z17/az11/8000000400000080001z13/91z16/2z32/2z34/10000000004z662/2z303/",
      "2z43/40440000000004421z14/8z14/4z16/818z21/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
