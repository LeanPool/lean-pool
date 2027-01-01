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


/-- Subdivision tree `q29x10f4` for the tripleq29x10face4 case. -/
noncomputable def q29x10f4_part_0000 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0001 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0002 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0003 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0004 : Tree := (.leaf [o29x9435])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0005 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0006 : Tree := (.split [] q29x10f4_part_0002
    q29x10f4_part_0003 q29x10f4_part_0004 q29x10f4_part_0005)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0007 : Tree := (.leaf [o29x4943])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0008 : Tree := (.split [o29x5005, o29x9156, o29x5411,
    o29x9297, o29x9308, o29x5723, o29x9005, o29x8941,
    o29x9223, o29x5778, o29x9276, o29x5022, o29x5023, o29x8946, o29x5025, o29x4965, o29x9129,
    o29x9173, o29x9309, o29x9692, o29x9633, o29x5956, o29x5879, o29x5003, o29x5069, o29x5004,
    o29x9634, o29x5051] q29x10f4_part_0000 q29x10f4_part_0001 q29x10f4_part_0006 q29x10f4_part_0007)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0009 : Tree := (.leaf [o29x8983])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0010 : Tree := (.leaf [o29x8983])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0011 : Tree := (.leaf [o29x5723])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0012 : Tree := (.leaf [o29x8983])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0013 : Tree := (.split [o29x8982, o29x8939, o29x4955,
    o29x8946, o29x4967, o29x4986, o29x9309, o29x5956, o29x9634,
   o29x5051] q29x10f4_part_0009 q29x10f4_part_0010 q29x10f4_part_0011 q29x10f4_part_0012)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0014 : Tree := (.leaf [o29x5005,o29x8983,o29x8982,o29x9305])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0015 : Tree := (.leaf [o29x9156, o29x9297, o29x9431,
    o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0016 : Tree := (.leaf [o29x8950,o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0017 : Tree := (.leaf [o29x9297,o29x9431,o29x9681,o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0018 : Tree := (.leaf [o29x9431,o29x5051])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0019 : Tree := (.split [o29x5005, o29x5723, o29x8946,
    o29x9444, o29x5118, o29x4986, o29x9309, o29x5956,
   o29x5401, o29x9634] q29x10f4_part_0015 q29x10f4_part_0016 q29x10f4_part_0017 q29x10f4_part_0018)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0020 : Tree := (.leaf [o29x8983,o29x9305])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0021 : Tree := (.leaf [o29x8983,o29x9305])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0022 : Tree := (.leaf [o29x5723,o29x8946,o29x5118])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0023 : Tree := (.leaf [o29x8983,o29x9305])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0024 : Tree := (.split
    [o29x5005,o29x9231,o29x5179,o29x9444,o29x5956,o29x5401] q29x10f4_part_0020 q29x10f4_part_0021
    q29x10f4_part_0022 q29x10f4_part_0023)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0025 : Tree := (.split [o29x5411, o29x9308, o29x5096,
    o29x8941, o29x9223, o29x9276, o29x5102, o29x5022,
   o29x5023, o29x5661, o29x5025, o29x9102, o29x9103, o29x4965, o29x9173, o29x5340, o29x9061,
   o29x9279, o29x8965, o29x9011, o29x5379, o29x6105, o29x5000, o29x5001, o29x5879]
    q29x10f4_part_0013 q29x10f4_part_0014 q29x10f4_part_0019 q29x10f4_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0026 : Tree := (.leaf [o29x9156,
   o29x5411, o29x9297, o29x4953, o29x8946, o29x5852])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0027 : Tree := (.leaf [o29x9156,
   o29x5411])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0028 : Tree := (.leaf [o29x5411])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0029 : Tree := (.leaf [o29x9307,o29x5056,o29x5918,o29x5746])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0030 : Tree := (.leaf [o29x9307])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0031 : Tree := (.split [o29x9297, o29x9231, o29x8946,
    o29x8960, o29x9721, o29x5879, o29x5051] q29x10f4_part_0027 q29x10f4_part_0028 q29x10f4_part_0029
    q29x10f4_part_0030)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0032 : Tree := (.leaf [o29x8946])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0033 : Tree := (.leaf [o29x8946])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0036 : Tree := (.split [o29x9231, o29x4953, o29x5550,
    o29x5198, o29x9307, o29x5819, o29x8960, o29x9653,
   o29x5852, o29x9678, o29x5746] q29x10f4_part_0032 q29x10f4_part_0033 q29x10f4_part_0034
    q29x10f4_part_0035)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0037 : Tree := (.leaf [o29x9297, o29x4953, o29x8946,
   o29x5819, o29x8960, o29x9678])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0038 : Tree := (.leaf
    [o29x9287,o29x8946,o29x8960,o29x9653,o29x5879])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0039 : Tree := (.leaf
    [o29x9451,o29x9287,o29x5819,o29x8960,o29x9653])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0040 : Tree := (.leaf [o29x9451,o29x9287])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0041 : Tree := (.split [o29x9307, o29x5852, o29x9721,
    o29x5746, o29x5075] q29x10f4_part_0037 q29x10f4_part_0038 q29x10f4_part_0039 q29x10f4_part_0040)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0042 : Tree := (.split [o29x5005, o29x9308, o29x5723,
    o29x9302, o29x5397, o29x9223, o29x9143, o29x5778,
   o29x9276, o29x5023, o29x5025, o29x9181, o29x5862, o29x5848, o29x5091, o29x9435, o29x9009,
   o29x9173, o29x9431, o29x9130, o29x9720, o29x5118, o29x9279, o29x9693, o29x5197, o29x5001,
   o29x9681, o29x9656, o29x8973, o29x5956, o29x9282, o29x5003, o29x5069] q29x10f4_part_0026
    q29x10f4_part_0031 q29x10f4_part_0036 q29x10f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0043 : Tree := (.leaf [o29x5411, o29x9297, o29x8946,
    o29x9681, o29x9282])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0044 : Tree := (.leaf [o29x5411,o29x8946])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0045 : Tree := (.leaf
    [o29x9297,o29x8946,o29x9307,o29x9435,o29x9681])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0046 : Tree := (.leaf
    [o29x5411,o29x9287,o29x9435,o29x9497,o29x9282])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0047 : Tree := (.split [o29x5397, o29x5022, o29x5025,
    o29x9173,
   o29x9431, o29x8960, o29x9279, o29x9309, o29x5379, o29x5001, o29x5879, o29x5004]
    q29x10f4_part_0043 q29x10f4_part_0044 q29x10f4_part_0045 q29x10f4_part_0046)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0048 : Tree := (.leaf [o29x5397, o29x5022])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0049 : Tree := (.leaf [o29x9305,o29x9287,o29x5022])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0050 : Tree := (.leaf [o29x5397,o29x9287,o29x5022,o29x9497])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0051 : Tree := (.leaf [o29x9305,o29x9287,o29x9497])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0052 : Tree := (.split [o29x5411, o29x5179, o29x5025,
    o29x9026, o29x9173, o29x9279, o29x5379, o29x5879] q29x10f4_part_0048 q29x10f4_part_0049
    q29x10f4_part_0050 q29x10f4_part_0051)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0053 : Tree := (.leaf [o29x8946, o29x8960, o29x5852,
   o29x9681, o29x9656, o29x5879])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0054 : Tree := (.leaf [o29x5411,o29x9497,o29x5879,o29x9488])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0055 : Tree := (.leaf
    [o29x9451,o29x5692,o29x9677,o29x9497,o29x9681,o29x9656])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0056 : Tree := (.leaf
    [o29x5546,o29x9451,o29x5692,o29x5852,o29x9497])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0057 : Tree := (.split [o29x5397, o29x9666, o29x9287,
    o29x5025, o29x9307, o29x9435, o29x9173, o29x5594,
   o29x5624, o29x5118, o29x9279, o29x5746, o29x9282] q29x10f4_part_0053 q29x10f4_part_0054
    q29x10f4_part_0055 q29x10f4_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0058 : Tree := (.leaf [o29x5179, o29x9173, o29x5118,
    o29x9279, o29x5879])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0059 : Tree := (.leaf [o29x5604,o29x5179,o29x9279,o29x5879])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0060 : Tree := (.leaf
    [o29x5546,o29x9451,o29x5118,o29x9279,o29x5852])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0061 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0062 : Tree := (.split [o29x5411, o29x5397, o29x9287,
    o29x9435, o29x5594, o29x5655, o29x9382, o29x5624,
   o29x9497, o29x9488] q29x10f4_part_0058 q29x10f4_part_0059 q29x10f4_part_0060 q29x10f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0063 : Tree := (.split [o29x5005, o29x9308, o29x5722,
    o29x5723, o29x5096, o29x9223, o29x9231, o29x6122,
   o29x5778, o29x9276, o29x9449, o29x5661, o29x5091, o29x5453, o29x4965, o29x9377, o29x9444,
   o29x5197, o29x9721, o29x8973, o29x5956] q29x10f4_part_0047 q29x10f4_part_0052 q29x10f4_part_0057
    q29x10f4_part_0062)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0064 : Tree := (.split [o29x8978, o29x5080, o29x5009,
    o29x4944, o29x5015, o29x8979, o29x9635,
    o29x9277, o29x5021, o29x4958, o29x5936, o29x5211, o29x5145, o29x8989, o29x9410, o29x5026,
    o29x9441, o29x8991, o29x5227, o29x5731, o29x5966, o29x8952, o29x9001, o29x5941, o29x9407,
    o29x5062, o29x9574, o29x5787, o29x5968, o29x9575, o29x9484, o29x9576, o29x6078, o29x6079,
    o29x5121, o29x5219, o29x9498, o29x5261, o29x5859, o29x8975, o29x9657, o29x5070, o29x5071]
    q29x10f4_part_0008 q29x10f4_part_0025 q29x10f4_part_0042 q29x10f4_part_0063)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0065 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0066 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0067 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0068 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0069 : Tree := (.split [o29x5080, o29x8983, o29x4940,
    o29x8984, o29x5096, o29x5100, o29x5427,
   o29x9019, o29x5147, o29x9223, o29x5015, o29x8979, o29x5354, o29x5179, o29x5240, o29x5022,
   o29x5661, o29x5026, o29x9049, o29x5980, o29x9103, o29x5091, o29x5057, o29x5035, o29x9001,
   o29x9574, o29x5968, o29x9498] q29x10f4_part_0065 q29x10f4_part_0066 q29x10f4_part_0067
    q29x10f4_part_0068)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0070 : Tree := (.leaf [o29x5294,o29x5080,o29x5235,o29x4940])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0071 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0072 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0073 : Tree := (.leaf
    [o29x9279,o29x6078,o29x5197,o29x5956,o29x5879])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0074 : Tree := (.leaf [o29x5956])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0075 : Tree := (.split [o29x8978, o29x5026,
   o29x5980, o29x9382] q29x10f4_part_0071 q29x10f4_part_0072 q29x10f4_part_0073 q29x10f4_part_0074)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0076 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0077 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0078 : Tree := (.leaf
    [o29x5722,o29x9449,o29x5035,o29x9725,o29x9380,o29x9382])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0079 : Tree := (.leaf [o29x5294])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0080 : Tree := (.split
    [o29x5235,o29x4940,o29x5980,o29x9121,o29x9724] q29x10f4_part_0076 q29x10f4_part_0077
    q29x10f4_part_0078 q29x10f4_part_0079)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0081 : Tree := (.leaf [o29x9454,o29x6078,o29x5197])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0082 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0083 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0084 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0085 : Tree := (.split
    [o29x8978,o29x5026,o29x9382,o29x5787,o29x5956] q29x10f4_part_0081 q29x10f4_part_0082
    q29x10f4_part_0083 q29x10f4_part_0084)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0086 : Tree := (.leaf [o29x4940, o29x5026, o29x5980])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0087 : Tree := (.leaf [o29x5235,o29x4940,o29x5302,o29x5980])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0088 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0089 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0090 : Tree := (.split [o29x5722, o29x9286, o29x9075,
    o29x9449, o29x5728, o29x9589, o29x5503, o29x6016,
   o29x9380, o29x9382, o29x5291, o29x5121, o29x9121, o29x9724, o29x5776, o29x9514]
    q29x10f4_part_0086 q29x10f4_part_0087 q29x10f4_part_0088 q29x10f4_part_0089)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0091 : Tree := (.split [o29x5080, o29x4944, o29x5096,
    o29x5687, o29x5100, o29x5012, o29x5777, o29x5724,
   o29x9223, o29x5015, o29x9231, o29x9569, o29x9635, o29x5179, o29x5102, o29x9517, o29x9287,
   o29x5240, o29x5936, o29x5661, o29x5769, o29x9049, o29x8999, o29x8991, o29x5227, o29x9307,
   o29x5091, o29x5453, o29x5730, o29x5966, o29x9377, o29x5057, o29x9584, o29x9453, o29x9586,
   o29x5664, o29x6098, o29x9531, o29x9001, o29x9444, o29x9484, o29x9661, o29x9301, o29x5219,
   o29x5582, o29x9563, o29x9498, o29x9221, o29x5352, o29x9721] q29x10f4_part_0075 q29x10f4_part_0080
    q29x10f4_part_0085 q29x10f4_part_0090)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0092 : Tree := (.leaf [o29x5294, o29x5080,
   o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0093 : Tree := (.leaf
    [o29x5294,o29x5235,o29x4943,o29x9286,o29x5186])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0094 : Tree := (.leaf [o29x5235, o29x5100, o29x5777,
    o29x9049, o29x5028, o29x9589])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0095 : Tree := (.leaf
    [o29x9245,o29x5235,o29x5100,o29x5777,o29x9566,o29x9468])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0096 : Tree := (.leaf [o29x5100, o29x9049, o29x9589,
    o29x5966, o29x9586, o29x9382, o29x6127, o29x9001,
   o29x9444, o29x9727, o29x9512, o29x5538])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0097 : Tree := (.leaf [o29x9284,o29x9245,o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0098 : Tree := (.split [o29x5080, o29x5096, o29x5869,
    o29x5015, o29x5091, o29x5113, o29x5503, o29x5219,
   o29x5776, o29x9474] q29x10f4_part_0094 q29x10f4_part_0095 q29x10f4_part_0096 q29x10f4_part_0097)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0099 : Tree := (.leaf [o29x9299,o29x9284,o29x9245,o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0100 : Tree := (.split [o29x4940, o29x5302, o29x5863,
    o29x5949, o29x5445, o29x4944, o29x5687, o29x9075,
   o29x9231, o29x5974, o29x9569, o29x9086, o29x8944, o29x5804, o29x5179, o29x9124, o29x9517,
   o29x9287, o29x5240, o29x5769, o29x5026, o29x5619, o29x6083, o29x5980, o29x5751, o29x6002,
   o29x5729, o29x9100, o29x9377, o29x9584, o29x9463, o29x6016, o29x5664, o29x6098, o29x5229,
   o29x9380, o29x9241, o29x5986, o29x5291, o29x9407, o29x9301, o29x5757, o29x9219, o29x5047,
   o29x9659, o29x9563, o29x9220, o29x9726, o29x9513, o29x9514] q29x10f4_part_0092 q29x10f4_part_0093
    q29x10f4_part_0098 q29x10f4_part_0099)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0101 : Tree := (.split [o29x5005, o29x5411, o29x9305,
    o29x5334, o29x6001, o29x5076, o29x8996, o29x8987,
   o29x6099, o29x5019, o29x9573, o29x9116, o29x5950, o29x9026, o29x9227, o29x5951, o29x5164,
   o29x9235, o29x5431, o29x9582, o29x9224, o29x6059, o29x5761, o29x5666, o29x4975, o29x9381,
   o29x6101, o29x8960, o29x9225, o29x9519, o29x8962, o29x8966, o29x9011, o29x9214, o29x9722,
   o29x9641, o29x9397, o29x9715, o29x6046, o29x9723, o29x9174, o29x5437, o29x5130, o29x9115,
   o29x9713] q29x10f4_part_0069 q29x10f4_part_0070 q29x10f4_part_0091 q29x10f4_part_0100)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0102 : Tree := (.leaf [o29x9358, o29x8960])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0103 : Tree := (.leaf [o29x9653])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0104 : Tree := (.leaf [o29x9358,o29x5651])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0105 : Tree := (.leaf [o29x4955,o29x5651])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0106 : Tree := (.split [o29x4944,
   o29x5021, o29x5550, o29x5198, o29x5819, o29x9130] q29x10f4_part_0102 q29x10f4_part_0103
    q29x10f4_part_0104 q29x10f4_part_0105)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0108 : Tree := (.leaf [o29x5651])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0109 : Tree := (.leaf [o29x5546,o29x5651])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0110 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0111 : Tree := (.split
    [o29x4944,o29x5021,o29x5550,o29x5692,o29x5819,o29x9130,o29x9721] q29x10f4_part_0107
    q29x10f4_part_0108 q29x10f4_part_0109 q29x10f4_part_0110)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0112 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0113 : Tree := (.leaf [o29x4944,o29x5021])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0114 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0115 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0116 : Tree := (.split [o29x9156,o29x5546,o29x9250,o29x5651]
    q29x10f4_part_0112 q29x10f4_part_0113 q29x10f4_part_0114 q29x10f4_part_0115)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0117 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0118 : Tree := (.split [o29x5005, o29x5008, o29x9302,
    o29x5397, o29x5748, o29x9277, o29x9116, o29x5461, o29x9009,
   o29x9431, o29x5431, o29x9382, o29x9262, o29x5941, o29x9202, o29x9677, o29x9484, o29x5118,
   o29x9427, o29x5121, o29x5852, o29x9678, o29x9681, o29x5069, o29x5071] q29x10f4_part_0106
    q29x10f4_part_0111 q29x10f4_part_0116 q29x10f4_part_0117)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0120 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0121 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0122 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0123 : Tree := (.split [o29x5008, o29x9277, o29x9666,
   o29x5021, o29x9677, o29x5118, o29x5520, o29x5852, o29x5069] q29x10f4_part_0119 q29x10f4_part_0120
    q29x10f4_part_0121 q29x10f4_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0124 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0125 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0126 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0127 : Tree := (.split [o29x5005, o29x4944, o29x5687,
    o29x5397, o29x5546, o29x9635, o29x9287, o29x9449,
   o29x5651, o29x5692, o29x5453, o29x9146, o29x5917, o29x5594, o29x9382, o29x5941, o29x9484,
   o29x5121, o29x5582, o29x9721, o29x8973, o29x5002] q29x10f4_part_0123 q29x10f4_part_0124
    q29x10f4_part_0125 q29x10f4_part_0126)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0128 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0129 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0130 : Tree := (.split [o29x8978, o29x5080, o29x5722,
    o29x5723, o29x5096, o29x5623, o29x9223, o29x8943,
   o29x9231, o29x9451, o29x5778, o29x9276, o29x9573, o29x5661, o29x5555, o29x5950, o29x5862,
   o29x5951, o29x9307, o29x5091, o29x5864, o29x9435, o29x5193, o29x9580, o29x9001, o29x5062,
   o29x9444, o29x5624, o29x9728, o29x9383, o29x9595, o29x5954, o29x9279, o29x8961, o29x9596,
   o29x9598, o29x9394, o29x5197, o29x9504, o29x9513, o29x5956, o29x9515, o29x9282]
    q29x10f4_part_0118 q29x10f4_part_0127 q29x10f4_part_0128 q29x10f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0131 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f4_part_0132 : Tree := (.split [] q29x10f4_part_0064
    q29x10f4_part_0101 q29x10f4_part_0130 q29x10f4_part_0131)

/-- Generated certificate tree. -/
noncomputable def q29x10f4 : Tree := q29x10f4_part_0132
theorem okq29x10f4 : (covered 29 dirs29 (5, 2, 5) (0, 0, 1) (1, 1, 0) q29x10f4 |||
  (sunMask% [
      "az36/4z106/4z75/2z954/8z200/8z2026/1009000000012z26/2z2976/8z88/4z53/222z10/22",
      "z35/2044z11/2003081002z32/4020708z32/421z32/404z48/8z592/1000010000108z16/4z51",
      "/50002z33/25z17/8z51/a0004z11/802z55/1z180/108z68/50002z1633/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
