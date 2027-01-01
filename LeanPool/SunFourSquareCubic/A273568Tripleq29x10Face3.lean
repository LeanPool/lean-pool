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


/-- Subdivision tree `q29x10f3` for the tripleq29x10face3 case. -/
noncomputable def q29x10f3Part0000 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0001 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0002 : Tree := (.leaf [o29x9071,o29x9480])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0003 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0004 : Tree := (.split [o29x5005, o29x9126,
    o29x9506, o29x9498] q29x10f3Part0000 q29x10f3Part0001 q29x10f3Part0002 q29x10f3Part0003)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0005 : Tree := (.leaf [o29x9498])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0006 : Tree := (.leaf [o29x9491,o29x5610])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0007 : Tree := (.leaf
    [o29x5487,o29x9480,o29x9491,o29x5610,o29x9498])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0008 : Tree := (.leaf [o29x9480,o29x9491,o29x9498])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0009 : Tree := (.split
    [o29x9071,o29x9126,o29x5105,o29x9506,o29x6105] q29x10f3Part0005 q29x10f3Part0006
    q29x10f3Part0007 q29x10f3Part0008)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0010 : Tree := (.leaf [o29x9126,
   o29x6105])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0011 : Tree := (.leaf [o29x9126])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0012 : Tree := (.leaf [o29x9126])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0013 : Tree := (.leaf [o29x5863])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0014 : Tree := (.split [o29x5487, o29x9071, o29x9480,
    o29x9491, o29x5729, o29x5610, o29x9498] q29x10f3Part0010 q29x10f3Part0011 q29x10f3Part0012
    q29x10f3Part0013)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0015 : Tree := (.leaf [o29x5080])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0016 : Tree := (.leaf [o29x5487])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0017 : Tree := (.leaf [o29x5487])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0018 : Tree := (.leaf [o29x5487])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0019 : Tree := (.split
    [o29x5005,o29x9480,o29x5751,o29x5729,o29x9498] q29x10f3Part0015 q29x10f3Part0016
    q29x10f3Part0017 q29x10f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0020 : Tree := (.split [o29x5294, o29x4940, o29x5411,
    o29x9305, o29x8986, o29x5076, o29x8944, o29x5101, o29x8980,
    o29x5149, o29x5102, o29x4952, o29x5021, o29x9573, o29x9024, o29x9060, o29x8990, o29x9116,
    o29x5619, o29x5028, o29x5951, o29x5164, o29x5461, o29x9235, o29x9224, o29x5059, o29x5994,
    o29x5228, o29x5124, o29x9244, o29x9151, o29x6046, o29x5763] q29x10f3Part0004
    q29x10f3Part0009 q29x10f3Part0014 q29x10f3Part0019)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0021 : Tree := (.leaf [o29x9491,
   o29x5270, o29x9151])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0022 : Tree := (.leaf [o29x5487,o29x9151])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0023 : Tree := (.leaf [o29x5487,o29x9491])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0024 : Tree := (.leaf [o29x5487,o29x9491,o29x9151,o29x9498])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0025 : Tree := (.split [o29x9305, o29x8940, o29x9158,
    o29x5334,
   o29x9215, o29x5105, o29x5164, o29x5034, o29x5059, o29x9037, o29x6187] q29x10f3Part0021
    q29x10f3Part0022 q29x10f3Part0023 q29x10f3Part0024)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0026 : Tree := (.leaf [o29x8945, o29x9659,
   o29x5540])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0027 : Tree := (.leaf [o29x8945,o29x9078,o29x9141])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0028 : Tree := (.leaf [o29x9078,o29x5540,o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0029 : Tree := (.leaf [o29x5512,o29x9659,o29x9141])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0030 : Tree := (.split [o29x8985, o29x8940, o29x9158,
    o29x5334, o29x9652, o29x5147, o29x5320, o29x5636,
   o29x5105, o29x9048, o29x6042, o29x4967, o29x5034, o29x5264] q29x10f3Part0026 q29x10f3Part0027
    q29x10f3Part0028 q29x10f3Part0029)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0031 : Tree := (.leaf [o29x5334,
   o29x9491, o29x9658])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0032 : Tree := (.leaf [o29x5632,o29x5334,o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0033 : Tree := (.leaf [o29x5632,o29x5380])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0034 : Tree := (.leaf [o29x5632,o29x9658])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0035 : Tree := (.split [o29x8985, o29x5487, o29x8940,
    o29x9158, o29x9078, o29x5636, o29x9480, o29x5105,
   o29x6042, o29x5558, o29x5034, o29x5512, o29x9659, o29x5401, o29x5540] q29x10f3Part0031
    q29x10f3Part0032 q29x10f3Part0033 q29x10f3Part0034)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0036 : Tree := (.leaf [o29x5334, o29x9215, o29x5164,
    o29x6187, o29x6046])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0037 : Tree := (.leaf
    [o29x8985,o29x9158,o29x5334,o29x5105,o29x6187])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0038 : Tree := (.leaf
    [o29x5632,o29x5105,o29x6042,o29x5558,o29x6046])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0039 : Tree := (.leaf [o29x5632,o29x5164,o29x6046,o29x9504])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0040 : Tree := (.split [o29x9305, o29x5487, o29x9126,
    o29x9480, o29x9491, o29x5034, o29x5059, o29x9498] q29x10f3Part0036 q29x10f3Part0037
    q29x10f3Part0038 q29x10f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0041 : Tree := (.split [o29x5294, o29x4940, o29x5237,
    o29x5452, o29x8986, o29x5412, o29x9070, o29x9481,
   o29x8944, o29x5101, o29x9071, o29x8980, o29x5149, o29x5179, o29x4952, o29x5187, o29x5021,
   o29x9024, o29x9060, o29x5226, o29x8990, o29x9067, o29x9116, o29x5028, o29x5440, o29x5610,
   o29x5182, o29x9526, o29x9224, o29x5994, o29x5228, o29x9486, o29x5167, o29x9709, o29x5459,
   o29x9506, o29x9487, o29x5533, o29x5763] q29x10f3Part0025 q29x10f3Part0030 q29x10f3Part0035
    q29x10f3Part0040)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0042 : Tree := (.leaf [o29x5034, o29x9504])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0043 : Tree := (.leaf
    [o29x8985,o29x9078,o29x6042,o29x5034,o29x5182])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0044 : Tree := (.leaf
    [o29x8985,o29x9345,o29x9078,o29x6042,o29x6039])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0045 : Tree := (.leaf [o29x9345,o29x9568,o29x9504])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0046 : Tree := (.split [o29x4940, o29x9305, o29x8944,
    o29x8980, o29x5149, o29x4952, o29x9060, o29x5610, o29x9524,
   o29x9545, o29x9709, o29x6046, o29x5763] q29x10f3Part0042 q29x10f3Part0043 q29x10f3Part0044
    q29x10f3Part0045)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0047 : Tree := (.leaf [o29x8944, o29x4952, o29x9545])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0048 : Tree := (.leaf
    [o29x9298,o29x9158,o29x5320,o29x5634,o29x9073])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0049 : Tree := (.leaf [o29x9298,o29x5747,o29x5634,o29x9073])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0050 : Tree := (.leaf
    [o29x9298,o29x5747,o29x8944,o29x5634,o29x9479])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0051 : Tree := (.split [o29x4940, o29x5485, o29x8985,
    o29x8980, o29x5149, o29x9078, o29x5179, o29x9060,
   o29x6042, o29x5440, o29x5610, o29x9524, o29x5182, o29x9526, o29x5763, o29x6039, o29x5401]
    q29x10f3Part0047 q29x10f3Part0048 q29x10f3Part0049 q29x10f3Part0050)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0052 : Tree := (.leaf [o29x8944])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0053 : Tree := (.leaf [o29x4940])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0054 : Tree := (.leaf [o29x9245,o29x9554])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0055 : Tree := (.leaf [o29x8944,o29x9554])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0056 : Tree := (.split [o29x5485, o29x9298, o29x5759,
    o29x9345, o29x5747, o29x5634, o29x9078, o29x5226,
   o29x6042, o29x9524, o29x9526, o29x5229, o29x9014, o29x9479, o29x9709, o29x9544, o29x5380]
    q29x10f3Part0052 q29x10f3Part0053 q29x10f3Part0054 q29x10f3Part0055)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0057 : Tree := (.leaf [o29x9524])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0058 : Tree := (.leaf [o29x9298,o29x5759,o29x6042])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0059 : Tree := (.leaf [o29x9298,o29x5009])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0060 : Tree := (.leaf [o29x9298,o29x5009])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0061 : Tree := (.split [o29x9245, o29x9305, o29x9345,
    o29x8944, o29x8980, o29x5634, o29x9078, o29x9060,
   o29x5226, o29x5229, o29x9479, o29x6046, o29x5763, o29x9568, o29x9504] q29x10f3Part0057
    q29x10f3Part0058 q29x10f3Part0059 q29x10f3Part0060)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0062 : Tree := (.split [o29x5294, o29x5632, o29x5237,
    o29x5452, o29x5487, o29x5186, o29x5412, o29x9070,
   o29x9481, o29x5101, o29x9071, o29x5636, o29x9480, o29x9491, o29x9067, o29x5619, o29x5028,
   o29x5558, o29x5729, o29x5335, o29x9710, o29x9711, o29x9494, o29x5994, o29x5228, o29x5642,
   o29x5512, o29x9486, o29x9483, o29x9712, o29x9499, o29x9489, o29x9091, o29x5540]
    q29x10f3Part0046 q29x10f3Part0051 q29x10f3Part0056 q29x10f3Part0061)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0063 : Tree := (.leaf [o29x5005, o29x9245, o29x5751,
   o29x5951])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0064 : Tree := (.leaf [o29x5411, o29x5751, o29x5951,
    o29x5610])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0065 : Tree := (.leaf [o29x9071,o29x5610,o29x5034])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0066 : Tree := (.leaf
    [o29x9245,o29x9071,o29x5751,o29x5610,o29x9568])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0067 : Tree := (.leaf
    [o29x9245,o29x5411,o29x5751,o29x5951,o29x5581])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0068 : Tree := (.split [o29x5237, o29x8986, o29x5101,
    o29x5149, o29x4952, o29x5028, o29x6112, o29x9526] q29x10f3Part0064 q29x10f3Part0065
    q29x10f3Part0066 q29x10f3Part0067)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0069 : Tree := (.leaf [o29x5411, o29x5101, o29x6112])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0070 : Tree := (.leaf [o29x5101,o29x6112])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0071 : Tree := (.leaf [o29x5483])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0072 : Tree := (.leaf [o29x5483,o29x6099])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0073 : Tree := (.split [o29x9245, o29x5009, o29x5237,
    o29x5186, o29x9345, o29x5747, o29x5149, o29x9712,
   o29x9568] q29x10f3Part0069 q29x10f3Part0070 q29x10f3Part0071 q29x10f3Part0072)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0074 : Tree := (.leaf [o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0075 : Tree := (.leaf [o29x5005])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0076 : Tree := (.leaf [o29x5483,o29x5186])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0077 : Tree := (.leaf [o29x9299])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0078 : Tree := (.split
    [o29x9245,o29x5411,o29x5009,o29x4944,o29x6099,o29x5804,o29x5751] q29x10f3Part0074
    q29x10f3Part0075 q29x10f3Part0076 q29x10f3Part0077)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0079 : Tree := (.split [o29x5632, o29x4940, o29x5316,
    o29x9305, o29x5487, o29x5412, o29x5076, o29x8944,
   o29x8980, o29x9480, o29x9491, o29x5288, o29x9060, o29x8990, o29x5619, o29x9482, o29x5729,
   o29x9235, o29x9494, o29x9224, o29x5994, o29x5666, o29x5228, o29x5229, o29x9518, o29x9479,
   o29x9545, o29x6046, o29x5763, o29x9713, o29x9504] q29x10f3Part0063 q29x10f3Part0068
    q29x10f3Part0073 q29x10f3Part0078)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0080 : Tree := (.split [o29x5235, o29x9017, o29x8982,
    o29x5302, o29x4943, o29x9123, o29x9084,
    o29x9075, o29x5276, o29x5974, o29x9086, o29x5148, o29x5975, o29x8988, o29x5976, o29x9234,
    o29x9124, o29x5026, o29x5095, o29x5980, o29x5728, o29x5246, o29x5453, o29x9229, o29x9100,
    o29x9125, o29x4972, o29x9463, o29x5569, o29x9464, o29x9241, o29x5986, o29x9465, o29x9232,
    o29x9467, o29x9468, o29x5989, o29x9471, o29x5458, o29x9472, o29x9004, o29x5274, o29x9220,
    o29x9210, o29x5668, o29x5477, o29x5221, o29x9114, o29x9474, o29x9044, o29x9080]
    q29x10f3Part0020 q29x10f3Part0041 q29x10f3Part0062 q29x10f3Part0079)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0081 : Tree := (.leaf [o29x4940, o29x9124, o29x5056])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0082 : Tree := (.leaf [o29x8992,o29x5056,o29x9647])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0083 : Tree := (.leaf [o29x9298,o29x5524])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0084 : Tree := (.leaf [o29x4940,o29x9124,o29x5524,o29x5540])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0085 : Tree := (.split [o29x5334, o29x8945, o29x4952,
    o29x5021, o29x5105, o29x5728, o29x9125,
   o29x5799, o29x5034, o29x9463, o29x9004] q29x10f3Part0081 q29x10f3Part0082 q29x10f3Part0083
    q29x10f3Part0084)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0086 : Tree := (.leaf [o29x5105, o29x5799])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0087 : Tree := (.leaf [o29x5760,o29x6021,o29x9090])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0088 : Tree := (.leaf
    [o29x5632,o29x9298,o29x5760,o29x6021,o29x9090])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0089 : Tree := (.leaf
    [o29x5632,o29x9298,o29x5760,o29x5728,o29x6190,o29x9004,o29x9090])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0090 : Tree := (.split [o29x5317, o29x5334, o29x9086,
    o29x8945, o29x4952, o29x8992, o29x9463, o29x5524] q29x10f3Part0086 q29x10f3Part0087
    q29x10f3Part0088 q29x10f3Part0089)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0091 : Tree := (.leaf [o29x5728])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0092 : Tree := (.leaf [o29x9096])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0093 : Tree := (.leaf [o29x9096,o29x5728,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0094 : Tree := (.leaf [o29x5728,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0095 : Tree := (.split [o29x5632, o29x9298, o29x5317,
    o29x5334, o29x9086, o29x5760, o29x6021, o29x5525,
   o29x5627, o29x9090] q29x10f3Part0091 q29x10f3Part0092 q29x10f3Part0093 q29x10f3Part0094)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0096 : Tree := (.leaf [o29x4940, o29x9124])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0097 : Tree := (.leaf [o29x5317,o29x6190])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0098 : Tree := (.leaf [o29x5317,o29x6190])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0099 : Tree := (.leaf [o29x4940,o29x9124])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0100 : Tree := (.split [o29x5632, o29x9298, o29x5487,
    o29x5334, o29x9086, o29x5728, o29x9125, o29x9004,
   o29x9489, o29x5540] q29x10f3Part0096 q29x10f3Part0097 q29x10f3Part0098 q29x10f3Part0099)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0101 : Tree := (.split [o29x5235, o29x9017, o29x4943,
    o29x8985, o29x9123, o29x5412,
   o29x8940, o29x9158, o29x9652, o29x5147, o29x5101, o29x9071, o29x5320, o29x8980, o29x5149,
   o29x8988, o29x9234, o29x5179, o29x5187, o29x5618, o29x9060, o29x5107, o29x9067, o29x9027,
   o29x5453, o29x4967, o29x9073, o29x9111, o29x5564, o29x5182, o29x5512, o29x9557, o29x5331,
   o29x5989, o29x9054, o29x9039, o29x5167, o29x5459, o29x9506, o29x9068, o29x9210, o29x9042,
   o29x9044] q29x10f3Part0085 q29x10f3Part0090 q29x10f3Part0095 q29x10f3Part0100)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0102 : Tree := (.leaf [o29x8939, o29x8980, o29x9234])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0103 : Tree := (.leaf [o29x5632,o29x8939])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0104 : Tree := (.leaf [o29x5632,o29x9077])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0105 : Tree := (.leaf [o29x5632])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0106 : Tree := (.split [o29x4943, o29x5445, o29x5412,
    o29x4946, o29x9096, o29x5149,
   o29x8988, o29x5618, o29x9060, o29x8992, o29x9055] q29x10f3Part0102 q29x10f3Part0103
    q29x10f3Part0104 q29x10f3Part0105)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0107 : Tree := (.leaf [o29x8992,o29x9642])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0109 : Tree := (.leaf [o29x9298])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0110 : Tree := (.leaf [o29x9298,o29x5445])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0111 : Tree := (.split
    [o29x5632,o29x8939,o29x5412,o29x4946,o29x9096,o29x8988] q29x10f3Part0107 q29x10f3Part0108
    q29x10f3Part0109 q29x10f3Part0110)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0112 : Tree := (.leaf [o29x5412, o29x4946, o29x9060])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0113 : Tree := (.leaf [o29x8939,o29x5412,o29x4946])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0115 : Tree := (.leaf [o29x5412])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0116 : Tree := (.split [o29x5632, o29x9298, o29x9077,
    o29x5445, o29x9096, o29x9234, o29x6154, o29x9612] q29x10f3Part0112 q29x10f3Part0113
    q29x10f3Part0114 q29x10f3Part0115)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0117 : Tree := (.leaf [o29x4946])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0118 : Tree := (.leaf [o29x9077,o29x4946])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0119 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0120 : Tree := (.leaf [o29x9715,o29x5627])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0121 : Tree := (.split [o29x5632, o29x9298, o29x5445,
    o29x5412, o29x9096, o29x8988, o29x9234, o29x5354,
   o29x9014] q29x10f3Part0117 q29x10f3Part0118 q29x10f3Part0119 q29x10f3Part0120)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0122 : Tree := (.split [o29x5235, o29x9017, o29x8985,
    o29x5317, o29x8940, o29x9158, o29x9000, o29x5147,
   o29x9021, o29x9086, o29x5101, o29x9071, o29x9022, o29x5760, o29x9087, o29x6021, o29x5107,
   o29x5337, o29x9067, o29x9027, o29x9522, o29x9204, o29x4967, o29x5335, o29x5324, o29x5456,
   o29x5564, o29x9714, o29x5182, o29x9463, o29x9088, o29x9532, o29x5512, o29x9557, o29x5331,
   o29x5462, o29x5524, o29x5525, o29x4992, o29x5459, o29x9506, o29x8970, o29x9210, o29x6000,
   o29x9090, o29x5265] q29x10f3Part0106 q29x10f3Part0111 q29x10f3Part0116 q29x10f3Part0121)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0123 : Tree := (.leaf [o29x9021])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0124 : Tree := (.leaf [o29x9021])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0125 : Tree := (.leaf [o29x9021])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0127 : Tree := (.split [o29x5412, o29x5336, o29x5101,
   o29x5107, o29x5028, o29x4967, o29x5880, o29x9612, o29x9544, o29x5627, o29x9114, o29x9489]
    q29x10f3Part0123 q29x10f3Part0124 q29x10f3Part0125 q29x10f3Part0126)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0128 : Tree := (.leaf [o29x5412, o29x9544, o29x9114,
    o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0129 : Tree := (.leaf [o29x9685,o29x6000])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0130 : Tree := (.leaf [o29x9685,o29x9544,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0131 : Tree := (.leaf [o29x5637,o29x9544,o29x6000,o29x9489])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0132 : Tree := (.split [o29x9077, o29x5336, o29x9021,
    o29x5101, o29x5107, o29x5028, o29x5880, o29x9612] q29x10f3Part0128 q29x10f3Part0129
    q29x10f3Part0130 q29x10f3Part0131)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0133 : Tree := (.leaf [o29x9021, o29x6154, o29x5107])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0134 : Tree := (.leaf [o29x9021,o29x6154,o29x5107])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0135 : Tree := (.leaf [o29x9424,o29x6154,o29x6032])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0136 : Tree := (.leaf [o29x6032])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0137 : Tree := (.split [o29x5487, o29x5336, o29x5637,
    o29x9668, o29x5880, o29x9612, o29x9448, o29x9544,
   o29x9489, o29x9105] q29x10f3Part0133 q29x10f3Part0134 q29x10f3Part0135 q29x10f3Part0136)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0138 : Tree := (.leaf [o29x5412,
   o29x5101, o29x8988, o29x5107, o29x4967, o29x9612])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0139 : Tree := (.leaf
    [o29x5101,o29x5107,o29x4967,o29x9612,o29x9114])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0140 : Tree := (.leaf
    [o29x9710,o29x9612,o29x9448,o29x6032,o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0141 : Tree := (.leaf [o29x5412,o29x5107,o29x9710,o29x9114])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0142 : Tree := (.split [o29x5487, o29x5336, o29x5637,
    o29x5028, o29x5880, o29x9544, o29x9489] q29x10f3Part0138 q29x10f3Part0139 q29x10f3Part0140
    q29x10f3Part0141)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0143 : Tree := (.split [o29x5632, o29x8983, o29x9298,
    o29x8985, o29x5317, o29x5445, o29x9096, o29x9000,
   o29x5647, o29x9086, o29x5320, o29x5634, o29x9234, o29x5760, o29x9087, o29x6021, o29x5337,
   o29x9067, o29x9093, o29x9716, o29x5335, o29x5324, o29x5456, o29x5564, o29x5182, o29x9088,
   o29x9532, o29x9561, o29x4992, o29x9506, o29x9122] q29x10f3Part0127 q29x10f3Part0132
    q29x10f3Part0137 q29x10f3Part0142)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0144 : Tree := (.leaf [o29x4940,
   o29x9158])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0145 : Tree := (.leaf [o29x9158,o29x9042])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0146 : Tree := (.leaf [o29x5336])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0147 : Tree := (.leaf [o29x5485])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0148 : Tree := (.split [o29x5235, o29x4943, o29x5317,
    o29x5320, o29x8980, o29x9060, o29x5453, o29x4972,
   o29x9531, o29x5989, o29x4992, o29x9115, o29x9499, o29x9044, o29x5401] q29x10f3Part0144
    q29x10f3Part0145 q29x10f3Part0146 q29x10f3Part0147)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0149 : Tree := (.leaf [o29x8980,
   o29x9042])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0150 : Tree := (.leaf [o29x9096,o29x5337,o29x9544])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0151 : Tree := (.leaf [o29x9096,o29x5337,o29x9710])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0152 : Tree := (.leaf [o29x9710])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0153 : Tree := (.split [o29x5235, o29x5317, o29x5336,
    o29x9000, o29x5147, o29x9021, o29x5320, o29x5760,
   o29x4967, o29x5456, o29x5564, o29x9162, o29x5989, o29x4992, o29x9715] q29x10f3Part0149
    q29x10f3Part0150 q29x10f3Part0151 q29x10f3Part0152)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0154 : Tree := (.leaf [o29x5336, o29x9021, o29x9491,
    o29x9594, o29x4972, o29x6038,
   o29x5401])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0155 : Tree := (.leaf
    [o29x5336,o29x9096,o29x5147,o29x4992,o29x5401])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0156 : Tree := (.leaf
    [o29x5336,o29x9096,o29x9491,o29x9668,o29x9594,o29x9549])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0157 : Tree := (.leaf
    [o29x5588,o29x9491,o29x9594,o29x5502,o29x6038])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0158 : Tree := (.split [o29x8983, o29x5317, o29x9000,
    o29x5320, o29x5760, o29x9310, o29x5456, o29x9710,
   o29x5564, o29x9715] q29x10f3Part0154 q29x10f3Part0155 q29x10f3Part0156 q29x10f3Part0157)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0159 : Tree := (.leaf [o29x5235, o29x5485])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0160 : Tree := (.leaf [o29x5320,o29x5456])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0161 : Tree := (.leaf [o29x5485,o29x5320,o29x9554])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0162 : Tree := (.leaf [o29x9245,o29x9554,o29x9479])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0163 : Tree := (.split [o29x5191, o29x4943, o29x9345,
    o29x9000, o29x5647, o29x9124, o29x9491, o29x9594,
   o29x9643, o29x9710, o29x4972, o29x9715, o29x6037, o29x9544, o29x6038, o29x9499, o29x9044]
    q29x10f3Part0159 q29x10f3Part0160 q29x10f3Part0161 q29x10f3Part0162)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0164 : Tree := (.split [o29x5632, o29x9298, o29x8985,
    o29x9123, o29x5487, o29x5412, o29x9086, o29x5101,
   o29x9071, o29x5634, o29x8988, o29x9234, o29x5354, o29x5107, o29x9067, o29x5028, o29x5728,
   o29x9522, o29x6018, o29x6017, o29x5335, o29x6190, o29x9111, o29x5420, o29x9570, o29x6019,
   o29x9542, o29x9088, o29x5512, o29x9014, o29x5627, o29x5221, o29x9114, o29x9489, o29x5540]
    q29x10f3Part0148 q29x10f3Part0153 q29x10f3Part0158 q29x10f3Part0163)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0165 : Tree := (.split [o29x5294, o29x5237, o29x5452,
    o29x9084, o29x5186, o29x9070, o29x9481, o29x5747,
   o29x9078, o29x5636, o29x9119, o29x9048, o29x5226, o29x6042, o29x5322, o29x5980, o29x5558,
   o29x5299, o29x6002, o29x9201, o29x9100, o29x5440, o29x5610, o29x5611, o29x9240, o29x9523,
   o29x9655, o29x9524, o29x9095, o29x6003, o29x9526, o29x9510, o29x9132, o29x9112, o29x9089,
   o29x9036, o29x5458, o29x5166, o29x9486, o29x9709, o29x5169, o29x9472, o29x9170, o29x9529,
   o29x9192, o29x9487, o29x5533, o29x9530, o29x5660, o29x9646, o29x6043, o29x9091, o29x9080,
   o29x6039, o29x5380] q29x10f3Part0101 q29x10f3Part0122 q29x10f3Part0143 q29x10f3Part0164)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0166 : Tree := (.leaf [o29x5191, o29x5101, o29x4972,
    o29x9715])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0167 : Tree := (.leaf [o29x9018,o29x5101,o29x9643,o29x9715])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0168 : Tree := (.leaf [o29x9299,o29x9248,o29x9680,o29x9688])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0169 : Tree := (.leaf [o29x5191,o29x5666,o29x9688])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0170 : Tree := (.split [o29x9245, o29x5588, o29x9071,
    o29x8988, o29x9124, o29x6042,
   o29x6017, o29x9111, o29x6019, o29x5228, o29x9531, o29x5989, o29x9479, o29x9473, o29x5221,
   o29x5763] q29x10f3Part0166 q29x10f3Part0167 q29x10f3Part0168 q29x10f3Part0169)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0171 : Tree := (.leaf [o29x9299, o29x5456, o29x9111])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0172 : Tree := (.leaf
    [o29x9071,o29x8988,o29x5028,o29x5456,o29x9111,o29x9178,o29x5641])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0173 : Tree := (.leaf [o29x9299,o29x9096,o29x6050,o29x9688])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0174 : Tree := (.leaf [o29x9299,o29x5485,o29x9111,o29x9688])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0175 : Tree := (.split [o29x9018, o29x5186, o29x5306,
    o29x9668, o29x6042, o29x5610, o29x9643, o29x5564,
   o29x9132, o29x9112, o29x9557, o29x5458, o29x9189, o29x9170, o29x5221, o29x9646, o29x9091]
    q29x10f3Part0171 q29x10f3Part0172 q29x10f3Part0173 q29x10f3Part0174)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0176 : Tree := (.leaf [o29x5485, o29x9018])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0177 : Tree := (.leaf [o29x9018,o29x9643,o29x9080])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0178 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0179 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0180 : Tree := (.split [o29x9299, o29x9248, o29x6050,
    o29x9255, o29x5561, o29x5654, o29x5610, o29x5564,
   o29x9559, o29x9680, o29x5763, o29x9718, o29x9688] q29x10f3Part0176 q29x10f3Part0177
    q29x10f3Part0178 q29x10f3Part0179)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0182 : Tree := (.leaf [o29x6050])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0183 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0184 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0185 : Tree := (.split [o29x9299, o29x9245, o29x9248,
    o29x5690, o29x9255, o29x5561, o29x5654, o29x9680,
   o29x5763, o29x9281, o29x9718, o29x9688] q29x10f3Part0181 q29x10f3Part0182 q29x10f3Part0183
    q29x10f3Part0184)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0186 : Tree := (.split [o29x5632, o29x5237, o29x5452,
    o29x5298,
   o29x5759, o29x9086, o29x9078, o29x5976, o29x9234, o29x5636, o29x9491, o29x9119, o29x5226,
   o29x5243, o29x5728, o29x5558, o29x9589, o29x5246, o29x6018, o29x9594, o29x9100, o29x5502,
   o29x9554, o29x9095, o29x9542, o29x6036, o29x9192, o29x6037, o29x9122, o29x6038, o29x9717,
   o29x9501, o29x5380] q29x10f3Part0170 q29x10f3Part0175 q29x10f3Part0180 q29x10f3Part0185)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0187 : Tree := (.leaf [o29x8983, o29x9071, o29x5320,
    o29x5976,
   o29x9087, o29x5337, o29x9554])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0188 : Tree := (.leaf
    [o29x8983,o29x5336,o29x5320,o29x9087,o29x5337,o29x9093,o29x5880,o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0189 : Tree := (.leaf
    [o29x5976,o29x9087,o29x6050,o29x9093,o29x5561,o29x5880,o29x9554,o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0190 : Tree := (.leaf [o29x9299,o29x6050,o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0191 : Tree := (.split [o29x9018, o29x5237, o29x5186,
    o29x9234, o29x6042, o29x5728, o29x5324, o29x5456, o29x9095,
   o29x5934, o29x9646, o29x6038, o29x9080] q29x10f3Part0187 q29x10f3Part0188 q29x10f3Part0189
    q29x10f3Part0190)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0192 : Tree := (.leaf [o29x8983, o29x5237, o29x5336,
    o29x5320, o29x9234, o29x9612,
   o29x9095, o29x9112])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0193 : Tree := (.leaf
    [o29x8983,o29x9077,o29x5336,o29x5320,o29x5148,o29x9234,o29x9424,o29x6189,o29x9612])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0194 : Tree := (.leaf
    [o29x8983,o29x5929,o29x5336,o29x9424,o29x9612,o29x9205])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0195 : Tree := (.leaf
    [o29x5237,o29x9234,o29x5561,o29x9554,o29x6189,o29x9095,o29x9496,o29x6038])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0196 : Tree := (.split [o29x9018, o29x5186, o29x5494,
    o29x5103, o29x9087, o29x6050, o29x6042, o29x5337,
   o29x9093, o29x5404, o29x5880, o29x5324, o29x5456, o29x6003, o29x9448, o29x5934, o29x9646,
   o29x9080, o29x9105] q29x10f3Part0192 q29x10f3Part0193 q29x10f3Part0194 q29x10f3Part0195)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0197 : Tree := (.leaf [o29x9018, o29x5237])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0198 : Tree := (.leaf [o29x5203,o29x9018,o29x5103,o29x9448])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0199 : Tree := (.leaf [o29x9299])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0200 : Tree := (.leaf [o29x9299])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0201 : Tree := (.split [o29x5485, o29x5186, o29x5691,
    o29x5494, o29x9087, o29x9424, o29x6050, o29x6042,
   o29x5561, o29x5630, o29x5324, o29x9554, o29x6189, o29x5456, o29x9205, o29x5934, o29x9496,
   o29x5531, o29x9684] q29x10f3Part0197 q29x10f3Part0198 q29x10f3Part0199 q29x10f3Part0200)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0202 : Tree := (.leaf [o29x9018, o29x5728, o29x9080,
   o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0203 : Tree := (.leaf
    [o29x9018,o29x5494,o29x9087,o29x5728,o29x9080,o29x9105])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0204 : Tree := (.leaf
    [o29x5485,o29x5486,o29x9255,o29x5630,o29x6189])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0205 : Tree := (.leaf
    [o29x5485,o29x5486,o29x9248,o29x9255,o29x5324])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0206 : Tree := (.split [o29x9299, o29x6050, o29x5561,
    o29x5404, o29x6038] q29x10f3Part0202 q29x10f3Part0203 q29x10f3Part0204 q29x10f3Part0205)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0207 : Tree := (.split [o29x5632, o29x5452, o29x9084,
    o29x9096, o29x9086, o29x5319, o29x5346, o29x9078,
   o29x5636, o29x9375, o29x5288, o29x9119, o29x5306, o29x5226, o29x9668, o29x5180, o29x5558,
   o29x6002, o29x6018, o29x9509, o29x5654, o29x9100, o29x5610, o29x9643, o29x5564, o29x6016,
   o29x6098, o29x5641, o29x9542, o29x9561, o29x5458, o29x9615, o29x6047, o29x9057, o29x9170,
   o29x9192, o29x6199, o29x6195, o29x9122, o29x9717, o29x5539, o29x9718, o29x5380]
    q29x10f3Part0191 q29x10f3Part0196 q29x10f3Part0201 q29x10f3Part0206)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0208 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0209 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0210 : Tree := (.split [o29x5294, o29x9298, o29x5445,
    o29x5487, o29x5607, o29x9000, o29x5647, o29x9481,
   o29x5747, o29x5634, o29x9508, o29x5760, o29x5637, o29x5303, o29x5618, o29x6021, o29x6068,
   o29x9067, o29x6069, o29x5751, o29x9522, o29x9644, o29x9310, o29x5440, o29x5335, o29x5455,
   o29x9655, o29x9524, o29x5695, o29x9549, o29x5999, o29x5735, o29x9194, o29x9378, o29x9188,
   o29x9088, o29x9537, o29x9528, o29x5328, o29x9709, o29x6011, o29x6149, o29x5709, o29x9544,
   o29x5627, o29x6028, o29x6070, o29x6030, o29x9113, o29x9512, o29x9489, o29x6032, o29x9355,
   o29x6166, o29x5599, o29x9538, o29x9109] q29x10f3Part0186 q29x10f3Part0207 q29x10f3Part0208
    q29x10f3Part0209)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0211 : Tree := (.leaf [o29x5005,
   o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0212 : Tree := (.leaf [o29x5235])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0213 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0214 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0215 : Tree := (.split [o29x5622, o29x4943,
   o29x9123, o29x5687, o29x6099, o29x5179, o29x9060, o29x9468, o29x9658] q29x10f3Part0211
    q29x10f3Part0212 q29x10f3Part0213 q29x10f3Part0214)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0216 : Tree := (.leaf [o29x6099,o29x9712])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0217 : Tree := (.leaf [o29x9589,o29x9712])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0218 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0219 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0220 : Tree := (.split
    [o29x5191,o29x4943,o29x9312,o29x9060,o29x9658] q29x10f3Part0216 q29x10f3Part0217
    q29x10f3Part0218 q29x10f3Part0219)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0221 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0222 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0223 : Tree := (.split [o29x5483, o29x5316, o29x5302,
    o29x5949, o29x9305, o29x5009,
   o29x5487, o29x9084, o29x5412, o29x9248, o29x9075, o29x9249, o29x9516, o29x9250, o29x9569,
   o29x9086, o29x5450, o29x5804, o29x9234, o29x5690, o29x9517, o29x6066, o29x5243, o29x5751,
   o29x5164, o29x5864, o29x5453, o29x9229, o29x9377, o29x9676, o29x9557, o29x5656, o29x9471,
   o29x6123, o29x5463, o29x9004, o29x9659, o29x5224, o29x5965] q29x10f3Part0215 q29x10f3Part0220
    q29x10f3Part0221 q29x10f3Part0222)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0224 : Tree := (.leaf [o29x5483])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0225 : Tree := (.leaf [o29x5235,o29x9070,o29x9078,o29x9060])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0226 : Tree := (.leaf [o29x5483])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0227 : Tree := (.leaf [o29x5483])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0228 : Tree := (.split [o29x5191, o29x9305, o29x5009,
   o29x5237, o29x9312, o29x9248, o29x9075, o29x5975, o29x9125, o29x9719] q29x10f3Part0224
    q29x10f3Part0225 q29x10f3Part0226 q29x10f3Part0227)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0229 : Tree := (.leaf [o29x9312,
   o29x9070, o29x9075])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0230 : Tree := (.leaf [o29x9070,o29x9075,o29x5101])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0231 : Tree := (.leaf [o29x9312,o29x9048])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0232 : Tree := (.leaf [o29x9312,o29x9075,o29x9371])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0233 : Tree := (.split [o29x5191, o29x5237, o29x5452,
    o29x9248, o29x9021, o29x9071, o29x9078, o29x9310,
   o29x9125, o29x9524, o29x4972, o29x9111, o29x9709, o29x9544, o29x5380] q29x10f3Part0229
    q29x10f3Part0230 q29x10f3Part0231 q29x10f3Part0232)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0234 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0235 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0236 : Tree := (.split [o29x5294, o29x9298, o29x9123,
    o29x5487, o29x5298, o29x5412, o29x5759, o29x5607,
   o29x5647, o29x9481, o29x9086, o29x5634, o29x9234, o29x9508, o29x5690, o29x6066, o29x6068,
   o29x5226, o29x5243, o29x9237, o29x5246, o29x9229, o29x9100, o29x5335, o29x9554, o29x5695,
   o29x9570, o29x9542, o29x5228, o29x9537, o29x9557, o29x6123, o29x9486, o29x9473, o29x9004,
   o29x6070, o29x5221, o29x9355, o29x9356, o29x5599] q29x10f3Part0228 q29x10f3Part0233
    q29x10f3Part0234 q29x10f3Part0235)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0237 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0238 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0239 : Tree := (.split [o29x5632, o29x9245, o29x5588,
    o29x9345, o29x5285, o29x5747, o29x5276, o29x5760,
   o29x9480, o29x9491, o29x9119, o29x5299, o29x9482, o29x9492, o29x6058, o29x9509, o29x9594,
   o29x9235, o29x9072, o29x9494, o29x9564, o29x6059, o29x5509, o29x5666, o29x9117, o29x9565,
   o29x5229, o29x9518, o29x6061, o29x6062, o29x9566, o29x9232, o29x9567, o29x6064, o29x9479,
   o29x9545, o29x5995, o29x6046, o29x9496, o29x9507, o29x5763, o29x9568, o29x9514, o29x9373,
   o29x9501, o29x9281] q29x10f3Part0223 q29x10f3Part0236 q29x10f3Part0237 q29x10f3Part0238)
/-- Generated certificate helper. -/
noncomputable def q29x10f3Part0240 : Tree := (.split [] q29x10f3Part0080
    q29x10f3Part0165 q29x10f3Part0210 q29x10f3Part0239)

/-- Generated certificate tree. -/
noncomputable def q29x10f3 : Tree := q29x10f3Part0240
theorem okq29x10f3 : (covered 29 dirs29 (5, 2, 5) (0, -1, 0) (1, 0, 1) q29x10f3 |||
  (sunMask% [
      "280401z14/az11/40200800008104058z10/2008z20/1z18/1z40/4000000008z39/4z52/80000",
      "100224002002096z17/1z19/2z11/8z14/2z99/60402z49/20402z199/8z12/4z74/2000001z16",
      "/4z10/8z706/1000080000000046z34/30000000080000000004z39/40000400000001800008z2",
      "4/80004800024z50/4z125/80000cz18/18000322z113/10200002z17/8z411/21z73/1z3434/2",
      "08z14/1z82/21020000081z13/2z85/1z224/4z14/1z49/100202z11/42404z23/1z13/1000000",
      "002z47/1080000448z43/1z122/24z35/102000000008z10/4cz32/1000000601z258/20088z18",
      "/2z19/a100000002100006z336/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
