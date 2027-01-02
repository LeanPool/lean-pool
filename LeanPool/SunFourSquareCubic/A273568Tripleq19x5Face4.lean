/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x5 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x5f4` for the tripleq19x5face4 case. -/
noncomputable def q19x5f4Part0000 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0001 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0004 : Tree := (.leaf [o19x2790])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0005 : Tree := (.leaf [o19x2790])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0006 : Tree := (.split [o19x2711,
   o19x4481, o19x4262, o19x2713, o19x2612, o19x2988] q19x5f4Part0002 q19x5f4Part0003
    q19x5f4Part0004 q19x5f4Part0005)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0007 : Tree := (.leaf [o19x2711, o19x4481, o19x2658])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0008 : Tree := (.leaf
    [o19x2658,o19x4494,o19x2808,o19x4627,o19x3284,o19x4628])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0009 : Tree := (.leaf
    [o19x4481,o19x2790,o19x4494,o19x4627,o19x4462])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0010 : Tree := (.leaf
    [o19x2790,o19x4464,o19x2808,o19x3284,o19x4628])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0011 : Tree := (.split [o19x4316, o19x4262, o19x2713,
    o19x2609, o19x4523, o19x4283, o19x4626, o19x4241,
   o19x4295] q19x5f4Part0007 q19x5f4Part0008 q19x5f4Part0009 q19x5f4Part0010)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0012 : Tree := (.leaf [o19x2711,o19x4262,o19x2713])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0013 : Tree := (.leaf [o19x4262,o19x2713,o19x2609])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0014 : Tree := (.leaf [o19x4319])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0015 : Tree := (.leaf [o19x4319])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0016 : Tree := (.split
    [o19x4314,o19x3073,o19x4481,o19x2790,o19x4490] q19x5f4Part0012 q19x5f4Part0013
    q19x5f4Part0014 q19x5f4Part0015)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0017 : Tree := (.leaf [o19x2713, o19x2609,
   o19x4523, o19x2612])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0018 : Tree := (.leaf
    [o19x2609,o19x4319,o19x4523,o19x4241,o19x2808,o19x4295])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0019 : Tree := (.leaf [o19x4314,o19x2859,o19x4474,o19x4319])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0020 : Tree := (.leaf
    [o19x4314,o19x2859,o19x4474,o19x4319,o19x4629,o19x2808])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0021 : Tree := (.split [o19x4481, o19x2790, o19x4316,
    o19x4262, o19x4361, o19x4462] q19x5f4Part0017 q19x5f4Part0018 q19x5f4Part0019
    q19x5f4Part0020)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0022 : Tree := (.split [o19x2712, o19x4302, o19x4505,
    o19x3255, o19x4432, o19x3162, o19x4545, o19x4356,
   o19x2774, o19x2718, o19x4484, o19x3242, o19x4485, o19x4487, o19x4390, o19x3329, o19x4323,
   o19x4491, o19x4338, o19x4492, o19x4357, o19x4553, o19x3251, o19x4623, o19x4624, o19x2736,
   o19x4502, o19x4508, o19x2996, o19x4504, o19x3071, o19x4625, o19x2998] q19x5f4Part0006
    q19x5f4Part0011 q19x5f4Part0016 q19x5f4Part0021)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0023 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0024 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0025 : Tree := (.leaf
    [o19x2790,o19x4316,o19x4356,o19x4323,o19x4504])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0026 : Tree := (.leaf [o19x2790,o19x4635,o19x3081])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0027 : Tree := (.split [o19x2713, o19x4432, o19x2609,
    o19x4523, o19x2718, o19x4283, o19x4626,
   o19x4241, o19x4487, o19x4632, o19x4357, o19x4553, o19x4633, o19x3251, o19x4623, o19x4634,
   o19x4624, o19x4502, o19x3284, o19x4330] q19x5f4Part0023 q19x5f4Part0024 q19x5f4Part0025
    q19x5f4Part0026)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0028 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0029 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0030 : Tree := (.leaf [o19x4633])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0031 : Tree := (.leaf [o19x4633,o19x3216])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0032 : Tree := (.split [o19x2601, o19x2563, o19x2623,
    o19x2713, o19x3255, o19x3240, o19x4487, o19x4632,
   o19x4634, o19x2786] q19x5f4Part0028 q19x5f4Part0029 q19x5f4Part0030 q19x5f4Part0031)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0033 : Tree := (.leaf [o19x4316, o19x2609, o19x4523,
    o19x4241, o19x4491, o19x4553, o19x4504])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0034 : Tree := (.leaf [o19x2601,o19x2609,o19x4241,o19x4456])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0035 : Tree := (.leaf
    [o19x4316,o19x4319,o19x4456,o19x4553,o19x4313,o19x4504])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0036 : Tree := (.leaf
    [o19x2601,o19x2915,o19x4316,o19x4319,o19x4456])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0037 : Tree := (.split [o19x2790, o19x3255, o19x4432,
    o19x4397, o19x2718, o19x4321, o19x4421, o19x4485,
   o19x4487, o19x4361, o19x4357, o19x4633, o19x3251, o19x4623, o19x4593, o19x4502, o19x2996]
    q19x5f4Part0033 q19x5f4Part0034 q19x5f4Part0035 q19x5f4Part0036)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0038 : Tree := (.leaf [o19x2609, o19x4487, o19x4632,
    o19x4633, o19x4634])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0039 : Tree := (.leaf [o19x4289,o19x4487,o19x4632])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0040 : Tree := (.leaf
    [o19x4289,o19x2790,o19x4432,o19x4485,o19x4487,o19x4456])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0041 : Tree := (.leaf [o19x4289,o19x4456,o19x4632])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0042 : Tree := (.split [o19x2601, o19x2563, o19x3255,
    o19x3240, o19x3218, o19x4397, o19x4421, o19x3216,
   o19x4593, o19x2786] q19x5f4Part0038 q19x5f4Part0039 q19x5f4Part0040 q19x5f4Part0041)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0043 : Tree := (.split [o19x4464, o19x2712, o19x4302,
    o19x4505, o19x3162, o19x2774, o19x2941, o19x4484,
   o19x4390, o19x4359, o19x3285, o19x3286, o19x4338, o19x4492, o19x2808, o19x4630, o19x4295,
   o19x2736, o19x4508, o19x4631, o19x3288, o19x4628, o19x4625, o19x4604, o19x2998, o19x4431,
   o19x2787] q19x5f4Part0027 q19x5f4Part0032 q19x5f4Part0037 q19x5f4Part0042)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0044 : Tree := (.split [o19x4469, o19x2622, o19x2729,
    o19x3168, o19x4358, o19x4555, o19x4318,
    o19x4513, o19x3004, o19x2980, o19x3006, o19x2982, o19x4541, o19x4367, o19x3062, o19x3059,
    o19x3139, o19x4618, o19x2751, o19x3265, o19x3008, o19x2613, o19x4325, o19x4522, o19x3009,
    o19x3267, o19x2614, o19x2987, o19x2625, o19x4308, o19x4495, o19x3063, o19x2618, o19x4619,
    o19x4620, o19x4621, o19x3273, o19x4622, o19x3166, o19x3274, o19x3276, o19x4615, o19x3064,
    o19x3016, o19x3017, o19x4480, o19x4511, o19x4297] q19x5f4Part0000 q19x5f4Part0001
    q19x5f4Part0022 q19x5f4Part0043)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0045 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0046 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0047 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0048 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0049 : Tree := (.leaf [o19x2729, o19x2712, o19x2771,
    o19x3059])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0050 : Tree := (.leaf [o19x2771,o19x2899,o19x3244])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0051 : Tree := (.leaf
    [o19x2729,o19x2712,o19x3059,o19x4456,o19x4492])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0052 : Tree := (.leaf [o19x2771,o19x2899,o19x4456,o19x3244])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0053 : Tree := (.split [o19x4289, o19x4302, o19x3162,
    o19x4318, o19x4421, o19x4618, o19x4495, o19x4565,
   o19x2924] q19x5f4Part0049 q19x5f4Part0050 q19x5f4Part0051 q19x5f4Part0052)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0054 : Tree := (.leaf [o19x4618])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0055 : Tree := (.leaf [o19x2962,o19x2969,o19x3025,o19x4246])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0056 : Tree := (.leaf [o19x2632,o19x2969,o19x4618])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0057 : Tree := (.leaf [o19x2821,o19x2632,o19x2969])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0058 : Tree := (.split [o19x4289, o19x2627, o19x4317,
    o19x4302, o19x2771, o19x4274, o19x4641, o19x2615,
   o19x3244, o19x4565] q19x5f4Part0054 q19x5f4Part0055 q19x5f4Part0056 q19x5f4Part0057)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0059 : Tree := (.split [o19x4469, o19x2622, o19x4505,
    o19x3240, o19x4397, o19x3004, o19x3253, o19x3009,
   o19x2614, o19x4308, o19x3236, o19x3063, o19x4640, o19x2618, o19x4619, o19x4630, o19x4295,
   o19x3276, o19x3216, o19x4511, o19x4625, o19x4604, o19x4431] q19x5f4Part0047 q19x5f4Part0048
    q19x5f4Part0053 q19x5f4Part0058)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0060 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0061 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0062 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0063 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0064 : Tree := (.leaf [o19x3276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0065 : Tree := (.leaf [o19x2885])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0066 : Tree := (.split [o19x4321] q19x5f4Part0062
    q19x5f4Part0063 q19x5f4Part0064 q19x5f4Part0065)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0067 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0068 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0071 : Tree := (.split [o19x2885,o19x4321] q19x5f4Part0067
    q19x5f4Part0068 q19x5f4Part0069 q19x5f4Part0070)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0072 : Tree := (.split [o19x4469, o19x4289, o19x2627,
    o19x4317, o19x2771, o19x4270, o19x3240, o19x4594,
   o19x2969, o19x2899, o19x4454, o19x4274, o19x2950, o19x4292, o19x2615, o19x4246, o19x3244,
   o19x3236, o19x2907, o19x4368, o19x4642, o19x4630, o19x4295, o19x4573, o19x4276, o19x4608,
   o19x4565, o19x3216, o19x4591, o19x4604, o19x3291] q19x5f4Part0060 q19x5f4Part0061
    q19x5f4Part0066 q19x5f4Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0073 : Tree := (.split [o19x2601, o19x2563, o19x4525,
    o19x4464, o19x4636, o19x3255, o19x4637, o19x3218,
   o19x4551, o19x4612, o19x4638, o19x4360, o19x4578, o19x4471, o19x4632, o19x4522, o19x3286,
   o19x3293, o19x4639, o19x3196, o19x4467, o19x3251, o19x3166, o19x3064, o19x3067, o19x2786,
   o19x2787] q19x5f4Part0045 q19x5f4Part0046 q19x5f4Part0059 q19x5f4Part0072)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0074 : Tree := (.leaf [o19x4438,
   o19x4534])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0075 : Tree := (.leaf [o19x4490])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0076 : Tree := (.leaf [o19x4438,o19x4534])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0077 : Tree := (.leaf [o19x4299,o19x3092])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0078 : Tree := (.split [o19x2739, o19x4481, o19x4282,
    o19x4304,
   o19x2980, o19x2827, o19x4367, o19x4487, o19x4491, o19x3010, o19x4553] q19x5f4Part0074
    q19x5f4Part0075 q19x5f4Part0076 q19x5f4Part0077)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0079 : Tree := (.leaf [o19x4469, o19x2980, o19x4491])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0080 : Tree := (.leaf [o19x4469,o19x2980,o19x2808])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0081 : Tree := (.leaf [o19x4299,o19x4304,o19x2980,o19x2827])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0082 : Tree := (.leaf [o19x4469,o19x4299,o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0083 : Tree := (.split [o19x2739, o19x4481, o19x2654,
    o19x4474, o19x4367, o19x4629, o19x4487, o19x2801,
   o19x4501] q19x5f4Part0079 q19x5f4Part0080 q19x5f4Part0081 q19x5f4Part0082)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0084 : Tree := (.leaf [o19x4282])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0085 : Tree := (.leaf [o19x4501])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0086 : Tree := (.leaf [o19x4317,o19x2793,o19x4501])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0087 : Tree := (.leaf [o19x4315,o19x4317,o19x2793])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0088 : Tree := (.split [o19x4299, o19x2954, o19x2739,
    o19x4481, o19x4304, o19x3092, o19x4360, o19x2980,
   o19x3077] q19x5f4Part0084 q19x5f4Part0085 q19x5f4Part0086 q19x5f4Part0087)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0089 : Tree := (.leaf [o19x2739])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0090 : Tree := (.leaf [o19x2654,o19x2808])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0091 : Tree := (.leaf [o19x2739,o19x4317])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0092 : Tree := (.leaf [o19x4317,o19x2654])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0093 : Tree := (.split [o19x4299, o19x2954, o19x4315,
    o19x4474, o19x4304, o19x4360, o19x4367, o19x4587] q19x5f4Part0089 q19x5f4Part0090
    q19x5f4Part0091 q19x5f4Part0092)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0094 : Tree := (.split [o19x4314, o19x2859, o19x2622,
    o19x2729, o19x4316, o19x2712, o19x2791, o19x4505, o19x4432,
   o19x4459, o19x3003, o19x4551, o19x2774, o19x4513, o19x2718, o19x2982, o19x3052, o19x3062,
   o19x3008, o19x4323, o19x4327, o19x4619, o19x4621, o19x3273, o19x2736, o19x4502, o19x4647,
   o19x4508, o19x3016, o19x3017, o19x4313] q19x5f4Part0078 q19x5f4Part0083 q19x5f4Part0088
    q19x5f4Part0093)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0095 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0096 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0097 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0098 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0099 : Tree := (.split [o19x4469, o19x2859, o19x4299,
    o19x4316, o19x2712, o19x4432, o19x4513, o19x3052, o19x4295,
   o19x3166, o19x2736] q19x5f4Part0095 q19x5f4Part0096 q19x5f4Part0097 q19x5f4Part0098)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0100 : Tree := (.leaf [o19x4299, o19x4316,
   o19x3052])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0101 : Tree := (.leaf [o19x2563])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0102 : Tree := (.leaf [o19x4314,o19x2859,o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0103 : Tree := (.leaf [o19x2859,o19x4316,o19x3052])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0104 : Tree := (.split [o19x4469, o19x4289, o19x4464,
    o19x2712, o19x3240, o19x3218, o19x4555, o19x3059,
   o19x3236, o19x2618, o19x4295, o19x4511, o19x4604, o19x2786] q19x5f4Part0100 q19x5f4Part0101
    q19x5f4Part0102 q19x5f4Part0103)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0105 : Tree := (.leaf [o19x4469])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0106 : Tree := (.leaf [o19x4469])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0107 : Tree := (.leaf [o19x2791])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0108 : Tree := (.leaf [o19x4469])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0109 : Tree := (.split
    [o19x4314,o19x2859,o19x4299,o19x4316,o19x3003,o19x4360,o19x4587] q19x5f4Part0105
    q19x5f4Part0106 q19x5f4Part0107 q19x5f4Part0108)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0110 : Tree := (.leaf [o19x4469,o19x4314,o19x2859,o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0111 : Tree := (.split [o19x2954, o19x2915, o19x4315,
    o19x2622, o19x2729, o19x4505, o19x4459, o19x2654,
   o19x2948, o19x4474, o19x4551, o19x2774, o19x4638, o19x4397, o19x2982, o19x4541, o19x4367,
   o19x4421, o19x4485, o19x3153, o19x4648, o19x3008, o19x4456, o19x3009, o19x2614, o19x4308,
   o19x4386, o19x4628, o19x4313, o19x4625, o19x4297, o19x4431, o19x2787, o19x4586] q19x5f4Part0099
    q19x5f4Part0104 q19x5f4Part0109 q19x5f4Part0110)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0112 : Tree := (.leaf [o19x2739, o19x2622, o19x3092,
    o19x4513, o19x3077, o19x4534])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0113 : Tree := (.leaf [o19x2739,o19x3077])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0114 : Tree := (.leaf [o19x3003])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0115 : Tree := (.leaf [o19x3077])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0116 : Tree := (.leaf [o19x4310])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0117 : Tree := (.split [o19x2915,o19x2622,o19x4328]
    q19x5f4Part0113 q19x5f4Part0114 q19x5f4Part0115 q19x5f4Part0116)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0118 : Tree := (.leaf
    [o19x2915,o19x2816,o19x3077,o19x2840,o19x4328])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0119 : Tree := (.leaf [o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0120 : Tree := (.leaf [o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0121 : Tree := (.leaf [o19x2816,o19x2840])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0122 : Tree := (.leaf [o19x2816,o19x4616])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0123 : Tree := (.split
    [o19x2915,o19x4365,o19x4333,o19x4328,o19x4310] q19x5f4Part0119 q19x5f4Part0120
    q19x5f4Part0121 q19x5f4Part0122)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0124 : Tree := (.split [o19x4314, o19x2859, o19x4299,
    o19x2954, o19x4315, o19x2729, o19x4316, o19x4317,
   o19x2712, o19x2791, o19x2793, o19x2794, o19x4304, o19x4360, o19x2870, o19x4352, o19x3052,
   o19x3062, o19x4307, o19x4323, o19x4587, o19x4327, o19x4649, o19x4520, o19x4312, o19x4313]
    q19x5f4Part0112 q19x5f4Part0117 q19x5f4Part0118 q19x5f4Part0123)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0125 : Tree := (.leaf [o19x2654])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0126 : Tree := (.leaf [o19x2654])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0127 : Tree := (.leaf [o19x4362])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0128 : Tree := (.leaf [o19x2654])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0129 : Tree := (.split [o19x2622, o19x2729, o19x2791,
    o19x2794, o19x4327] q19x5f4Part0125 q19x5f4Part0126 q19x5f4Part0127 q19x5f4Part0128)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0130 : Tree := (.leaf
    [o19x2622,o19x4616,o19x2654,o19x2794,o19x2979,o19x4368])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0131 : Tree := (.leaf [o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0132 : Tree := (.leaf [o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0133 : Tree := (.leaf [o19x3092,o19x2918])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0134 : Tree := (.leaf [o19x2918])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0135 : Tree := (.split [o19x2729, o19x2791, o19x4616,
    o19x2794, o19x2870, o19x4323, o19x4362, o19x4327,
   o19x4366] q19x5f4Part0131 q19x5f4Part0132 q19x5f4Part0133 q19x5f4Part0134)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0136 : Tree := (.leaf [o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0137 : Tree := (.leaf [o19x2654,o19x4366])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0138 : Tree := (.leaf [o19x2870,o19x4366])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0140 : Tree := (.split [o19x2791, o19x4616, o19x2794,
    o19x4402, o19x4362, o19x4310, o19x4368, o19x2918] q19x5f4Part0136 q19x5f4Part0137
    q19x5f4Part0138 q19x5f4Part0139)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0141 : Tree := (.split [o19x4314, o19x2859, o19x4299,
    o19x2954, o19x2915, o19x4315, o19x4316, o19x4317,
   o19x4301, o19x2793, o19x4304, o19x2977, o19x4360, o19x4365, o19x4333, o19x4367, o19x2951,
   o19x2910, o19x4587, o19x4328] q19x5f4Part0129 q19x5f4Part0130 q19x5f4Part0135
    q19x5f4Part0140)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0142 : Tree := (.split [o19x4332, o19x4525, o19x4302,
    o19x3255, o19x3162, o19x3002, o19x4318, o19x4319,
   o19x4643, o19x2941, o19x4484, o19x3253, o19x4321, o19x4322, o19x3242, o19x4305, o19x3025,
   o19x4390, o19x4325, o19x3036, o19x4361, o19x4522, o19x4492, o19x2925, o19x2923, o19x2952,
   o19x4644, o19x4605, o19x4645, o19x4646, o19x4330, o19x4462, o19x2924, o19x2939] q19x5f4Part0094
    q19x5f4Part0111 q19x5f4Part0124 q19x5f4Part0141)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0143 : Tree := (.leaf [o19x2563, o19x2729,
   o19x2712, o19x4619])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0144 : Tree := (.leaf
    [o19x2563,o19x2771,o19x2632,o19x2969,o19x4619,o19x4565])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0145 : Tree := (.leaf [o19x2859,o19x2969,o19x4485])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0146 : Tree := (.leaf
    [o19x2771,o19x2632,o19x2969,o19x4306,o19x4652,o19x4565])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0147 : Tree := (.split [o19x2622, o19x4302, o19x3162,
    o19x4318, o19x3207, o19x2899, o19x3025,
   o19x4522, o19x2614, o19x3286, o19x2618, o19x4583, o19x3184] q19x5f4Part0143 q19x5f4Part0144
    q19x5f4Part0145 q19x5f4Part0146)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0148 : Tree := (.leaf [o19x2622, o19x4318, o19x3025,
    o19x2618, o19x4619])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0149 : Tree := (.leaf [o19x2622,o19x2821,o19x2618,o19x4276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0150 : Tree := (.leaf
    [o19x2622,o19x4318,o19x4306,o19x3025,o19x2618])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0151 : Tree := (.leaf [o19x2821,o19x4306,o19x4276,o19x4591])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0152 : Tree := (.split [o19x2563, o19x2627, o19x4254,
    o19x2771, o19x2624, o19x2632, o19x2969, o19x4375,
   o19x4522, o19x2615, o19x4565] q19x5f4Part0148 q19x5f4Part0149 q19x5f4Part0150
    q19x5f4Part0151)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0153 : Tree := (.leaf [o19x2618])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0154 : Tree := (.leaf [o19x2771,o19x2632,o19x2618])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0155 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0156 : Tree := (.leaf [o19x2771,o19x2632])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0157 : Tree := (.split [o19x2859, o19x4302, o19x3162,
    o19x4318, o19x4402, o19x4333, o19x3207, o19x2969,
   o19x4485, o19x2899, o19x4375, o19x4454, o19x3025, o19x4522, o19x3286, o19x4463] q19x5f4Part0153
    q19x5f4Part0154 q19x5f4Part0155 q19x5f4Part0156)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0158 : Tree := (.leaf [o19x4318, o19x2615])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0159 : Tree := (.leaf [o19x2615])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0160 : Tree := (.leaf [o19x4318])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0161 : Tree := (.leaf [o19x2877,o19x2615])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0162 : Tree := (.split [o19x2859, o19x2627, o19x2771,
    o19x2632, o19x4304, o19x4402, o19x4333, o19x3207,
   o19x2969, o19x4375, o19x4454] q19x5f4Part0158 q19x5f4Part0159 q19x5f4Part0160
    q19x5f4Part0161)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0163 : Tree := (.split [o19x4469, o19x4411, o19x4289,
    o19x4636,
   o19x3255, o19x3240, o19x4459, o19x3168, o19x4612, o19x4638, o19x4476, o19x4643, o19x2981,
   o19x4367, o19x3062, o19x4486, o19x4471, o19x4456, o19x3009, o19x4308, o19x3236, o19x4605,
   o19x4651, o19x3276, o19x3065, o19x4330, o19x4625, o19x4297, o19x4604, o19x4431, o19x2786,
   o19x2787] q19x5f4Part0147 q19x5f4Part0152 q19x5f4Part0157 q19x5f4Part0162)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0164 : Tree := (.leaf [o19x3276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0165 : Tree := (.leaf [o19x2885,o19x2877])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0166 : Tree := (.leaf [o19x2885,o19x2877,o19x3276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0167 : Tree := (.leaf [o19x2885,o19x2877,o19x3276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0168 : Tree := (.split [o19x2563, o19x4276, o19x4565,
    o19x4297] q19x5f4Part0164 q19x5f4Part0165 q19x5f4Part0166 q19x5f4Part0167)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0173 : Tree := (.split
    [o19x2563,o19x2885,o19x2877,o19x4276,o19x4565] q19x5f4Part0169 q19x5f4Part0170
    q19x5f4Part0171 q19x5f4Part0172)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0174 : Tree := (.leaf [o19x4276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0175 : Tree := (.leaf [o19x4276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0176 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0177 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0178 : Tree := (.split
    [o19x2885,o19x2877,o19x4459,o19x2832,o19x3276] q19x5f4Part0174 q19x5f4Part0175
    q19x5f4Part0176 q19x5f4Part0177)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0183 : Tree := (.split
    [o19x2563,o19x2790,o19x2885,o19x2877,o19x4276,o19x4565] q19x5f4Part0179 q19x5f4Part0180
    q19x5f4Part0181 q19x5f4Part0182)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0184 : Tree := (.split [o19x4469, o19x4411, o19x4289,
    o19x2627, o19x4396, o19x4254, o19x2771, o19x3255,
   o19x3240, o19x2821, o19x2632, o19x3168, o19x4612, o19x4476, o19x4643, o19x4402, o19x3207,
   o19x3062, o19x2976, o19x2969, o19x2899, o19x4375, o19x4454, o19x4471, o19x2615, o19x4653,
   o19x3236, o19x3251, o19x4651, o19x4608, o19x3065, o19x4330, o19x4383, o19x4591, o19x3239,
   o19x2787] q19x5f4Part0168 q19x5f4Part0173 q19x5f4Part0178 q19x5f4Part0183)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0185 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0186 : Tree := (.leaf [o19x2771])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0187 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0188 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0189 : Tree := (.split [o19x4469, o19x4314, o19x4289,
   o19x4316, o19x2981, o19x3036, o19x4330, o19x4463] q19x5f4Part0185 q19x5f4Part0186
    q19x5f4Part0187 q19x5f4Part0188)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0190 : Tree := (.leaf [o19x3036])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0193 : Tree := (.leaf [o19x2885])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0194 : Tree := (.split [o19x4469, o19x4289, o19x2627,
    o19x4396, o19x2771, o19x2632, o19x2899, o19x3065,
   o19x4330] q19x5f4Part0190 q19x5f4Part0191 q19x5f4Part0192 q19x5f4Part0193)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0195 : Tree := (.leaf [o19x4469, o19x3036])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0196 : Tree := (.leaf [o19x4469])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0197 : Tree := (.leaf [o19x4316,o19x2791])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0198 : Tree := (.leaf [o19x2794,o19x4460])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0199 : Tree := (.split [o19x4314, o19x4299, o19x4332,
    o19x4289, o19x4335, o19x4418, o19x2826, o19x2918,
   o19x4330] q19x5f4Part0195 q19x5f4Part0196 q19x5f4Part0197 q19x5f4Part0198)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0200 : Tree := (.leaf [o19x4299, o19x2771, o19x4330])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0201 : Tree := (.leaf [o19x2885,o19x2771,o19x4330])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0202 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0203 : Tree := (.leaf [o19x2885,o19x2771])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0204 : Tree := (.split [o19x4469, o19x4289, o19x2627,
    o19x4396, o19x2877, o19x4335, o19x2632, o19x2918] q19x5f4Part0200 q19x5f4Part0201
    q19x5f4Part0202 q19x5f4Part0203)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0205 : Tree := (.split [o19x2859, o19x4315, o19x4317,
    o19x4301, o19x3255, o19x4459, o19x4616, o19x4429,
   o19x4304, o19x3212, o19x4318, o19x4476, o19x4319, o19x4643, o19x4320, o19x4484, o19x4402,
   o19x4333, o19x4367, o19x4440, o19x4305, o19x2969, o19x4375, o19x4477, o19x4454, o19x4486,
   o19x4388, o19x4361, o19x4456, o19x2951, o19x2910, o19x3201, o19x2952, o19x4328, o19x4644,
   o19x4645, o19x4461, o19x4312, o19x4364, o19x2939] q19x5f4Part0189 q19x5f4Part0194
    q19x5f4Part0199 q19x5f4Part0204)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0206 : Tree := (.leaf [o19x3062])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0207 : Tree := (.leaf [o19x3062])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0208 : Tree := (.leaf [o19x4330])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0209 : Tree := (.leaf [o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0210 : Tree := (.split [o19x4301, o19x4459, o19x3065]
    q19x5f4Part0206 q19x5f4Part0207 q19x5f4Part0208 q19x5f4Part0209)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0211 : Tree := (.leaf [o19x4301])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0212 : Tree := (.leaf [o19x4301])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0213 : Tree := (.leaf [o19x4301])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0214 : Tree := (.leaf [o19x4301])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0215 : Tree := (.split
    [o19x4459,o19x3168,o19x4471,o19x2615,o19x3065] q19x5f4Part0211 q19x5f4Part0212
    q19x5f4Part0213 q19x5f4Part0214)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0216 : Tree := (.leaf [o19x4335])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0217 : Tree := (.leaf [o19x4335,o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0218 : Tree := (.leaf [o19x4335])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0219 : Tree := (.leaf [o19x4335,o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0220 : Tree := (.split [o19x4301,o19x4459] q19x5f4Part0216
    q19x5f4Part0217 q19x5f4Part0218 q19x5f4Part0219)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0221 : Tree := (.leaf [o19x4301,o19x4335,o19x4459,o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0222 : Tree := (.split [o19x4469, o19x2859, o19x4289,
    o19x4315, o19x2627, o19x4396, o19x2885, o19x2877,
   o19x4334, o19x2771, o19x3240, o19x2821, o19x2632, o19x4304, o19x4476, o19x4333, o19x2969,
   o19x4422, o19x4477, o19x4454, o19x3285, o19x4580] q19x5f4Part0210 q19x5f4Part0215
    q19x5f4Part0220 q19x5f4Part0221)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0223 : Tree := (.split [o19x2954, o19x2915, o19x4464,
    o19x4387, o19x3002, o19x4614, o19x2971, o19x3218,
   o19x4397, o19x4360, o19x4321, o19x3242, o19x4421, o19x2950, o19x3244, o19x3068, o19x3225,
   o19x2931, o19x4362, o19x4650, o19x4386, o19x4368, o19x4630, o19x4295, o19x4311, o19x3216,
   o19x4615, o19x2917, o19x4597, o19x3262, o19x3249, o19x3304, o19x4350, o19x4480, o19x3310,
   o19x3283, o19x2924, o19x4511, o19x4586] q19x5f4Part0163 q19x5f4Part0184 q19x5f4Part0205
    q19x5f4Part0222)
/-- Generated certificate helper. -/
noncomputable def q19x5f4Part0224 : Tree := (.split [] q19x5f4Part0044 q19x5f4Part0073
    q19x5f4Part0142 q19x5f4Part0223)

/-- Generated certificate tree. -/
noncomputable def q19x5f4 : Tree := q19x5f4Part0224
theorem okq19x5f4 : (covered 19 dirs19 (2, 5, 5) (0, 0, 1) (1, 1, 0) q19x5f4 |||
  (sunMask% [
      "44z11/4z698/11z11/1z14/8z36/50128808800000220004z21/1z46/240000000008z34/32100",
      "00000048z76/2z11/2z47/8z11/2z41/4z77/40880000000100402z14/1z16/48z12/1z38/1z46",
      "/44z22/4z16/10010001z36/44z11/4z97/1z40/21z46/8z97/4z49/4z88/208z20/8z85/12z12",
      "/4z36/1z77/8z29/200000011z11/14z11/1z38/4z647/44z11/4z43/22z20/2z632/15z11/500",
      "00002z47/30100000000404z61/100c00000a06110c0000a18000010000600000008z16/208z19",
      "/180000002z115/80000018008z191/4z12/8000000001z90/8z12/8008001z24/200"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
