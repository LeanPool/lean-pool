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
noncomputable def q19x5f4_part_0000 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0001 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0004 : Tree := (.leaf [o19x2790])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0005 : Tree := (.leaf [o19x2790])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0006 : Tree := (.split [o19x2711,
   o19x4481, o19x4262, o19x2713, o19x2612, o19x2988] q19x5f4_part_0002 q19x5f4_part_0003
    q19x5f4_part_0004 q19x5f4_part_0005)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0007 : Tree := (.leaf [o19x2711, o19x4481, o19x2658])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0008 : Tree := (.leaf
    [o19x2658,o19x4494,o19x2808,o19x4627,o19x3284,o19x4628])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0009 : Tree := (.leaf
    [o19x4481,o19x2790,o19x4494,o19x4627,o19x4462])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0010 : Tree := (.leaf
    [o19x2790,o19x4464,o19x2808,o19x3284,o19x4628])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0011 : Tree := (.split [o19x4316, o19x4262, o19x2713,
    o19x2609, o19x4523, o19x4283, o19x4626, o19x4241,
   o19x4295] q19x5f4_part_0007 q19x5f4_part_0008 q19x5f4_part_0009 q19x5f4_part_0010)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0012 : Tree := (.leaf [o19x2711,o19x4262,o19x2713])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0013 : Tree := (.leaf [o19x4262,o19x2713,o19x2609])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0014 : Tree := (.leaf [o19x4319])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0015 : Tree := (.leaf [o19x4319])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0016 : Tree := (.split
    [o19x4314,o19x3073,o19x4481,o19x2790,o19x4490] q19x5f4_part_0012 q19x5f4_part_0013
    q19x5f4_part_0014 q19x5f4_part_0015)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0017 : Tree := (.leaf [o19x2713, o19x2609,
   o19x4523, o19x2612])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0018 : Tree := (.leaf
    [o19x2609,o19x4319,o19x4523,o19x4241,o19x2808,o19x4295])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0019 : Tree := (.leaf [o19x4314,o19x2859,o19x4474,o19x4319])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0020 : Tree := (.leaf
    [o19x4314,o19x2859,o19x4474,o19x4319,o19x4629,o19x2808])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0021 : Tree := (.split [o19x4481, o19x2790, o19x4316,
    o19x4262, o19x4361, o19x4462] q19x5f4_part_0017 q19x5f4_part_0018 q19x5f4_part_0019
    q19x5f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0022 : Tree := (.split [o19x2712, o19x4302, o19x4505,
    o19x3255, o19x4432, o19x3162, o19x4545, o19x4356,
   o19x2774, o19x2718, o19x4484, o19x3242, o19x4485, o19x4487, o19x4390, o19x3329, o19x4323,
   o19x4491, o19x4338, o19x4492, o19x4357, o19x4553, o19x3251, o19x4623, o19x4624, o19x2736,
   o19x4502, o19x4508, o19x2996, o19x4504, o19x3071, o19x4625, o19x2998] q19x5f4_part_0006
    q19x5f4_part_0011 q19x5f4_part_0016 q19x5f4_part_0021)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0023 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0024 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0025 : Tree := (.leaf
    [o19x2790,o19x4316,o19x4356,o19x4323,o19x4504])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0026 : Tree := (.leaf [o19x2790,o19x4635,o19x3081])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0027 : Tree := (.split [o19x2713, o19x4432, o19x2609,
    o19x4523, o19x2718, o19x4283, o19x4626,
   o19x4241, o19x4487, o19x4632, o19x4357, o19x4553, o19x4633, o19x3251, o19x4623, o19x4634,
   o19x4624, o19x4502, o19x3284, o19x4330] q19x5f4_part_0023 q19x5f4_part_0024 q19x5f4_part_0025
    q19x5f4_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0028 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0029 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0030 : Tree := (.leaf [o19x4633])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0031 : Tree := (.leaf [o19x4633,o19x3216])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0032 : Tree := (.split [o19x2601, o19x2563, o19x2623,
    o19x2713, o19x3255, o19x3240, o19x4487, o19x4632,
   o19x4634, o19x2786] q19x5f4_part_0028 q19x5f4_part_0029 q19x5f4_part_0030 q19x5f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0033 : Tree := (.leaf [o19x4316, o19x2609, o19x4523,
    o19x4241, o19x4491, o19x4553, o19x4504])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0034 : Tree := (.leaf [o19x2601,o19x2609,o19x4241,o19x4456])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0035 : Tree := (.leaf
    [o19x4316,o19x4319,o19x4456,o19x4553,o19x4313,o19x4504])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0036 : Tree := (.leaf
    [o19x2601,o19x2915,o19x4316,o19x4319,o19x4456])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0037 : Tree := (.split [o19x2790, o19x3255, o19x4432,
    o19x4397, o19x2718, o19x4321, o19x4421, o19x4485,
   o19x4487, o19x4361, o19x4357, o19x4633, o19x3251, o19x4623, o19x4593, o19x4502, o19x2996]
    q19x5f4_part_0033 q19x5f4_part_0034 q19x5f4_part_0035 q19x5f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0038 : Tree := (.leaf [o19x2609, o19x4487, o19x4632,
    o19x4633, o19x4634])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0039 : Tree := (.leaf [o19x4289,o19x4487,o19x4632])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0040 : Tree := (.leaf
    [o19x4289,o19x2790,o19x4432,o19x4485,o19x4487,o19x4456])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0041 : Tree := (.leaf [o19x4289,o19x4456,o19x4632])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0042 : Tree := (.split [o19x2601, o19x2563, o19x3255,
    o19x3240, o19x3218, o19x4397, o19x4421, o19x3216,
   o19x4593, o19x2786] q19x5f4_part_0038 q19x5f4_part_0039 q19x5f4_part_0040 q19x5f4_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0043 : Tree := (.split [o19x4464, o19x2712, o19x4302,
    o19x4505, o19x3162, o19x2774, o19x2941, o19x4484,
   o19x4390, o19x4359, o19x3285, o19x3286, o19x4338, o19x4492, o19x2808, o19x4630, o19x4295,
   o19x2736, o19x4508, o19x4631, o19x3288, o19x4628, o19x4625, o19x4604, o19x2998, o19x4431,
   o19x2787] q19x5f4_part_0027 q19x5f4_part_0032 q19x5f4_part_0037 q19x5f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0044 : Tree := (.split [o19x4469, o19x2622, o19x2729,
    o19x3168, o19x4358, o19x4555, o19x4318,
    o19x4513, o19x3004, o19x2980, o19x3006, o19x2982, o19x4541, o19x4367, o19x3062, o19x3059,
    o19x3139, o19x4618, o19x2751, o19x3265, o19x3008, o19x2613, o19x4325, o19x4522, o19x3009,
    o19x3267, o19x2614, o19x2987, o19x2625, o19x4308, o19x4495, o19x3063, o19x2618, o19x4619,
    o19x4620, o19x4621, o19x3273, o19x4622, o19x3166, o19x3274, o19x3276, o19x4615, o19x3064,
    o19x3016, o19x3017, o19x4480, o19x4511, o19x4297] q19x5f4_part_0000 q19x5f4_part_0001
    q19x5f4_part_0022 q19x5f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0045 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0046 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0047 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0048 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0049 : Tree := (.leaf [o19x2729, o19x2712, o19x2771,
    o19x3059])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0050 : Tree := (.leaf [o19x2771,o19x2899,o19x3244])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0051 : Tree := (.leaf
    [o19x2729,o19x2712,o19x3059,o19x4456,o19x4492])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0052 : Tree := (.leaf [o19x2771,o19x2899,o19x4456,o19x3244])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0053 : Tree := (.split [o19x4289, o19x4302, o19x3162,
    o19x4318, o19x4421, o19x4618, o19x4495, o19x4565,
   o19x2924] q19x5f4_part_0049 q19x5f4_part_0050 q19x5f4_part_0051 q19x5f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0054 : Tree := (.leaf [o19x4618])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0055 : Tree := (.leaf [o19x2962,o19x2969,o19x3025,o19x4246])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0056 : Tree := (.leaf [o19x2632,o19x2969,o19x4618])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0057 : Tree := (.leaf [o19x2821,o19x2632,o19x2969])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0058 : Tree := (.split [o19x4289, o19x2627, o19x4317,
    o19x4302, o19x2771, o19x4274, o19x4641, o19x2615,
   o19x3244, o19x4565] q19x5f4_part_0054 q19x5f4_part_0055 q19x5f4_part_0056 q19x5f4_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0059 : Tree := (.split [o19x4469, o19x2622, o19x4505,
    o19x3240, o19x4397, o19x3004, o19x3253, o19x3009,
   o19x2614, o19x4308, o19x3236, o19x3063, o19x4640, o19x2618, o19x4619, o19x4630, o19x4295,
   o19x3276, o19x3216, o19x4511, o19x4625, o19x4604, o19x4431] q19x5f4_part_0047 q19x5f4_part_0048
    q19x5f4_part_0053 q19x5f4_part_0058)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0060 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0061 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0062 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0063 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0064 : Tree := (.leaf [o19x3276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0065 : Tree := (.leaf [o19x2885])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0066 : Tree := (.split [o19x4321] q19x5f4_part_0062
    q19x5f4_part_0063 q19x5f4_part_0064 q19x5f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0067 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0068 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0069 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0071 : Tree := (.split [o19x2885,o19x4321] q19x5f4_part_0067
    q19x5f4_part_0068 q19x5f4_part_0069 q19x5f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0072 : Tree := (.split [o19x4469, o19x4289, o19x2627,
    o19x4317, o19x2771, o19x4270, o19x3240, o19x4594,
   o19x2969, o19x2899, o19x4454, o19x4274, o19x2950, o19x4292, o19x2615, o19x4246, o19x3244,
   o19x3236, o19x2907, o19x4368, o19x4642, o19x4630, o19x4295, o19x4573, o19x4276, o19x4608,
   o19x4565, o19x3216, o19x4591, o19x4604, o19x3291] q19x5f4_part_0060 q19x5f4_part_0061
    q19x5f4_part_0066 q19x5f4_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0073 : Tree := (.split [o19x2601, o19x2563, o19x4525,
    o19x4464, o19x4636, o19x3255, o19x4637, o19x3218,
   o19x4551, o19x4612, o19x4638, o19x4360, o19x4578, o19x4471, o19x4632, o19x4522, o19x3286,
   o19x3293, o19x4639, o19x3196, o19x4467, o19x3251, o19x3166, o19x3064, o19x3067, o19x2786,
   o19x2787] q19x5f4_part_0045 q19x5f4_part_0046 q19x5f4_part_0059 q19x5f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0074 : Tree := (.leaf [o19x4438,
   o19x4534])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0075 : Tree := (.leaf [o19x4490])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0076 : Tree := (.leaf [o19x4438,o19x4534])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0077 : Tree := (.leaf [o19x4299,o19x3092])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0078 : Tree := (.split [o19x2739, o19x4481, o19x4282,
    o19x4304,
   o19x2980, o19x2827, o19x4367, o19x4487, o19x4491, o19x3010, o19x4553] q19x5f4_part_0074
    q19x5f4_part_0075 q19x5f4_part_0076 q19x5f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0079 : Tree := (.leaf [o19x4469, o19x2980, o19x4491])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0080 : Tree := (.leaf [o19x4469,o19x2980,o19x2808])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0081 : Tree := (.leaf [o19x4299,o19x4304,o19x2980,o19x2827])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0082 : Tree := (.leaf [o19x4469,o19x4299,o19x4315])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0083 : Tree := (.split [o19x2739, o19x4481, o19x2654,
    o19x4474, o19x4367, o19x4629, o19x4487, o19x2801,
   o19x4501] q19x5f4_part_0079 q19x5f4_part_0080 q19x5f4_part_0081 q19x5f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0084 : Tree := (.leaf [o19x4282])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0085 : Tree := (.leaf [o19x4501])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0086 : Tree := (.leaf [o19x4317,o19x2793,o19x4501])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0087 : Tree := (.leaf [o19x4315,o19x4317,o19x2793])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0088 : Tree := (.split [o19x4299, o19x2954, o19x2739,
    o19x4481, o19x4304, o19x3092, o19x4360, o19x2980,
   o19x3077] q19x5f4_part_0084 q19x5f4_part_0085 q19x5f4_part_0086 q19x5f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0089 : Tree := (.leaf [o19x2739])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0090 : Tree := (.leaf [o19x2654,o19x2808])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0091 : Tree := (.leaf [o19x2739,o19x4317])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0092 : Tree := (.leaf [o19x4317,o19x2654])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0093 : Tree := (.split [o19x4299, o19x2954, o19x4315,
    o19x4474, o19x4304, o19x4360, o19x4367, o19x4587] q19x5f4_part_0089 q19x5f4_part_0090
    q19x5f4_part_0091 q19x5f4_part_0092)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0094 : Tree := (.split [o19x4314, o19x2859, o19x2622,
    o19x2729, o19x4316, o19x2712, o19x2791, o19x4505, o19x4432,
   o19x4459, o19x3003, o19x4551, o19x2774, o19x4513, o19x2718, o19x2982, o19x3052, o19x3062,
   o19x3008, o19x4323, o19x4327, o19x4619, o19x4621, o19x3273, o19x2736, o19x4502, o19x4647,
   o19x4508, o19x3016, o19x3017, o19x4313] q19x5f4_part_0078 q19x5f4_part_0083 q19x5f4_part_0088
    q19x5f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0095 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0096 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0097 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0098 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0099 : Tree := (.split [o19x4469, o19x2859, o19x4299,
    o19x4316, o19x2712, o19x4432, o19x4513, o19x3052, o19x4295,
   o19x3166, o19x2736] q19x5f4_part_0095 q19x5f4_part_0096 q19x5f4_part_0097 q19x5f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0100 : Tree := (.leaf [o19x4299, o19x4316,
   o19x3052])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0101 : Tree := (.leaf [o19x2563])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0102 : Tree := (.leaf [o19x4314,o19x2859,o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0103 : Tree := (.leaf [o19x2859,o19x4316,o19x3052])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0104 : Tree := (.split [o19x4469, o19x4289, o19x4464,
    o19x2712, o19x3240, o19x3218, o19x4555, o19x3059,
   o19x3236, o19x2618, o19x4295, o19x4511, o19x4604, o19x2786] q19x5f4_part_0100 q19x5f4_part_0101
    q19x5f4_part_0102 q19x5f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0105 : Tree := (.leaf [o19x4469])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0106 : Tree := (.leaf [o19x4469])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0107 : Tree := (.leaf [o19x2791])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0108 : Tree := (.leaf [o19x4469])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0109 : Tree := (.split
    [o19x4314,o19x2859,o19x4299,o19x4316,o19x3003,o19x4360,o19x4587] q19x5f4_part_0105
    q19x5f4_part_0106 q19x5f4_part_0107 q19x5f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0110 : Tree := (.leaf [o19x4469,o19x4314,o19x2859,o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0111 : Tree := (.split [o19x2954, o19x2915, o19x4315,
    o19x2622, o19x2729, o19x4505, o19x4459, o19x2654,
   o19x2948, o19x4474, o19x4551, o19x2774, o19x4638, o19x4397, o19x2982, o19x4541, o19x4367,
   o19x4421, o19x4485, o19x3153, o19x4648, o19x3008, o19x4456, o19x3009, o19x2614, o19x4308,
   o19x4386, o19x4628, o19x4313, o19x4625, o19x4297, o19x4431, o19x2787, o19x4586] q19x5f4_part_0099
    q19x5f4_part_0104 q19x5f4_part_0109 q19x5f4_part_0110)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0112 : Tree := (.leaf [o19x2739, o19x2622, o19x3092,
    o19x4513, o19x3077, o19x4534])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0113 : Tree := (.leaf [o19x2739,o19x3077])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0114 : Tree := (.leaf [o19x3003])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0115 : Tree := (.leaf [o19x3077])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0116 : Tree := (.leaf [o19x4310])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0117 : Tree := (.split [o19x2915,o19x2622,o19x4328]
    q19x5f4_part_0113 q19x5f4_part_0114 q19x5f4_part_0115 q19x5f4_part_0116)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0118 : Tree := (.leaf
    [o19x2915,o19x2816,o19x3077,o19x2840,o19x4328])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0119 : Tree := (.leaf [o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0120 : Tree := (.leaf [o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0121 : Tree := (.leaf [o19x2816,o19x2840])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0122 : Tree := (.leaf [o19x2816,o19x4616])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0123 : Tree := (.split
    [o19x2915,o19x4365,o19x4333,o19x4328,o19x4310] q19x5f4_part_0119 q19x5f4_part_0120
    q19x5f4_part_0121 q19x5f4_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0124 : Tree := (.split [o19x4314, o19x2859, o19x4299,
    o19x2954, o19x4315, o19x2729, o19x4316, o19x4317,
   o19x2712, o19x2791, o19x2793, o19x2794, o19x4304, o19x4360, o19x2870, o19x4352, o19x3052,
   o19x3062, o19x4307, o19x4323, o19x4587, o19x4327, o19x4649, o19x4520, o19x4312, o19x4313]
    q19x5f4_part_0112 q19x5f4_part_0117 q19x5f4_part_0118 q19x5f4_part_0123)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0125 : Tree := (.leaf [o19x2654])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0126 : Tree := (.leaf [o19x2654])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0127 : Tree := (.leaf [o19x4362])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0128 : Tree := (.leaf [o19x2654])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0129 : Tree := (.split [o19x2622, o19x2729, o19x2791,
    o19x2794, o19x4327] q19x5f4_part_0125 q19x5f4_part_0126 q19x5f4_part_0127 q19x5f4_part_0128)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0130 : Tree := (.leaf
    [o19x2622,o19x4616,o19x2654,o19x2794,o19x2979,o19x4368])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0131 : Tree := (.leaf [o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0132 : Tree := (.leaf [o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0133 : Tree := (.leaf [o19x3092,o19x2918])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0134 : Tree := (.leaf [o19x2918])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0135 : Tree := (.split [o19x2729, o19x2791, o19x4616,
    o19x2794, o19x2870, o19x4323, o19x4362, o19x4327,
   o19x4366] q19x5f4_part_0131 q19x5f4_part_0132 q19x5f4_part_0133 q19x5f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0136 : Tree := (.leaf [o19x2622])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0137 : Tree := (.leaf [o19x2654,o19x4366])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0138 : Tree := (.leaf [o19x2870,o19x4366])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0140 : Tree := (.split [o19x2791, o19x4616, o19x2794,
    o19x4402, o19x4362, o19x4310, o19x4368, o19x2918] q19x5f4_part_0136 q19x5f4_part_0137
    q19x5f4_part_0138 q19x5f4_part_0139)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0141 : Tree := (.split [o19x4314, o19x2859, o19x4299,
    o19x2954, o19x2915, o19x4315, o19x4316, o19x4317,
   o19x4301, o19x2793, o19x4304, o19x2977, o19x4360, o19x4365, o19x4333, o19x4367, o19x2951,
   o19x2910, o19x4587, o19x4328] q19x5f4_part_0129 q19x5f4_part_0130 q19x5f4_part_0135
    q19x5f4_part_0140)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0142 : Tree := (.split [o19x4332, o19x4525, o19x4302,
    o19x3255, o19x3162, o19x3002, o19x4318, o19x4319,
   o19x4643, o19x2941, o19x4484, o19x3253, o19x4321, o19x4322, o19x3242, o19x4305, o19x3025,
   o19x4390, o19x4325, o19x3036, o19x4361, o19x4522, o19x4492, o19x2925, o19x2923, o19x2952,
   o19x4644, o19x4605, o19x4645, o19x4646, o19x4330, o19x4462, o19x2924, o19x2939] q19x5f4_part_0094
    q19x5f4_part_0111 q19x5f4_part_0124 q19x5f4_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0143 : Tree := (.leaf [o19x2563, o19x2729,
   o19x2712, o19x4619])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0144 : Tree := (.leaf
    [o19x2563,o19x2771,o19x2632,o19x2969,o19x4619,o19x4565])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0145 : Tree := (.leaf [o19x2859,o19x2969,o19x4485])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0146 : Tree := (.leaf
    [o19x2771,o19x2632,o19x2969,o19x4306,o19x4652,o19x4565])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0147 : Tree := (.split [o19x2622, o19x4302, o19x3162,
    o19x4318, o19x3207, o19x2899, o19x3025,
   o19x4522, o19x2614, o19x3286, o19x2618, o19x4583, o19x3184] q19x5f4_part_0143 q19x5f4_part_0144
    q19x5f4_part_0145 q19x5f4_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0148 : Tree := (.leaf [o19x2622, o19x4318, o19x3025,
    o19x2618, o19x4619])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0149 : Tree := (.leaf [o19x2622,o19x2821,o19x2618,o19x4276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0150 : Tree := (.leaf
    [o19x2622,o19x4318,o19x4306,o19x3025,o19x2618])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0151 : Tree := (.leaf [o19x2821,o19x4306,o19x4276,o19x4591])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0152 : Tree := (.split [o19x2563, o19x2627, o19x4254,
    o19x2771, o19x2624, o19x2632, o19x2969, o19x4375,
   o19x4522, o19x2615, o19x4565] q19x5f4_part_0148 q19x5f4_part_0149 q19x5f4_part_0150
    q19x5f4_part_0151)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0153 : Tree := (.leaf [o19x2618])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0154 : Tree := (.leaf [o19x2771,o19x2632,o19x2618])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0155 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0156 : Tree := (.leaf [o19x2771,o19x2632])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0157 : Tree := (.split [o19x2859, o19x4302, o19x3162,
    o19x4318, o19x4402, o19x4333, o19x3207, o19x2969,
   o19x4485, o19x2899, o19x4375, o19x4454, o19x3025, o19x4522, o19x3286, o19x4463] q19x5f4_part_0153
    q19x5f4_part_0154 q19x5f4_part_0155 q19x5f4_part_0156)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0158 : Tree := (.leaf [o19x4318, o19x2615])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0159 : Tree := (.leaf [o19x2615])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0160 : Tree := (.leaf [o19x4318])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0161 : Tree := (.leaf [o19x2877,o19x2615])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0162 : Tree := (.split [o19x2859, o19x2627, o19x2771,
    o19x2632, o19x4304, o19x4402, o19x4333, o19x3207,
   o19x2969, o19x4375, o19x4454] q19x5f4_part_0158 q19x5f4_part_0159 q19x5f4_part_0160
    q19x5f4_part_0161)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0163 : Tree := (.split [o19x4469, o19x4411, o19x4289,
    o19x4636,
   o19x3255, o19x3240, o19x4459, o19x3168, o19x4612, o19x4638, o19x4476, o19x4643, o19x2981,
   o19x4367, o19x3062, o19x4486, o19x4471, o19x4456, o19x3009, o19x4308, o19x3236, o19x4605,
   o19x4651, o19x3276, o19x3065, o19x4330, o19x4625, o19x4297, o19x4604, o19x4431, o19x2786,
   o19x2787] q19x5f4_part_0147 q19x5f4_part_0152 q19x5f4_part_0157 q19x5f4_part_0162)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0164 : Tree := (.leaf [o19x3276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0165 : Tree := (.leaf [o19x2885,o19x2877])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0166 : Tree := (.leaf [o19x2885,o19x2877,o19x3276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0167 : Tree := (.leaf [o19x2885,o19x2877,o19x3276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0168 : Tree := (.split [o19x2563, o19x4276, o19x4565,
    o19x4297] q19x5f4_part_0164 q19x5f4_part_0165 q19x5f4_part_0166 q19x5f4_part_0167)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0171 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0173 : Tree := (.split
    [o19x2563,o19x2885,o19x2877,o19x4276,o19x4565] q19x5f4_part_0169 q19x5f4_part_0170
    q19x5f4_part_0171 q19x5f4_part_0172)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0174 : Tree := (.leaf [o19x4276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0175 : Tree := (.leaf [o19x4276])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0176 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0177 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0178 : Tree := (.split
    [o19x2885,o19x2877,o19x4459,o19x2832,o19x3276] q19x5f4_part_0174 q19x5f4_part_0175
    q19x5f4_part_0176 q19x5f4_part_0177)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0181 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0182 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0183 : Tree := (.split
    [o19x2563,o19x2790,o19x2885,o19x2877,o19x4276,o19x4565] q19x5f4_part_0179 q19x5f4_part_0180
    q19x5f4_part_0181 q19x5f4_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0184 : Tree := (.split [o19x4469, o19x4411, o19x4289,
    o19x2627, o19x4396, o19x4254, o19x2771, o19x3255,
   o19x3240, o19x2821, o19x2632, o19x3168, o19x4612, o19x4476, o19x4643, o19x4402, o19x3207,
   o19x3062, o19x2976, o19x2969, o19x2899, o19x4375, o19x4454, o19x4471, o19x2615, o19x4653,
   o19x3236, o19x3251, o19x4651, o19x4608, o19x3065, o19x4330, o19x4383, o19x4591, o19x3239,
   o19x2787] q19x5f4_part_0168 q19x5f4_part_0173 q19x5f4_part_0178 q19x5f4_part_0183)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0185 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0186 : Tree := (.leaf [o19x2771])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0187 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0188 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0189 : Tree := (.split [o19x4469, o19x4314, o19x4289,
   o19x4316, o19x2981, o19x3036, o19x4330, o19x4463] q19x5f4_part_0185 q19x5f4_part_0186
    q19x5f4_part_0187 q19x5f4_part_0188)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0190 : Tree := (.leaf [o19x3036])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0193 : Tree := (.leaf [o19x2885])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0194 : Tree := (.split [o19x4469, o19x4289, o19x2627,
    o19x4396, o19x2771, o19x2632, o19x2899, o19x3065,
   o19x4330] q19x5f4_part_0190 q19x5f4_part_0191 q19x5f4_part_0192 q19x5f4_part_0193)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0195 : Tree := (.leaf [o19x4469, o19x3036])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0196 : Tree := (.leaf [o19x4469])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0197 : Tree := (.leaf [o19x4316,o19x2791])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0198 : Tree := (.leaf [o19x2794,o19x4460])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0199 : Tree := (.split [o19x4314, o19x4299, o19x4332,
    o19x4289, o19x4335, o19x4418, o19x2826, o19x2918,
   o19x4330] q19x5f4_part_0195 q19x5f4_part_0196 q19x5f4_part_0197 q19x5f4_part_0198)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0200 : Tree := (.leaf [o19x4299, o19x2771, o19x4330])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0201 : Tree := (.leaf [o19x2885,o19x2771,o19x4330])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0202 : Tree := (.leaf [o19x4299])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0203 : Tree := (.leaf [o19x2885,o19x2771])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0204 : Tree := (.split [o19x4469, o19x4289, o19x2627,
    o19x4396, o19x2877, o19x4335, o19x2632, o19x2918] q19x5f4_part_0200 q19x5f4_part_0201
    q19x5f4_part_0202 q19x5f4_part_0203)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0205 : Tree := (.split [o19x2859, o19x4315, o19x4317,
    o19x4301, o19x3255, o19x4459, o19x4616, o19x4429,
   o19x4304, o19x3212, o19x4318, o19x4476, o19x4319, o19x4643, o19x4320, o19x4484, o19x4402,
   o19x4333, o19x4367, o19x4440, o19x4305, o19x2969, o19x4375, o19x4477, o19x4454, o19x4486,
   o19x4388, o19x4361, o19x4456, o19x2951, o19x2910, o19x3201, o19x2952, o19x4328, o19x4644,
   o19x4645, o19x4461, o19x4312, o19x4364, o19x2939] q19x5f4_part_0189 q19x5f4_part_0194
    q19x5f4_part_0199 q19x5f4_part_0204)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0206 : Tree := (.leaf [o19x3062])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0207 : Tree := (.leaf [o19x3062])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0208 : Tree := (.leaf [o19x4330])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0209 : Tree := (.leaf [o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0210 : Tree := (.split [o19x4301, o19x4459, o19x3065]
    q19x5f4_part_0206 q19x5f4_part_0207 q19x5f4_part_0208 q19x5f4_part_0209)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0211 : Tree := (.leaf [o19x4301])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0212 : Tree := (.leaf [o19x4301])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0213 : Tree := (.leaf [o19x4301])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0214 : Tree := (.leaf [o19x4301])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0215 : Tree := (.split
    [o19x4459,o19x3168,o19x4471,o19x2615,o19x3065] q19x5f4_part_0211 q19x5f4_part_0212
    q19x5f4_part_0213 q19x5f4_part_0214)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0216 : Tree := (.leaf [o19x4335])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0217 : Tree := (.leaf [o19x4335,o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0218 : Tree := (.leaf [o19x4335])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0219 : Tree := (.leaf [o19x4335,o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0220 : Tree := (.split [o19x4301,o19x4459] q19x5f4_part_0216
    q19x5f4_part_0217 q19x5f4_part_0218 q19x5f4_part_0219)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0221 : Tree := (.leaf [o19x4301,o19x4335,o19x4459,o19x4471])
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0222 : Tree := (.split [o19x4469, o19x2859, o19x4289,
    o19x4315, o19x2627, o19x4396, o19x2885, o19x2877,
   o19x4334, o19x2771, o19x3240, o19x2821, o19x2632, o19x4304, o19x4476, o19x4333, o19x2969,
   o19x4422, o19x4477, o19x4454, o19x3285, o19x4580] q19x5f4_part_0210 q19x5f4_part_0215
    q19x5f4_part_0220 q19x5f4_part_0221)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0223 : Tree := (.split [o19x2954, o19x2915, o19x4464,
    o19x4387, o19x3002, o19x4614, o19x2971, o19x3218,
   o19x4397, o19x4360, o19x4321, o19x3242, o19x4421, o19x2950, o19x3244, o19x3068, o19x3225,
   o19x2931, o19x4362, o19x4650, o19x4386, o19x4368, o19x4630, o19x4295, o19x4311, o19x3216,
   o19x4615, o19x2917, o19x4597, o19x3262, o19x3249, o19x3304, o19x4350, o19x4480, o19x3310,
   o19x3283, o19x2924, o19x4511, o19x4586] q19x5f4_part_0163 q19x5f4_part_0184 q19x5f4_part_0205
    q19x5f4_part_0222)
/-- Generated certificate helper. -/
noncomputable def q19x5f4_part_0224 : Tree := (.split [] q19x5f4_part_0044 q19x5f4_part_0073
    q19x5f4_part_0142 q19x5f4_part_0223)

/-- Generated certificate tree. -/
noncomputable def q19x5f4 : Tree := q19x5f4_part_0224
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
