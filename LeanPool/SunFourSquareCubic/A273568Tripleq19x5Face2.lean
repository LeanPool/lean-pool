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


/-- Subdivision tree `q19x5f2` for the tripleq19x5face2 case. -/
noncomputable def q19x5f2_part_0000 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0001 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0002 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0003 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0004 : Tree := (.leaf [o19x4300,o19x3030,o19x4517])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0005 : Tree := (.leaf
    [o19x4300,o19x2729,o19x3002,o19x4325,o19x3067])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0006 : Tree := (.split [o19x4262, o19x3255, o19x4512,
    o19x2658, o19x4513, o19x2720, o19x2756,
   o19x2575, o19x2751, o19x4514, o19x4340, o19x3010, o19x3012, o19x4515, o19x4516, o19x3051,
   o19x3056, o19x2594, o19x3016, o19x2760] q19x5f2_part_0002 q19x5f2_part_0003 q19x5f2_part_0004
    q19x5f2_part_0005)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0007 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0008 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0009 : Tree := (.leaf [o19x4515,o19x4519])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0010 : Tree := (.leaf [o19x4515])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0011 : Tree := (.split [o19x4253, o19x4233, o19x4290,
    o19x4262, o19x4432, o19x4449, o19x2751, o19x4514,
   o19x3056, o19x4518] q19x5f2_part_0007 q19x5f2_part_0008 q19x5f2_part_0009 q19x5f2_part_0010)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0012 : Tree := (.leaf [o19x4512, o19x2751, o19x4514,
    o19x4515, o19x3056])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0013 : Tree := (.leaf [o19x2697,o19x2751,o19x4514])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0014 : Tree := (.leaf [o19x2697,o19x3057,o19x4514])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0015 : Tree := (.leaf
    [o19x2697,o19x4300,o19x3255,o19x3059,o19x2751,o19x3057])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0016 : Tree := (.split [o19x4253, o19x4233, o19x4432,
    o19x4449, o19x4394, o19x2908, o19x3053, o19x4519,
   o19x3054, o19x4518] q19x5f2_part_0012 q19x5f2_part_0013 q19x5f2_part_0014 q19x5f2_part_0015)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0017 : Tree := (.leaf [o19x2729, o19x4512, o19x2658,
    o19x2575, o19x3008, o19x3010, o19x3067])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0018 : Tree := (.leaf [o19x4253,o19x4512,o19x2575,o19x3057])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0019 : Tree := (.leaf
    [o19x4253,o19x4331,o19x2729,o19x2827,o19x3057])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0020 : Tree := (.leaf
    [o19x2729,o19x2827,o19x3057,o19x3010,o19x4312,o19x3067])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0021 : Tree := (.split [o19x4300, o19x3255, o19x4432,
    o19x4513, o19x2908, o19x3052, o19x3053, o19x3059,
   o19x2751, o19x4324, o19x4340, o19x3012, o19x4515, o19x4516, o19x3016, o19x3054, o19x4520]
    q19x5f2_part_0017 q19x5f2_part_0018 q19x5f2_part_0019 q19x5f2_part_0020)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0022 : Tree := (.split [o19x3032, o19x2712, o19x2791,
    o19x4505, o19x4459, o19x4282, o19x4438, o19x3004,
   o19x3156, o19x4448, o19x3036, o19x3009, o19x4339, o19x4506, o19x4507, o19x2726, o19x3039,
   o19x2736, o19x4508, o19x4509, o19x3085, o19x4366, o19x4510, o19x2737, o19x4511, o19x4288,
   o19x2813] q19x5f2_part_0006 q19x5f2_part_0011 q19x5f2_part_0016 q19x5f2_part_0021)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0025 : Tree := (.leaf [o19x4300])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0026 : Tree := (.leaf [o19x4300])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0027 : Tree := (.split [o19x4469,
   o19x2622, o19x4262, o19x2713, o19x2575, o19x4522] q19x5f2_part_0023 q19x5f2_part_0024
    q19x5f2_part_0025 q19x5f2_part_0026)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0028 : Tree := (.leaf [o19x4469, o19x2622, o19x4523])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0029 : Tree := (.leaf
    [o19x4523,o19x2614,o19x4524,o19x4507,o19x2594,o19x3085])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0030 : Tree := (.leaf
    [o19x4300,o19x3032,o19x4507,o19x2594,o19x3085])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0031 : Tree := (.leaf
    [o19x2622,o19x4300,o19x2614,o19x4524,o19x3071])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0032 : Tree := (.split [o19x2729, o19x4262, o19x2713,
    o19x4512, o19x2658, o19x2720, o19x2756, o19x2575,
   o19x3039] q19x5f2_part_0028 q19x5f2_part_0029 q19x5f2_part_0030 q19x5f2_part_0031)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0033 : Tree := (.leaf [o19x4262, o19x4512,
   o19x2658, o19x2575])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0034 : Tree := (.leaf
    [o19x4512,o19x2658,o19x2827,o19x2575,o19x4507,o19x3039])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0035 : Tree := (.leaf
    [o19x4314,o19x2859,o19x3170,o19x2827,o19x3072,o19x4507])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0036 : Tree := (.leaf [o19x4314,o19x2859,o19x3170,o19x2827])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0037 : Tree := (.split [o19x2622, o19x4300, o19x2729,
    o19x2713, o19x4324, o19x3071] q19x5f2_part_0033 q19x5f2_part_0034 q19x5f2_part_0035
    q19x5f2_part_0036)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0038 : Tree := (.leaf [o19x4469,o19x4262,o19x2713])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0039 : Tree := (.leaf [o19x4262,o19x2713,o19x4512])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0040 : Tree := (.leaf [o19x2827])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0041 : Tree := (.leaf [o19x2827])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0042 : Tree := (.split
    [o19x2859,o19x4525,o19x2622,o19x4300,o19x2613] q19x5f2_part_0038 q19x5f2_part_0039
    q19x5f2_part_0040 q19x5f2_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0043 : Tree := (.split [o19x2712, o19x2791, o19x4505,
    o19x3255, o19x4432, o19x2624, o19x4459, o19x3002,
   o19x4282, o19x4513, o19x3004, o19x4352, o19x3059, o19x2751, o19x3156, o19x3008, o19x4521,
   o19x4325, o19x3009, o19x4339, o19x4340, o19x3010, o19x3012, o19x4516, o19x3051, o19x2736,
   o19x4508, o19x3016, o19x4520, o19x4462, o19x4510, o19x4511, o19x3067] q19x5f2_part_0027
    q19x5f2_part_0032 q19x5f2_part_0037 q19x5f2_part_0042)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0044 : Tree := (.split [o19x2711, o19x4481, o19x4316,
    o19x4482, o19x2977, o19x4318, o19x4483,
    o19x2979, o19x2980, o19x2718, o19x4484, o19x2981, o19x2982, o19x4322, o19x4367, o19x4485,
    o19x4486, o19x4487, o19x4488, o19x4489, o19x4323, o19x4490, o19x4491, o19x4264, o19x2986,
    o19x2987, o19x4349, o19x2988, o19x4492, o19x4493, o19x4494, o19x4495, o19x4496, o19x2725,
    o19x2990, o19x4497, o19x2992, o19x2703, o19x4498, o19x4499, o19x4500, o19x4501, o19x4502,
    o19x2995, o19x4503, o19x3135, o19x4504, o19x2998] q19x5f2_part_0000 q19x5f2_part_0001
    q19x5f2_part_0022 q19x5f2_part_0043)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0045 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0046 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0047 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0048 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0049 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0050 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0052 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0053 : Tree := (.split [o19x4433,o19x3052] q19x5f2_part_0049
    q19x5f2_part_0050 q19x5f2_part_0051 q19x5f2_part_0052)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0054 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0055 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0056 : Tree := (.leaf [o19x4433])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0057 : Tree := (.leaf [o19x4499])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0058 : Tree := (.split [o19x3052] q19x5f2_part_0054
    q19x5f2_part_0055 q19x5f2_part_0056 q19x5f2_part_0057)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0059 : Tree := (.split [o19x2711, o19x2697, o19x4263,
    o19x2762, o19x4280, o19x4449, o19x2663, o19x2721,
   o19x2667, o19x4347, o19x4403, o19x3146, o19x4527, o19x3091, o19x2584, o19x4337, o19x4528,
   o19x4257, o19x4529, o19x3104, o19x4530, o19x2726, o19x4531, o19x4532, o19x4519, o19x2672,
   o19x3039, o19x4279, o19x3097, o19x2737, o19x4533] q19x5f2_part_0047 q19x5f2_part_0048
    q19x5f2_part_0053 q19x5f2_part_0058)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0060 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0061 : Tree := (.leaf [o19x4232])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0062 : Tree := (.leaf [o19x4489])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0063 : Tree := (.leaf [o19x4451,o19x4347,o19x4489,o19x2584])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0064 : Tree := (.leaf [o19x4355,o19x4437,o19x4347])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0065 : Tree := (.leaf [o19x4437,o19x4347,o19x4489])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0066 : Tree := (.split [o19x2697, o19x4263, o19x2762,
    o19x2791, o19x4280, o19x2667, o19x3118, o19x4337,
   o19x4257, o19x2672] q19x5f2_part_0062 q19x5f2_part_0063 q19x5f2_part_0064 q19x5f2_part_0065)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0067 : Tree := (.leaf [o19x4316, o19x4505, o19x4280,
    o19x4485])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0068 : Tree := (.leaf [o19x4280,o19x4403,o19x4337])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0069 : Tree := (.leaf [o19x4280,o19x4403,o19x4337,o19x3057])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0070 : Tree := (.leaf
    [o19x4316,o19x4505,o19x4485,o19x3009,o19x3057])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0071 : Tree := (.split [o19x2697, o19x2791, o19x4459,
    o19x2980, o19x3053, o19x4489, o19x2987, o19x2672,
   o19x4443] q19x5f2_part_0067 q19x5f2_part_0068 q19x5f2_part_0069 q19x5f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0072 : Tree := (.split [o19x2711, o19x4481, o19x2712,
    o19x4449, o19x2908, o19x4484, o19x4534, o19x2986,
   o19x4528, o19x4349, o19x4492, o19x4494, o19x3093, o19x4497, o19x2992, o19x2726, o19x4519,
   o19x4499, o19x3039, o19x4510, o19x2737, o19x2813, o19x2998] q19x5f2_part_0060 q19x5f2_part_0061
    q19x5f2_part_0066 q19x5f2_part_0071)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0073 : Tree := (.split [o19x4253, o19x4233, o19x3073,
    o19x3032, o19x3074, o19x4432, o19x3001, o19x4394,
   o19x2715, o19x3003, o19x2716, o19x3077, o19x2655, o19x4444, o19x2988, o19x4514, o19x4506,
   o19x4516, o19x4500, o19x4353, o19x3082, o19x4526, o19x3084, o19x4503, o19x4504, o19x4288,
   o19x4518] q19x5f2_part_0045 q19x5f2_part_0046 q19x5f2_part_0059 q19x5f2_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0074 : Tree := (.leaf [o19x4233, o19x4316,
   o19x4505, o19x2992])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0075 : Tree := (.leaf
    [o19x4233,o19x4280,o19x4437,o19x4347,o19x2992,o19x2672])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0076 : Tree := (.leaf
    [o19x4280,o19x4437,o19x2800,o19x4347,o19x4544,o19x2672])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0077 : Tree := (.leaf [o19x4314,o19x4347,o19x3059])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0078 : Tree := (.split [o19x4481, o19x2791, o19x4459,
    o19x2980, o19x4412, o19x4403, o19x4489,
   o19x2988, o19x4494, o19x4506, o19x4497, o19x3111, o19x4543] q19x5f2_part_0074 q19x5f2_part_0075
    q19x5f2_part_0076 q19x5f2_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0079 : Tree := (.leaf [o19x4481, o19x2980, o19x4489,
    o19x4497, o19x2992])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0080 : Tree := (.leaf [o19x4481,o19x4355,o19x4497,o19x4531])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0081 : Tree := (.leaf [o19x4355,o19x2800,o19x4531,o19x3097])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0082 : Tree := (.leaf
    [o19x4481,o19x2980,o19x2800,o19x4489,o19x4497])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0083 : Tree := (.split [o19x4233, o19x4263, o19x2604,
    o19x4280, o19x4545, o19x4437, o19x4347, o19x2831,
   o19x2988, o19x4544, o19x2672] q19x5f2_part_0079 q19x5f2_part_0080 q19x5f2_part_0081
    q19x5f2_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0084 : Tree := (.leaf [o19x2980, o19x4257])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0085 : Tree := (.leaf [o19x4257])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0086 : Tree := (.leaf [o19x4348,o19x4257])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0087 : Tree := (.leaf [o19x2980])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0088 : Tree := (.split [o19x4314, o19x4263, o19x4280,
    o19x4437, o19x2794, o19x4412, o19x3112, o19x2829,
   o19x4347, o19x2831, o19x3146] q19x5f2_part_0084 q19x5f2_part_0085 q19x5f2_part_0086
    q19x5f2_part_0087)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0089 : Tree := (.leaf [o19x4497])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0090 : Tree := (.leaf [o19x4280,o19x4437,o19x4497])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0091 : Tree := (.leaf [o19x4280,o19x4437])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0092 : Tree := (.leaf [o19x2954])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0093 : Tree := (.split [o19x4314, o19x2791, o19x4459,
    o19x2980, o19x4412, o19x3112, o19x2829, o19x4347,
   o19x4403, o19x3059, o19x2831, o19x3146, o19x4489, o19x2988, o19x4506, o19x2746] q19x5f2_part_0089
    q19x5f2_part_0090 q19x5f2_part_0091 q19x5f2_part_0092)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0094 : Tree := (.split [o19x2711, o19x2693, o19x2697,
    o19x3074,
   o19x4432, o19x3162, o19x4449, o19x2715, o19x4482, o19x2716, o19x3005, o19x3138, o19x2982,
   o19x4322, o19x4541, o19x3139, o19x4444, o19x2986, o19x4528, o19x4492, o19x3057, o19x3046,
   o19x4499, o19x3142, o19x4542, o19x2760, o19x2708, o19x4510, o19x2737, o19x4288, o19x4518,
   o19x2813] q19x5f2_part_0078 q19x5f2_part_0083 q19x5f2_part_0088 q19x5f2_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0095 : Tree := (.leaf [o19x4499])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0096 : Tree := (.leaf [o19x4433,o19x4348])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0097 : Tree := (.leaf [o19x4433,o19x4348,o19x4499])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0098 : Tree := (.leaf [o19x4433,o19x4348,o19x4499])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0099 : Tree := (.split [o19x4233, o19x4531, o19x2672,
    o19x4504] q19x5f2_part_0095 q19x5f2_part_0096 q19x5f2_part_0097 q19x5f2_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0100 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0101 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0104 : Tree := (.split
    [o19x4233,o19x4433,o19x4348,o19x4531,o19x2672] q19x5f2_part_0100 q19x5f2_part_0101
    q19x5f2_part_0102 q19x5f2_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0106 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0108 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0109 : Tree := (.split
    [o19x4233,o19x4300,o19x4433,o19x4348,o19x4531,o19x2672] q19x5f2_part_0105 q19x5f2_part_0106
    q19x5f2_part_0107 q19x5f2_part_0108)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0110 : Tree := (.leaf [o19x4531])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0111 : Tree := (.leaf [o19x4531])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0112 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0113 : Tree := (.leaf [o19x4314])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0114 : Tree := (.split
    [o19x4433,o19x4348,o19x3162,o19x4376,o19x4499] q19x5f2_part_0110 q19x5f2_part_0111
    q19x5f2_part_0112 q19x5f2_part_0113)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0115 : Tree := (.split [o19x2711, o19x2693, o19x2697,
    o19x4263, o19x2889, o19x2604, o19x4280, o19x4432,
   o19x4449, o19x4355, o19x4437, o19x2715, o19x4482, o19x3005, o19x3138, o19x4412, o19x4322,
   o19x4546, o19x3112, o19x4347, o19x4403, o19x2831, o19x3146, o19x4444, o19x4528, o19x3149,
   o19x4257, o19x4516, o19x3111, o19x3142, o19x4542, o19x2853, o19x2760, o19x3097, o19x4288,
   o19x4547] q19x5f2_part_0099 q19x5f2_part_0104 q19x5f2_part_0109 q19x5f2_part_0114)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0116 : Tree := (.leaf [o19x4322])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0117 : Tree := (.leaf [o19x4322])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0118 : Tree := (.leaf [o19x4444])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0119 : Tree := (.leaf [o19x2760])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0120 : Tree := (.split [o19x2792, o19x3162, o19x4542]
    q19x5f2_part_0116 q19x5f2_part_0117 q19x5f2_part_0118 q19x5f2_part_0119)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0121 : Tree := (.leaf [o19x2792])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0122 : Tree := (.leaf [o19x2792])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0123 : Tree := (.leaf [o19x2792])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0124 : Tree := (.leaf [o19x2792])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0125 : Tree := (.split
    [o19x3162,o19x4482,o19x4444,o19x4257,o19x4542] q19x5f2_part_0121 q19x5f2_part_0122
    q19x5f2_part_0123 q19x5f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0126 : Tree := (.leaf [o19x2792,o19x3344,o19x3162,o19x4444])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0127 : Tree := (.leaf [o19x3344])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0128 : Tree := (.leaf [o19x3344,o19x4444])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0129 : Tree := (.leaf [o19x3344,o19x4444])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0130 : Tree := (.leaf [o19x3344])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0131 : Tree := (.split [o19x2792,o19x3162] q19x5f2_part_0127
    q19x5f2_part_0128 q19x5f2_part_0129 q19x5f2_part_0130)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0132 : Tree := (.split [o19x2711, o19x4314, o19x2816,
    o19x2697, o19x4263, o19x2889, o19x4433, o19x4348,
   o19x2861, o19x4280, o19x4449, o19x4355, o19x4437, o19x2794, o19x3138, o19x2829, o19x4347,
   o19x3323, o19x3146, o19x3153, o19x4448, o19x4380] q19x5f2_part_0120 q19x5f2_part_0125
    q19x5f2_part_0126 q19x5f2_part_0131)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0133 : Tree := (.leaf [o19x2954])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0134 : Tree := (.leaf [o19x4280])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0135 : Tree := (.leaf [o19x2954])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0136 : Tree := (.leaf [o19x2954])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0137 : Tree := (.split [o19x2711, o19x2859, o19x2697,
   o19x2729, o19x4541, o19x4359, o19x2760, o19x2746] q19x5f2_part_0133 q19x5f2_part_0134
    q19x5f2_part_0135 q19x5f2_part_0136)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0138 : Tree := (.leaf [o19x4359])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0140 : Tree := (.leaf [o19x4433])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0141 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0142 : Tree := (.split [o19x2711, o19x2697, o19x4263,
    o19x2889, o19x4280, o19x4437, o19x4403, o19x4542,
   o19x2760] q19x5f2_part_0138 q19x5f2_part_0139 q19x5f2_part_0140 q19x5f2_part_0141)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0143 : Tree := (.leaf [o19x2954, o19x4280, o19x2760])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0144 : Tree := (.leaf [o19x4433,o19x4280,o19x2760])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0145 : Tree := (.leaf [o19x4433,o19x4280])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0146 : Tree := (.leaf [o19x2954])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0147 : Tree := (.split [o19x2711, o19x2697, o19x4263,
    o19x2889, o19x4348, o19x3344, o19x4437, o19x2746] q19x5f2_part_0143 q19x5f2_part_0144
    q19x5f2_part_0145 q19x5f2_part_0146)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0148 : Tree := (.leaf [o19x2711, o19x4359])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0149 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0150 : Tree := (.leaf [o19x4304,o19x3319])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0151 : Tree := (.leaf [o19x2729,o19x4302])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0152 : Tree := (.split [o19x2859, o19x2954, o19x2739,
    o19x2697, o19x3344, o19x3330, o19x4346, o19x2760,
   o19x4345] q19x5f2_part_0148 q19x5f2_part_0149 q19x5f2_part_0150 q19x5f2_part_0151)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0153 : Tree := (.split [o19x4314, o19x2816, o19x2762,
    o19x2792, o19x4432, o19x3162, o19x2949, o19x2794,
   o19x2863, o19x4430, o19x4438, o19x3004, o19x2980, o19x3005, o19x3138, o19x2827, o19x2982,
   o19x4470, o19x2870, o19x3112, o19x2829, o19x4347, o19x2831, o19x3139, o19x3146, o19x3153,
   o19x4389, o19x4324, o19x3057, o19x4340, o19x2840, o19x3158, o19x4548, o19x4357, o19x4309,
   o19x3351, o19x2852, o19x3101, o19x4313, o19x4428] q19x5f2_part_0137 q19x5f2_part_0142
    q19x5f2_part_0147 q19x5f2_part_0152)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0154 : Tree := (.split [o19x4299, o19x4331, o19x3032,
    o19x3122, o19x4394, o19x4356, o19x2754, o19x4535,
   o19x2908, o19x3077, o19x4352, o19x3052, o19x3053, o19x4527, o19x4337, o19x4536, o19x4537,
   o19x2964, o19x3104, o19x2726, o19x4519, o19x3039, o19x2807, o19x4354, o19x4424, o19x3130,
   o19x3096, o19x3134, o19x4538, o19x4539, o19x2995, o19x4540, o19x4427, o19x3135, o19x4475,
   o19x3136, o19x3055, o19x4443, o19x2998] q19x5f2_part_0094 q19x5f2_part_0115 q19x5f2_part_0132
    q19x5f2_part_0153)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0155 : Tree := (.leaf [o19x4320,
   o19x3253])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0156 : Tree := (.leaf [o19x2613])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0157 : Tree := (.leaf [o19x2954,o19x4320])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0158 : Tree := (.leaf [o19x4320,o19x3253])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0159 : Tree := (.split [o19x4332, o19x2622, o19x2794,
    o19x2774,
   o19x4318, o19x4319, o19x2982, o19x2751, o19x3008, o19x3010, o19x4553] q19x5f2_part_0155
    q19x5f2_part_0156 q19x5f2_part_0157 q19x5f2_part_0158)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0160 : Tree := (.leaf [o19x2711, o19x4318, o19x3008])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0161 : Tree := (.leaf [o19x2711,o19x4318,o19x4507])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0162 : Tree := (.leaf [o19x2711,o19x2954,o19x2816])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0163 : Tree := (.leaf [o19x2954,o19x2794,o19x4318,o19x4319])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0164 : Tree := (.split [o19x4332, o19x2622, o19x3170,
    o19x4554, o19x2982, o19x3072, o19x2751, o19x3010,
   o19x3017] q19x5f2_part_0160 q19x5f2_part_0161 q19x5f2_part_0162 q19x5f2_part_0163)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0165 : Tree := (.leaf [o19x4332])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0166 : Tree := (.leaf [o19x4554,o19x4507])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0167 : Tree := (.leaf [o19x2762,o19x4554])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0168 : Tree := (.leaf [o19x4332,o19x2762])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0169 : Tree := (.split [o19x4299, o19x2954, o19x2816,
    o19x3170, o19x2794, o19x3077, o19x2982, o19x2844] q19x5f2_part_0165 q19x5f2_part_0166
    q19x5f2_part_0167 q19x5f2_part_0168)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0170 : Tree := (.leaf [o19x2774])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0171 : Tree := (.leaf [o19x3017])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0172 : Tree := (.leaf [o19x2816,o19x2762,o19x4303])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0173 : Tree := (.leaf [o19x2762,o19x4303,o19x3017])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0174 : Tree := (.split [o19x4299, o19x2954, o19x4332,
    o19x2622, o19x2794, o19x4318, o19x4360, o19x4320,
   o19x3077] q19x5f2_part_0170 q19x5f2_part_0171 q19x5f2_part_0172 q19x5f2_part_0173)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0175 : Tree := (.split [o19x4314, o19x2859, o19x4481,
    o19x2729, o19x4316, o19x2712, o19x4302, o19x4505, o19x3255,
   o19x3162, o19x4282, o19x4482, o19x4551, o19x4513, o19x2718, o19x4321, o19x4322, o19x4367,
   o19x4491, o19x4325, o19x3164, o19x4496, o19x2725, o19x2992, o19x4552, o19x2736, o19x4501,
   o19x4502, o19x4508, o19x3016, o19x4312] q19x5f2_part_0159 q19x5f2_part_0164 q19x5f2_part_0169
    q19x5f2_part_0174)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0176 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0177 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0178 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0179 : Tree := (.leaf [o19x2859])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0180 : Tree := (.split [o19x2711, o19x4314, o19x2954,
    o19x2729, o19x4505, o19x3255, o19x2718, o19x4321, o19x3039,
   o19x4500, o19x4508] q19x5f2_part_0176 q19x5f2_part_0177 q19x5f2_part_0178 q19x5f2_part_0179)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0181 : Tree := (.leaf [o19x2954, o19x2729,
   o19x4321])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0182 : Tree := (.leaf [o19x4233])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0183 : Tree := (.leaf [o19x4314,o19x2729,o19x4321])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0184 : Tree := (.leaf [o19x4314,o19x2859,o19x2954])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0185 : Tree := (.split [o19x2711, o19x2697, o19x3032,
    o19x4505, o19x4449, o19x4394, o19x2979, o19x4485,
   o19x4528, o19x4497, o19x3039, o19x2737, o19x4518, o19x2998] q19x5f2_part_0181 q19x5f2_part_0182
    q19x5f2_part_0183 q19x5f2_part_0184)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0186 : Tree := (.leaf [o19x2711,o19x4314,o19x2859,o19x2954])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0187 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0188 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0189 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0190 : Tree := (.leaf [o19x4302])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0191 : Tree := (.split
    [o19x4314,o19x2859,o19x2954,o19x2729,o19x4551,o19x3077,o19x2844] q19x5f2_part_0187
    q19x5f2_part_0188 q19x5f2_part_0189 q19x5f2_part_0190)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0192 : Tree := (.split [o19x4299, o19x4331, o19x2816,
    o19x4481, o19x4316, o19x2712, o19x3162, o19x3170,
   o19x4282, o19x4482, o19x4554, o19x4445, o19x2716, o19x2908, o19x2981, o19x2982, o19x4367,
   o19x4477, o19x3053, o19x3059, o19x3107, o19x4491, o19x2986, o19x4492, o19x3057, o19x4494,
   o19x2964, o19x4312, o19x3085, o19x2708, o19x4510, o19x3055, o19x4288, o19x2813] q19x5f2_part_0180
    q19x5f2_part_0185 q19x5f2_part_0186 q19x5f2_part_0191)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0193 : Tree := (.leaf [o19x4554])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0194 : Tree := (.leaf [o19x4554])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0195 : Tree := (.leaf [o19x4554])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0196 : Tree := (.leaf [o19x2801])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0197 : Tree := (.split [o19x4481, o19x4316, o19x4302,
    o19x4304, o19x3164] q19x5f2_part_0193 q19x5f2_part_0194 q19x5f2_part_0195 q19x5f2_part_0196)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0198 : Tree := (.leaf
    [o19x4481,o19x2863,o19x4554,o19x4304,o19x4555,o19x3104])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0199 : Tree := (.leaf [o19x4481])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0200 : Tree := (.leaf [o19x4554,o19x3288])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0201 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0202 : Tree := (.leaf [o19x4305,o19x3288])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0203 : Tree := (.split [o19x4302, o19x2863, o19x4304,
    o19x3112, o19x2801, o19x3104, o19x3130, o19x4345] q19x5f2_part_0199 q19x5f2_part_0200
    q19x5f2_part_0201 q19x5f2_part_0202)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0204 : Tree := (.leaf [o19x4481])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0205 : Tree := (.leaf [o19x4481])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0206 : Tree := (.leaf [o19x4345])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0207 : Tree := (.leaf [o19x4320,o19x4345])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0208 : Tree := (.split [o19x4316, o19x4302, o19x2863,
    o19x4304, o19x4305, o19x4325, o19x2801, o19x3164,
   o19x3288] q19x5f2_part_0204 q19x5f2_part_0205 q19x5f2_part_0206 q19x5f2_part_0207)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0209 : Tree := (.split [o19x4314, o19x2859, o19x4299,
    o19x2954, o19x4331, o19x2816, o19x2729, o19x2762,
   o19x2792, o19x2794, o19x4303, o19x4358, o19x3077, o19x2982, o19x3316, o19x2829, o19x2840,
   o19x2844, o19x4357, o19x4309] q19x5f2_part_0197 q19x5f2_part_0198 q19x5f2_part_0203
    q19x5f2_part_0208)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0210 : Tree := (.leaf [o19x4332, o19x4481, o19x4360,
    o19x4320, o19x2718, o19x3253])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0211 : Tree := (.leaf [o19x4332,o19x4360])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0212 : Tree := (.leaf [o19x4551])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0213 : Tree := (.leaf [o19x2801])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0214 : Tree := (.leaf [o19x4360])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0215 : Tree := (.split [o19x4331,o19x4481,o19x2840]
    q19x5f2_part_0211 q19x5f2_part_0212 q19x5f2_part_0213 q19x5f2_part_0214)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0216 : Tree := (.leaf [o19x4481])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0217 : Tree := (.leaf [o19x4481])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0218 : Tree := (.leaf [o19x4315,o19x2863])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0219 : Tree := (.leaf [o19x4315,o19x4328])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0220 : Tree := (.split
    [o19x4331,o19x3316,o19x2829,o19x2840,o19x2801] q19x5f2_part_0216 q19x5f2_part_0217
    q19x5f2_part_0218 q19x5f2_part_0219)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0221 : Tree := (.leaf
    [o19x4331,o19x4315,o19x4360,o19x2840,o19x4328])
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0222 : Tree := (.split [o19x4314, o19x2859, o19x4299,
    o19x2954, o19x2816, o19x2729, o19x2762, o19x4316,
   o19x4302, o19x4505, o19x2794, o19x4303, o19x4304, o19x3077, o19x4321, o19x4322, o19x3242,
   o19x4305, o19x3313, o19x4325, o19x3164, o19x4556, o19x2844, o19x4312, o19x2996, o19x4313]
    q19x5f2_part_0210 q19x5f2_part_0215 q19x5f2_part_0220 q19x5f2_part_0221)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0223 : Tree := (.split [o19x2739, o19x3073, o19x2791,
    o19x4432, o19x4459, o19x4356, o19x4438, o19x3004,
   o19x2980, o19x3005, o19x2827, o19x2870, o19x4352, o19x4534, o19x3052, o19x3062, o19x4489,
   o19x3156, o19x4323, o19x4359, o19x4324, o19x3009, o19x2988, o19x4340, o19x3158, o19x4548,
   o19x3046, o19x4549, o19x4550, o19x2760, o19x2811, o19x4443, o19x3071, o19x4428] q19x5f2_part_0175
    q19x5f2_part_0192 q19x5f2_part_0209 q19x5f2_part_0222)
/-- Generated certificate helper. -/
noncomputable def q19x5f2_part_0224 : Tree := (.split [] q19x5f2_part_0044 q19x5f2_part_0073
    q19x5f2_part_0154 q19x5f2_part_0223)

/-- Generated certificate tree. -/
noncomputable def q19x5f2 : Tree := q19x5f2_part_0224
theorem okq19x5f2 : (covered 19 dirs19 (2, 5, 5) (0, 1, 0) (1, 0, 1) q19x5f2 |||
  (sunMask% [
      "44z11/4z14/4z22/4z11/4z90/2z38/1z24/4z41/8z32/1111000000880004040002200000008z",
      "17/640000010001008z35/1z10/6z92/102z12/8z34/8z20/88z10/1z35/8220000000001004z1",
      "1/1z13/2000004004z22/2z24/11z11/1z699/44z11/4z34/1z144/8z66/2z91/1z47/402z44/1",
      "1000000008z91/2z38/9z18/1z77/4z19/2000000118z10/1z12/2z281/1z404/c400000022000",
      "4z176/20000000120000001z87/148z17/9z37/1100000000840000001000000000822100002b1",
      "0802100008420000802100000004z103/1z64/1z18/4z58/102008z15/4z16/40000000011z11/",
      "1z291/100400000002z391/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
