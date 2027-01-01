/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x2f3` for the tripleq29x2face3 case. -/
noncomputable def q29x2f3_part_0000 : Tree := (.leaf [o29x2553, o29x2817, o29x2511,
    o29x2453, o29x2972])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0001 : Tree := (.leaf [o29x2553,
   o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0002 : Tree := (.leaf [o29x2553,o29x2752])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0003 : Tree := (.leaf [o29x2553,o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0004 : Tree := (.leaf [o29x2553,o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0005 : Tree := (.split [o29x2817, o29x2511, o29x2837,
    o29x2651, o29x2636, o29x2834, o29x2643, o29x2517,
   o29x2870, o29x2562, o29x2595, o29x2656, o29x2760, o29x2697, o29x2903, o29x2464, o29x3543,
   o29x2698, o29x2526, o29x2700, o29x2469, o29x3242, o29x2754, o29x2662, o29x2779, o29x2599,
   o29x3544, o29x3545, o29x2873, o29x2494, o29x2678, o29x2729, o29x2942] q29x2f3_part_0001
    q29x2f3_part_0002 q29x2f3_part_0003 q29x2f3_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0006 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0007 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0008 : Tree := (.leaf [o29x3400,o29x3179,o29x2773])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0009 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0010 : Tree := (.split [o29x3177, o29x2453, o29x2651,
    o29x3550, o29x3376,
   o29x2753, o29x2526, o29x3551, o29x2873] q29x2f3_part_0006 q29x2f3_part_0007 q29x2f3_part_0008
    q29x2f3_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0011 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0012 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0013 : Tree := (.leaf [o29x3400,o29x3376])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0014 : Tree := (.leaf [o29x3400,o29x3376])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0015 : Tree := (.split [o29x2651, o29x3179, o29x2636,
    o29x2752, o29x2770, o29x2773, o29x2753, o29x2467,
   o29x2526, o29x2626, o29x2479, o29x2873, o29x3552] q29x2f3_part_0011 q29x2f3_part_0012
    q29x2f3_part_0013 q29x2f3_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0016 : Tree := (.leaf [o29x3234, o29x2698, o29x2873])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0017 : Tree := (.leaf
    [o29x2636,o29x3234,o29x2698,o29x3554,o29x2784,o29x2873])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0018 : Tree := (.leaf [o29x3074,o29x2698,o29x3554,o29x3555])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0019 : Tree := (.leaf [o29x3234,o29x3059,o29x3556])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0020 : Tree := (.split [o29x3177, o29x3400, o29x3179,
    o29x2809, o29x3376, o29x2773, o29x3053, o29x2659,
   o29x3551, o29x3553, o29x2756, o29x3552] q29x2f3_part_0016 q29x2f3_part_0017 q29x2f3_part_0018
    q29x2f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0021 : Tree := (.leaf [o29x3453,
   o29x2972])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0022 : Tree := (.leaf [o29x2651,o29x2873])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0023 : Tree := (.leaf [o29x3133])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0024 : Tree := (.leaf [o29x3133,o29x2651])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0025 : Tree := (.split [o29x3177, o29x3400, o29x3179,
    o29x2517, o29x3263, o29x2772, o29x3376, o29x2773,
   o29x3053, o29x3234, o29x3551, o29x3553, o29x3059, o29x3552, o29x3557] q29x2f3_part_0021
    q29x2f3_part_0022 q29x2f3_part_0023 q29x2f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0026 : Tree := (.split [o29x2817, o29x3398, o29x2837,
    o29x2834, o29x2554, o29x2643, o29x3109, o29x2562,
   o29x2595, o29x2760, o29x2697, o29x3543, o29x2838, o29x2944, o29x3546, o29x3242, o29x2754,
   o29x3547, o29x2662, o29x2831, o29x2779, o29x3548, o29x2569, o29x3354, o29x2604, o29x3549,
   o29x2823, o29x2729, o29x3301] q29x2f3_part_0010 q29x2f3_part_0015 q29x2f3_part_0020
    q29x2f3_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0027 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0028 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0029 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0030 : Tree := (.leaf [o29x2981])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0031 : Tree := (.split [o29x2553, o29x2834, o29x2762,
    o29x2594, o29x3263, o29x2721,
   o29x2461] q29x2f3_part_0027 q29x2f3_part_0028 q29x2f3_part_0029 q29x2f3_part_0030)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0032 : Tree := (.leaf [o29x2553,o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0033 : Tree := (.leaf [o29x2817,o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0034 : Tree := (.leaf [o29x2721, o29x2461,
   o29x2943])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0035 : Tree := (.leaf [o29x3133,o29x2760,o29x2943])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0036 : Tree := (.leaf [o29x3133,o29x2760,o29x3225])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0037 : Tree := (.leaf [o29x3133,o29x3072,o29x3129,o29x3225])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0038 : Tree := (.split [o29x2453, o29x2981, o29x2594,
    o29x3263, o29x3565, o29x2466] q29x2f3_part_0034 q29x2f3_part_0035 q29x2f3_part_0036
    q29x2f3_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0039 : Tree := (.split [o29x3177, o29x3453, o29x3265,
    o29x2972, o29x3452, o29x2643, o29x2517, o29x2595,
   o29x2946, o29x3550, o29x3105, o29x3558, o29x3210, o29x2753, o29x3234, o29x2565, o29x3551,
   o29x2971, o29x3059, o29x3547, o29x3548, o29x3559, o29x3560, o29x3226, o29x3561, o29x3562,
   o29x3563, o29x3564] q29x2f3_part_0031 q29x2f3_part_0032 q29x2f3_part_0033 q29x2f3_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0040 : Tree := (.split [o29x2767, o29x2650, o29x2973,
    o29x2947, o29x2742, o29x3266, o29x2596,
    o29x2822, o29x3233, o29x2547, o29x3525, o29x3241, o29x2658, o29x3526, o29x3246, o29x3418,
    o29x3269, o29x3527, o29x2806, o29x2736, o29x3528, o29x3529, o29x3530, o29x3531, o29x2703,
    o29x2778, o29x2737, o29x3257, o29x2573, o29x3532, o29x3533, o29x2601, o29x3281, o29x3534,
    o29x3535, o29x2578, o29x3536, o29x3537, o29x3538, o29x3539, o29x3540, o29x2961, o29x3394,
    o29x3541, o29x2965, o29x3542] q29x2f3_part_0000 q29x2f3_part_0005 q29x2f3_part_0026
    q29x2f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0041 : Tree := (.leaf [o29x2677])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0042 : Tree := (.leaf [o29x2677])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0045 : Tree := (.split [o29x2511, o29x2651,
   o29x2559, o29x2595, o29x2464, o29x2599, o29x2668, o29x2690] q29x2f3_part_0041 q29x2f3_part_0042
    q29x2f3_part_0043 q29x2f3_part_0044)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0046 : Tree := (.leaf [o29x2464])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0047 : Tree := (.leaf [o29x2717])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0048 : Tree := (.leaf [o29x3292])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0049 : Tree := (.leaf [o29x3183])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0050 : Tree := (.split
    [o29x2511,o29x2651,o29x2559,o29x2598,o29x2668,o29x2785,o29x2690] q29x2f3_part_0046
    q29x2f3_part_0047 q29x2f3_part_0048 q29x2f3_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0051 : Tree := (.leaf [o29x2511, o29x2651, o29x2690])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0052 : Tree := (.leaf [o29x2511,o29x2651,o29x3292,o29x2690])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0053 : Tree := (.leaf
    [o29x3298,o29x3292,o29x2821,o29x2690,o29x2793])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0054 : Tree := (.leaf [o29x2511,o29x2651])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0055 : Tree := (.split [o29x2559, o29x2809, o29x2947,
    o29x3183, o29x2664, o29x2665, o29x2668, o29x2785] q29x2f3_part_0051 q29x2f3_part_0052
    q29x2f3_part_0053 q29x2f3_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0056 : Tree := (.leaf [o29x2973,o29x2599,o29x2668])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0057 : Tree := (.leaf [o29x2668,o29x2690])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0058 : Tree := (.leaf [o29x2668,o29x2785])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0059 : Tree := (.leaf [o29x2973,o29x3234,o29x2668])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0060 : Tree := (.split
    [o29x2511,o29x2651,o29x2595,o29x3183,o29x2469] q29x2f3_part_0056 q29x2f3_part_0057
    q29x2f3_part_0058 q29x2f3_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0061 : Tree := (.split [o29x2732, o29x2650, o29x2768,
    o29x2834, o29x2562, o29x2654, o29x2656, o29x2822, o29x2697,
   o29x3525, o29x2734, o29x2465, o29x2467, o29x2838, o29x2736, o29x2526, o29x2700, o29x2776,
   o29x3242, o29x2626, o29x3577, o29x3478, o29x2663, o29x2737, o29x2779, o29x2478, o29x3255,
   o29x2479, o29x2859, o29x3532, o29x2810, o29x2601, o29x3578, o29x2910, o29x2912, o29x3579,
   o29x2607, o29x2873, o29x2590, o29x2678, o29x2748, o29x2961] q29x2f3_part_0045 q29x2f3_part_0050
    q29x2f3_part_0055 q29x2f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0062 : Tree := (.leaf [o29x2511, o29x2822])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0063 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0065 : Tree := (.leaf [o29x2511,o29x2822])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0066 : Tree := (.split [o29x2651, o29x2559,
   o29x2834, o29x2598, o29x2690] q29x2f3_part_0062 q29x2f3_part_0063 q29x2f3_part_0064
    q29x2f3_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0067 : Tree := (.leaf [o29x2651])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0069 : Tree := (.leaf [o29x2819,o29x3197])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0070 : Tree := (.leaf [o29x3197])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0071 : Tree := (.split
    [o29x2805,o29x2559,o29x2769,o29x2456,o29x2598,o29x2808] q29x2f3_part_0067 q29x2f3_part_0068
    q29x2f3_part_0069 q29x2f3_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0076 : Tree := (.split
    [o29x2805,o29x3325,o29x3241,o29x2808,o29x2819,o29x2815,o29x3197,o29x3283] q29x2f3_part_0072
    q29x2f3_part_0073 q29x2f3_part_0074 q29x2f3_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0077 : Tree := (.leaf [o29x2822,
   o29x2851])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0078 : Tree := (.leaf [o29x2851,o29x3124])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0079 : Tree := (.leaf [o29x2808,o29x2851])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0080 : Tree := (.leaf [o29x2822,o29x3124])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0081 : Tree := (.split [o29x2559, o29x3179, o29x2834,
    o29x3183, o29x3197, o29x2821, o29x3283] q29x2f3_part_0077 q29x2f3_part_0078 q29x2f3_part_0079
    q29x2f3_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0082 : Tree := (.split [o29x2767, o29x2650, o29x2768,
    o29x2809, o29x2654, o29x2770, o29x3298, o29x2656,
   o29x3292, o29x2773, o29x2697, o29x3245, o29x2734, o29x3404, o29x2700, o29x2776, o29x2587,
   o29x2606, o29x2800, o29x2626, o29x3577, o29x2744, o29x3478, o29x2664, o29x2737, o29x2779,
   o29x2780, o29x2479, o29x2665, o29x2909, o29x2666, o29x2668, o29x2810, o29x2601, o29x2910,
   o29x2781, o29x2912, o29x2607, o29x2783, o29x2784, o29x2785, o29x2873, o29x2578, o29x2939,
   o29x2717, o29x2793, o29x2748, o29x2505, o29x2794, o29x2797] q29x2f3_part_0066 q29x2f3_part_0071
    q29x2f3_part_0076 q29x2f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0083 : Tree := (.leaf [o29x2559, o29x2822, o29x3246])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0084 : Tree := (.leaf [o29x2559,o29x3295,o29x2808,o29x2815])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0085 : Tree := (.leaf [o29x3325,o29x3295,o29x2808,o29x2815])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0086 : Tree := (.leaf [o29x2822,o29x3246,o29x2819])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0087 : Tree := (.split [o29x3179,
   o29x2947, o29x3186, o29x2700, o29x2626, o29x2744, o29x2779, o29x2909, o29x2601, o29x2912,
   o29x2607] q29x2f3_part_0083 q29x2f3_part_0084 q29x2f3_part_0085 q29x2f3_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0088 : Tree := (.leaf [o29x2947])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0089 : Tree := (.leaf [o29x2664])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0090 : Tree := (.leaf [o29x2947])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0091 : Tree := (.leaf [o29x2947])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0092 : Tree := (.split [o29x3136, o29x3266, o29x3325,
    o29x3295, o29x2700, o29x2808, o29x2744, o29x2819,
   o29x2779, o29x2815, o29x2601] q29x2f3_part_0088 q29x2f3_part_0089 q29x2f3_part_0090
    q29x2f3_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0093 : Tree := (.leaf [o29x2779, o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0094 : Tree := (.leaf [o29x2880])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0095 : Tree := (.leaf [o29x3083])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0096 : Tree := (.leaf [o29x3083])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0097 : Tree := (.split [o29x3136, o29x2947, o29x3266,
    o29x3325, o29x2700, o29x2891, o29x3474, o29x2744,
   o29x3137, o29x2819, o29x2815] q29x2f3_part_0093 q29x2f3_part_0094 q29x2f3_part_0095
    q29x2f3_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0098 : Tree := (.leaf [o29x2700, o29x2601, o29x2607])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0099 : Tree := (.leaf [o29x2700,o29x2601,o29x2607])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0100 : Tree := (.leaf [o29x2700,o29x2891])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0101 : Tree := (.leaf [o29x2891,o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0102 : Tree := (.split [o29x3179, o29x3136, o29x2947,
    o29x3266, o29x3246, o29x2819, o29x2779, o29x2909,
   o29x2815, o29x3275, o29x3581] q29x2f3_part_0098 q29x2f3_part_0099 q29x2f3_part_0100
    q29x2f3_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0103 : Tree := (.split [o29x2805, o29x2767, o29x2768,
    o29x2809, o29x2770, o29x3298, o29x3292, o29x2775,
   o29x3241, o29x3245, o29x3580, o29x3404, o29x2814, o29x2776, o29x3242, o29x3118, o29x2587,
   o29x2800, o29x2828, o29x3577, o29x3406, o29x3478, o29x3272, o29x2780, o29x2665, o29x2668,
   o29x2910, o29x2781, o29x3197, o29x3283, o29x3124, o29x2797, o29x2813] q29x2f3_part_0087
    q29x2f3_part_0092 q29x2f3_part_0097 q29x2f3_part_0102)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0104 : Tree := (.leaf [o29x2511, o29x2651, o29x3234,
    o29x3582, o29x2700, o29x2469, o29x3583])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0105 : Tree := (.leaf
    [o29x2511,o29x3582,o29x2700,o29x2469,o29x2665])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0106 : Tree := (.leaf [o29x3582,o29x2700,o29x3354])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0107 : Tree := (.leaf [o29x3398,o29x3354])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0108 : Tree := (.split [o29x2650, o29x2768, o29x2973,
    o29x2636, o29x3109, o29x2595,
   o29x3266, o29x2465, o29x2526, o29x2626, o29x3478, o29x2479, o29x2873, o29x3549] q29x2f3_part_0104
    q29x2f3_part_0105 q29x2f3_part_0106 q29x2f3_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0109 : Tree := (.leaf [o29x2650, o29x3584, o29x2965])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0110 : Tree := (.leaf [o29x2650,o29x3292,o29x3124,o29x2797])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0111 : Tree := (.leaf
    [o29x3292,o29x3585,o29x2483,o29x3124,o29x2797])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0112 : Tree := (.leaf [o29x2650,o29x3109,o29x3354,o29x3584])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0113 : Tree := (.split [o29x2768, o29x2654, o29x3298,
    o29x2465, o29x2526, o29x3582, o29x2700, o29x2587,
   o29x2800, o29x2626, o29x3478, o29x2479, o29x2665, o29x2969, o29x2910, o29x2912, o29x3197,
   o29x2785, o29x2873, o29x2716, o29x2748] q29x2f3_part_0109 q29x2f3_part_0110 q29x2f3_part_0111
    q29x2f3_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0114 : Tree := (.leaf [o29x2650, o29x3588])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0115 : Tree := (.leaf
    [o29x2805,o29x2800,o29x2665,o29x3589,o29x2797])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0116 : Tree := (.leaf
    [o29x2805,o29x3053,o29x2800,o29x3590,o29x2665,o29x3102,o29x2797])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0117 : Tree := (.leaf
    [o29x2769,o29x3074,o29x3053,o29x3590,o29x3591,o29x3278,o29x3102])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0118 : Tree := (.split [o29x2768, o29x3109, o29x3136,
    o29x3266, o29x2775, o29x3554, o29x3118, o29x2587,
   o29x3478, o29x3272, o29x2479, o29x3586, o29x3354, o29x3275, o29x3197, o29x2785, o29x3549,
   o29x2716, o29x3584, o29x3124, o29x3587] q29x2f3_part_0114 q29x2f3_part_0115 q29x2f3_part_0116
    q29x2f3_part_0117)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0119 : Tree := (.leaf [o29x3400, o29x3398, o29x3588,
    o29x2873])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0120 : Tree := (.leaf
    [o29x2768,o29x2636,o29x2595,o29x3478,o29x3588,o29x3197,o29x2494])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0121 : Tree := (.leaf
    [o29x3592,o29x3074,o29x2776,o29x3197,o29x3593,o29x3124,o29x3587])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0122 : Tree := (.leaf [o29x3177,o29x3400,o29x3074,o29x3551])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0123 : Tree := (.split [o29x2650, o29x2973, o29x3109,
    o29x3136, o29x3266, o29x3053, o29x3554, o29x3121,
   o29x2737, o29x2479, o29x3354, o29x3549, o29x3090, o29x3402, o29x3584, o29x3041, o29x3301]
    q29x2f3_part_0119 q29x2f3_part_0120 q29x2f3_part_0121 q29x2f3_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0124 : Tree := (.split [o29x2767, o29x3179, o29x2834,
    o29x2809, o29x2947, o29x2770, o29x2822, o29x3183,
   o29x2773, o29x2697, o29x3525, o29x3245, o29x3580, o29x3246, o29x2838, o29x3186, o29x2944,
   o29x3242, o29x3119, o29x3577, o29x2779, o29x2948, o29x2909, o29x2668, o29x2601, o29x2607,
   o29x2784, o29x3555] q29x2f3_part_0108 q29x2f3_part_0113 q29x2f3_part_0118 q29x2f3_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0125 : Tree := (.split [o29x2817, o29x2837, o29x3253,
    o29x2752, o29x2593, o29x2742, o29x2763, o29x2771,
   o29x2760, o29x2954, o29x3543, o29x3526, o29x2753, o29x2659, o29x2698, o29x2806, o29x2566,
   o29x2799, o29x2660, o29x2754, o29x2548, o29x3566, o29x3567, o29x2777, o29x2662, o29x2831,
   o29x2569, o29x3568, o29x2801, o29x3569, o29x2842, o29x2487, o29x3570, o29x3243, o29x3571,
   o29x2604, o29x3572, o29x2755, o29x3256, o29x3282, o29x3415, o29x2756, o29x3545, o29x3552,
   o29x3573, o29x3574, o29x2804, o29x3575, o29x2823, o29x2718, o29x3576, o29x2729] q29x2f3_part_0061
    q29x2f3_part_0082 q29x2f3_part_0103 q29x2f3_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0126 : Tree := (.leaf [o29x3177, o29x3133, o29x2650,
    o29x2742, o29x2771, o29x2779])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0127 : Tree := (.leaf
    [o29x2650,o29x2769,o29x2742,o29x2771,o29x3287,o29x2779,o29x3603,o29x3278,o29x3587])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0128 : Tree := (.leaf
    [o29x3133,o29x3604,o29x2769,o29x3589,o29x3278,o29x3587])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0129 : Tree := (.leaf
    [o29x3177,o29x3133,o29x2650,o29x2769,o29x2946])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0130 : Tree := (.split [o29x3400, o29x2697, o29x3543,
    o29x2698, o29x3126,
   o29x3553, o29x2548, o29x2569, o29x3601, o29x3090, o29x3124, o29x3602, o29x3349] q29x2f3_part_0126
    q29x2f3_part_0127 q29x2f3_part_0128 q29x2f3_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0131 : Tree := (.leaf [o29x2768, o29x2742, o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0132 : Tree := (.leaf [o29x2805,o29x2768,o29x2742,o29x2797])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0133 : Tree := (.leaf [o29x2805,o29x3133,o29x3308])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0134 : Tree := (.leaf [o29x2805,o29x3133,o29x3308])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0135 : Tree := (.split [o29x2769, o29x2771, o29x3287,
    o29x2697, o29x3543, o29x2698, o29x3118, o29x2548,
   o29x3590, o29x2569, o29x3348, o29x3605, o29x2604, o29x3589, o29x2756, o29x3603, o29x3593,
   o29x2718, o29x3278, o29x3587] q29x2f3_part_0131 q29x2f3_part_0132 q29x2f3_part_0133
    q29x2f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0136 : Tree := (.leaf [o29x3281, o29x3587])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0137 : Tree := (.leaf [o29x2771])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0138 : Tree := (.leaf [o29x2825])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0139 : Tree := (.leaf [o29x3281,o29x3606,o29x3303])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0140 : Tree := (.split [o29x2805, o29x3133, o29x2769,
    o29x3117, o29x3308, o29x3126, o29x3118, o29x3589,
   o29x3230] q29x2f3_part_0136 q29x2f3_part_0137 q29x2f3_part_0138 q29x2f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0141 : Tree := (.leaf [o29x3177, o29x2946, o29x3606])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0142 : Tree := (.leaf [o29x3177,o29x3308,o29x3589])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0143 : Tree := (.leaf [o29x3177,o29x3180,o29x3606])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0144 : Tree := (.leaf [o29x3177,o29x3180,o29x3606,o29x3205])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0145 : Tree := (.split [o29x3133, o29x3604, o29x2769,
    o29x3405, o29x3553, o29x3281, o29x3601, o29x3018,
   o29x3230, o29x3278, o29x3602, o29x3349] q29x2f3_part_0141 q29x2f3_part_0142 q29x2f3_part_0143
    q29x2f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0146 : Tree := (.split [o29x2837, o29x2973, o29x2752,
    o29x2593, o29x3109, o29x3592,
   o29x3267, o29x3074, o29x2760, o29x2822, o29x3525, o29x3580, o29x3053, o29x3246, o29x2659,
   o29x2838, o29x2944, o29x3356, o29x3082, o29x3577, o29x3121, o29x3086, o29x2662, o29x2778,
   o29x2933, o29x2801, o29x2667, o29x3354, o29x3008, o29x3552, o29x3599, o29x3574, o29x3600,
   o29x3584, o29x3102, o29x3041] q29x2f3_part_0130 q29x2f3_part_0135 q29x2f3_part_0140
    q29x2f3_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0147 : Tree := (.leaf [o29x3109, o29x2742, o29x3525,
    o29x3308, o29x3082, o29x3008])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0148 : Tree := (.leaf [o29x2742])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0149 : Tree := (.leaf
    [o29x3592,o29x3308,o29x3053,o29x3008,o29x3230])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0150 : Tree := (.leaf
    [o29x2973,o29x3109,o29x3592,o29x3308,o29x3053,o29x3008])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0151 : Tree := (.split [o29x2768, o29x2593, o29x2697,
    o29x3246, o29x2838, o29x3083, o29x3121, o29x2900,
   o29x3100, o29x3102] q29x2f3_part_0147 q29x2f3_part_0148 q29x2f3_part_0149 q29x2f3_part_0150)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0152 : Tree := (.leaf [o29x2742, o29x3246, o29x2900,
    o29x2744])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0153 : Tree := (.leaf [o29x2742,o29x3325])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0154 : Tree := (.leaf
    [o29x3082,o29x3474,o29x2900,o29x2744,o29x3230])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0155 : Tree := (.leaf [o29x3592,o29x3246,o29x2900,o29x3230])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0156 : Tree := (.split [o29x2768, o29x2593, o29x3067,
    o29x2587, o29x3083, o29x3607, o29x2801, o29x2815,
   o29x3608] q29x2f3_part_0152 q29x2f3_part_0153 q29x2f3_part_0154 q29x2f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0157 : Tree := (.leaf [o29x2593, o29x3592, o29x2801,
    o29x3008])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0158 : Tree := (.leaf [o29x3592,o29x2587,o29x2801])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0159 : Tree := (.leaf [o29x3133,o29x2704,o29x3609])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0160 : Tree := (.leaf [o29x3133,o29x3109,o29x3592])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0161 : Tree := (.split [o29x2768, o29x3308, o29x3053,
    o29x3246, o29x2598, o29x3082, o29x2900, o29x3607,
   o29x3273, o29x3230] q29x2f3_part_0157 q29x2f3_part_0158 q29x2f3_part_0159 q29x2f3_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0162 : Tree := (.leaf [o29x2593])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0163 : Tree := (.leaf [o29x2593])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0165 : Tree := (.leaf [o29x2593])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0166 : Tree := (.split
    [o29x3133,o29x3109,o29x3592,o29x3308,o29x3053,o29x3082,o29x3230] q29x2f3_part_0162
    q29x2f3_part_0163 q29x2f3_part_0164 q29x2f3_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0167 : Tree := (.split [o29x2805, o29x2837, o29x2752,
    o29x2769, o29x2763, o29x2825, o29x3267, o29x3287,
   o29x2760, o29x2775, o29x3580, o29x3543, o29x2659, o29x2698, o29x3118, o29x2891, o29x2800,
   o29x2828, o29x3567, o29x3531, o29x3590, o29x2662, o29x2778, o29x2819, o29x3605, o29x3572,
   o29x3256, o29x2756, o29x3552, o29x3603, o29x3593, o29x3283, o29x3278, o29x2797, o29x2813]
    q29x2f3_part_0151 q29x2f3_part_0156 q29x2f3_part_0161 q29x2f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0171 : Tree := (.leaf [o29x3217])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0172 : Tree := (.split [o29x2973, o29x3592, o29x2659]
    q29x2f3_part_0168 q29x2f3_part_0169 q29x2f3_part_0170 q29x2f3_part_0171)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0173 : Tree := (.leaf [o29x3592])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0176 : Tree := (.leaf [o29x3592])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0177 : Tree := (.split [o29x2659,o29x2698] q29x2f3_part_0173
    q29x2f3_part_0174 q29x2f3_part_0175 q29x2f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0178 : Tree := (.leaf [o29x3592])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0181 : Tree := (.leaf [o29x3592,o29x3217])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0182 : Tree := (.split [o29x2991,o29x2659] q29x2f3_part_0178
    q29x2f3_part_0179 q29x2f3_part_0180 q29x2f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0183 : Tree := (.leaf [o29x2981,o29x2973,o29x3257,o29x3217])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0184 : Tree := (.split [o29x2805, o29x3133, o29x2837,
    o29x2769, o29x3180, o29x3284, o29x2825, o29x3267,
   o29x3287, o29x3117, o29x3053, o29x3126, o29x3118, o29x2891, o29x2894, o29x3082, o29x2662,
   o29x2819, o29x3610, o29x3310, o29x3273, o29x3281, o29x3230, o29x3306, o29x3283, o29x3278,
   o29x2813] q29x2f3_part_0172 q29x2f3_part_0177 q29x2f3_part_0182 q29x2f3_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0185 : Tree := (.leaf [o29x2837, o29x2659])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0186 : Tree := (.leaf [o29x2805,o29x2659])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0187 : Tree := (.leaf [o29x2805])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0188 : Tree := (.leaf [o29x2805])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0189 : Tree := (.split [o29x3177, o29x2593,
   o29x3376, o29x3580, o29x3606, o29x3612] q29x2f3_part_0185 q29x2f3_part_0186 q29x2f3_part_0187
    q29x2f3_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0190 : Tree := (.leaf [o29x2593, o29x3606])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0191 : Tree := (.leaf [o29x2593,o29x3589])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0192 : Tree := (.leaf [o29x2894,o29x3606])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0193 : Tree := (.leaf [o29x3606])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0194 : Tree := (.split [o29x2805, o29x2837, o29x2769,
    o29x3580, o29x2659, o29x3196, o29x3599, o29x3303,
   o29x2813] q29x2f3_part_0190 q29x2f3_part_0191 q29x2f3_part_0192 q29x2f3_part_0193)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0195 : Tree := (.leaf [o29x2813])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0196 : Tree := (.leaf [o29x2894,o29x2813])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0197 : Tree := (.leaf [o29x2894,o29x2813])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0198 : Tree := (.leaf [o29x3193])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0199 : Tree := (.split [o29x2805, o29x2837, o29x2769,
    o29x3196, o29x3606, o29x3244, o29x3306, o29x3303] q29x2f3_part_0195 q29x2f3_part_0196
    q29x2f3_part_0197 q29x2f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0201 : Tree := (.leaf [o29x3580])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0202 : Tree := (.leaf [o29x3306])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0204 : Tree := (.split
    [o29x2805,o29x3177,o29x3375,o29x3606,o29x3244] q29x2f3_part_0200 q29x2f3_part_0201
    q29x2f3_part_0202 q29x2f3_part_0203)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0205 : Tree := (.split [o29x3133, o29x3604, o29x2981,
    o29x2973, o29x2752, o29x3109, o29x3073, o29x3180,
   o29x3262, o29x3611, o29x3267, o29x3050, o29x3287, o29x3074, o29x3115, o29x3117, o29x3053,
   o29x3405, o29x3356, o29x3553, o29x3082, o29x2662, o29x2807, o29x3257, o29x3217, o29x3281,
   o29x3090, o29x3411, o29x3413, o29x3123, o29x3278, o29x3205] q29x2f3_part_0189 q29x2f3_part_0194
    q29x2f3_part_0199 q29x2f3_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0206 : Tree := (.split [o29x2817, o29x2732, o29x3179,
    o29x2834, o29x2809, o29x3136, o29x2947, o29x2758,
   o29x2770, o29x3266, o29x2773, o29x3268, o29x3245, o29x3526, o29x3269, o29x3270, o29x3554,
   o29x3529, o29x2623, o29x3585, o29x3242, o29x3188, o29x2831, o29x3272, o29x3586, o29x3215,
   o29x2955, o29x2672, o29x3275, o29x3594, o29x3282, o29x3595, o29x3197, o29x3108, o29x3414,
   o29x2785, o29x3549, o29x3163, o29x3555, o29x2804, o29x3596, o29x3576, o29x3597, o29x3598,
   o29x3279, o29x3280] q29x2f3_part_0146 q29x2f3_part_0167 q29x2f3_part_0184 q29x2f3_part_0205)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0207 : Tree := (.leaf [o29x2979, o29x2650, o29x2837,
    o29x3072, o29x3129, o29x2753])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0209 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0210 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0211 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0212 : Tree := (.split
    [o29x2650,o29x2837,o29x3452,o29x2760,o29x2753] q29x2f3_part_0208 q29x2f3_part_0209
    q29x2f3_part_0210 q29x2f3_part_0211)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0213 : Tree := (.leaf [o29x2979, o29x2650])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0214 : Tree := (.leaf [o29x2650,o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0215 : Tree := (.leaf [o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0216 : Tree := (.leaf [o29x2979,o29x3052])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0217 : Tree := (.split [o29x2817, o29x3179, o29x3072,
    o29x2984, o29x2658, o29x3142, o29x2807, o29x3411] q29x2f3_part_0213 q29x2f3_part_0214
    q29x2f3_part_0215 q29x2f3_part_0216)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0218 : Tree := (.leaf [o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0219 : Tree := (.leaf [o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0220 : Tree := (.leaf [o29x2658])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0221 : Tree := (.leaf [o29x3264])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0222 : Tree := (.split
    [o29x2817,o29x2979,o29x3072,o29x2984,o29x3052,o29x3547,o29x3142] q29x2f3_part_0218
    q29x2f3_part_0219 q29x2f3_part_0220 q29x2f3_part_0221)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0223 : Tree := (.split [o29x2767, o29x2980, o29x2973,
    o29x2554, o29x3109, o29x2585, o29x3262,
   o29x3266, o29x3298, o29x3051, o29x3105, o29x3117, o29x3174, o29x3418, o29x2838, o29x3528,
   o29x2528, o29x2703, o29x3616, o29x2933, o29x3281, o29x3617, o29x3618, o29x3535, o29x3559,
   o29x3619, o29x3620, o29x3225, o29x3226, o29x3539, o29x3301, o29x2965, o29x3542] q29x2f3_part_0207
    q29x2f3_part_0212 q29x2f3_part_0217 q29x2f3_part_0222)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0224 : Tree := (.leaf [o29x2980, o29x2643])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0225 : Tree := (.leaf [o29x2980])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0226 : Tree := (.leaf [o29x2980,o29x3616])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0227 : Tree := (.leaf [o29x2980,o29x3616])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0228 : Tree := (.split [o29x2650, o29x2585, o29x2770,
    o29x2760,
   o29x2658, o29x3234, o29x3547, o29x3535] q29x2f3_part_0224 q29x2f3_part_0225 q29x2f3_part_0226
    q29x2f3_part_0227)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0229 : Tree := (.leaf [o29x3543, o29x3234])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0230 : Tree := (.leaf [o29x3543,o29x2698])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0231 : Tree := (.leaf [o29x2980,o29x3262])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0232 : Tree := (.leaf [o29x2980,o29x3234])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0233 : Tree := (.split [o29x2650, o29x2770, o29x2760,
    o29x2697, o29x2658, o29x3526, o29x3555, o29x3557] q29x2f3_part_0229 q29x2f3_part_0230
    q29x2f3_part_0231 q29x2f3_part_0232)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0234 : Tree := (.leaf [o29x2658,o29x3557])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0235 : Tree := (.leaf [o29x2659,o29x3594])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0236 : Tree := (.leaf [o29x2659,o29x3594,o29x3205])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0237 : Tree := (.leaf [o29x3205])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0238 : Tree := (.split
    [o29x2650,o29x2980,o29x3262,o29x2770,o29x3132] q29x2f3_part_0234 q29x2f3_part_0235
    q29x2f3_part_0236 q29x2f3_part_0237)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0239 : Tree := (.leaf [o29x2650, o29x2585, o29x2658,
    o29x3547])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0240 : Tree := (.leaf [o29x2650,o29x2585,o29x2658,o29x3547])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0241 : Tree := (.leaf [o29x2650,o29x2585,o29x3132])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0242 : Tree := (.leaf [o29x3173,o29x2658,o29x3617])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0243 : Tree := (.split [o29x2980, o29x3159, o29x3051,
    o29x3234, o29x2528, o29x3616, o29x3108, o29x3535,
   o29x3542] q29x2f3_part_0239 q29x2f3_part_0240 q29x2f3_part_0241 q29x2f3_part_0242)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0244 : Tree := (.split [o29x2817, o29x2767, o29x2837,
    o29x3179, o29x2554, o29x3109, o29x2947, o29x3266,
   o29x3074, o29x2773, o29x3246, o29x3418, o29x2838, o29x3528, o29x2623, o29x3356, o29x2807,
   o29x2933, o29x3275, o29x3103, o29x3621] q29x2f3_part_0228 q29x2f3_part_0233 q29x2f3_part_0238
    q29x2f3_part_0243)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0245 : Tree := (.leaf [o29x3173, o29x3535])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0246 : Tree := (.leaf [o29x3535])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0248 : Tree := (.leaf [o29x3173,o29x3535])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0249 : Tree := (.split [o29x3174, o29x2838, o29x3528,
    o29x3390, o29x3408] q29x2f3_part_0245 q29x2f3_part_0246 q29x2f3_part_0247 q29x2f3_part_0248)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0250 : Tree := (.leaf [o29x2838,o29x3408])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0251 : Tree := (.leaf [o29x2837,o29x2838,o29x3594])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0252 : Tree := (.leaf [o29x3117,o29x3594])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0253 : Tree := (.leaf [o29x3408])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0254 : Tree := (.split [o29x3604,o29x2773,o29x3414]
    q29x2f3_part_0250 q29x2f3_part_0251 q29x2f3_part_0252 q29x2f3_part_0253)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0255 : Tree := (.leaf [o29x3408])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0257 : Tree := (.leaf [o29x3408])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0258 : Tree := (.leaf [o29x3408])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0259 : Tree := (.split
    [o29x3604,o29x3180,o29x3117,o29x3414,o29x3125] q29x2f3_part_0255 q29x2f3_part_0256
    q29x2f3_part_0257 q29x2f3_part_0258)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0260 : Tree := (.leaf [o29x3173])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0261 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0262 : Tree := (.leaf [o29x3046])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0263 : Tree := (.leaf [o29x3046,o29x3173])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0264 : Tree := (.split
    [o29x3117,o29x3528,o29x3386,o29x3390,o29x3408] q29x2f3_part_0260 q29x2f3_part_0261
    q29x2f3_part_0262 q29x2f3_part_0263)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0265 : Tree := (.split [o29x2817, o29x2732, o29x2980,
    o29x3179, o29x2973, o29x3109, o29x3136, o29x2984,
   o29x3262, o29x3375, o29x3611, o29x3266, o29x3074, o29x3051, o29x3268, o29x3142, o29x2807,
   o29x3240, o29x3606, o29x3622, o29x3623, o29x3108, o29x3361, o29x3411, o29x3230, o29x3132,
   o29x3279, o29x3205] q29x2f3_part_0249 q29x2f3_part_0254 q29x2f3_part_0259 q29x2f3_part_0264)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0266 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0267 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0268 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0269 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0270 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0271 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0272 : Tree := (.leaf [o29x2553,o29x3109])
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0273 : Tree := (.split
    [o29x2520,o29x3076,o29x3220,o29x3624,o29x3204] q29x2f3_part_0269 q29x2f3_part_0270
    q29x2f3_part_0271 q29x2f3_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0274 : Tree := (.split [o29x2817, o29x2979, o29x2980,
    o29x2973, o29x3173, o29x2554, o29x3072, o29x3136,
   o29x2984, o29x3207, o29x3262, o29x3051, o29x3117, o29x3174, o29x3418, o29x3304, o29x3528,
   o29x2528, o29x3137, o29x3380, o29x3142, o29x2807, o29x3240, o29x3384, o29x3281, o29x3386,
   o29x3108, o29x3535, o29x3020, o29x3092, o29x3361, o29x3408, o29x3141, o29x3070, o29x3103]
    q29x2f3_part_0266 q29x2f3_part_0267 q29x2f3_part_0268 q29x2f3_part_0273)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0275 : Tree := (.split [o29x3177, o29x3133, o29x3265,
    o29x2981, o29x2752, o29x3284, o29x3263, o29x2946,
   o29x3114, o29x2772, o29x2822, o29x3376, o29x3183, o29x3558, o29x3210, o29x3233, o29x3053,
   o29x3404, o29x3405, o29x3186, o29x3551, o29x3530, o29x2944, o29x3585, o29x3553, o29x3406,
   o29x2777, o29x2737, o29x3218, o29x3396, o29x3579, o29x3612, o29x2785, o29x3549, o29x3388,
   o29x3198, o29x3285, o29x2738, o29x3560, o29x3613, o29x3614, o29x3615, o29x2823, o29x3172,
   o29x3410] q29x2f3_part_0223 q29x2f3_part_0244 q29x2f3_part_0265 q29x2f3_part_0274)
/-- Generated certificate helper. -/
noncomputable def q29x2f3_part_0276 : Tree := (.split [] q29x2f3_part_0040 q29x2f3_part_0125
    q29x2f3_part_0206 q29x2f3_part_0275)

/-- Generated certificate tree. -/
noncomputable def q29x2f3 : Tree := q29x2f3_part_0276
theorem okq29x2f3 : (covered 29 dirs29 (1, 0, 3) (0, -1, 0) (1, 0, 1) q29x2f3 |||
  (sunMask% [
      "180cz84/101804z10/2z16/20106z49/800000048z20/400000002z1824/4z1387/20000000001",
      "z20/1z10/4z142/502z70/810002z19/480000020002000001z10/8204z12/26000000082z18/4",
      "08000003000001z251/2z322/8201z31/442z19/21z15/108000002z26/4042z32/8z28/4z182/",
      "4z75/3000b1z23/2001020014z41/30002z82/8002z1557/88z55/4z11/4z37/1100000001z49/",
      "4z202/408z27/410008z137/212z10/101z17/9000004z18/1z14/4z157/c06000000000243000",
      "086z15/4z20/2z288/28z36/8z2095/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
