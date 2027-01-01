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
noncomputable def q29x2f3Part0000 : Tree := (.leaf [o29x2553, o29x2817, o29x2511,
    o29x2453, o29x2972])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0001 : Tree := (.leaf [o29x2553,
   o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0002 : Tree := (.leaf [o29x2553,o29x2752])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0003 : Tree := (.leaf [o29x2553,o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0004 : Tree := (.leaf [o29x2553,o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0005 : Tree := (.split [o29x2817, o29x2511, o29x2837,
    o29x2651, o29x2636, o29x2834, o29x2643, o29x2517,
   o29x2870, o29x2562, o29x2595, o29x2656, o29x2760, o29x2697, o29x2903, o29x2464, o29x3543,
   o29x2698, o29x2526, o29x2700, o29x2469, o29x3242, o29x2754, o29x2662, o29x2779, o29x2599,
   o29x3544, o29x3545, o29x2873, o29x2494, o29x2678, o29x2729, o29x2942] q29x2f3Part0001
    q29x2f3Part0002 q29x2f3Part0003 q29x2f3Part0004)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0006 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0007 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0008 : Tree := (.leaf [o29x3400,o29x3179,o29x2773])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0009 : Tree := (.leaf [o29x2553])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0010 : Tree := (.split [o29x3177, o29x2453, o29x2651,
    o29x3550, o29x3376,
   o29x2753, o29x2526, o29x3551, o29x2873] q29x2f3Part0006 q29x2f3Part0007 q29x2f3Part0008
    q29x2f3Part0009)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0011 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0012 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0013 : Tree := (.leaf [o29x3400,o29x3376])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0014 : Tree := (.leaf [o29x3400,o29x3376])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0015 : Tree := (.split [o29x2651, o29x3179, o29x2636,
    o29x2752, o29x2770, o29x2773, o29x2753, o29x2467,
   o29x2526, o29x2626, o29x2479, o29x2873, o29x3552] q29x2f3Part0011 q29x2f3Part0012
    q29x2f3Part0013 q29x2f3Part0014)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0016 : Tree := (.leaf [o29x3234, o29x2698, o29x2873])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0017 : Tree := (.leaf
    [o29x2636,o29x3234,o29x2698,o29x3554,o29x2784,o29x2873])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0018 : Tree := (.leaf [o29x3074,o29x2698,o29x3554,o29x3555])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0019 : Tree := (.leaf [o29x3234,o29x3059,o29x3556])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0020 : Tree := (.split [o29x3177, o29x3400, o29x3179,
    o29x2809, o29x3376, o29x2773, o29x3053, o29x2659,
   o29x3551, o29x3553, o29x2756, o29x3552] q29x2f3Part0016 q29x2f3Part0017 q29x2f3Part0018
    q29x2f3Part0019)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0021 : Tree := (.leaf [o29x3453,
   o29x2972])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0022 : Tree := (.leaf [o29x2651,o29x2873])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0023 : Tree := (.leaf [o29x3133])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0024 : Tree := (.leaf [o29x3133,o29x2651])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0025 : Tree := (.split [o29x3177, o29x3400, o29x3179,
    o29x2517, o29x3263, o29x2772, o29x3376, o29x2773,
   o29x3053, o29x3234, o29x3551, o29x3553, o29x3059, o29x3552, o29x3557] q29x2f3Part0021
    q29x2f3Part0022 q29x2f3Part0023 q29x2f3Part0024)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0026 : Tree := (.split [o29x2817, o29x3398, o29x2837,
    o29x2834, o29x2554, o29x2643, o29x3109, o29x2562,
   o29x2595, o29x2760, o29x2697, o29x3543, o29x2838, o29x2944, o29x3546, o29x3242, o29x2754,
   o29x3547, o29x2662, o29x2831, o29x2779, o29x3548, o29x2569, o29x3354, o29x2604, o29x3549,
   o29x2823, o29x2729, o29x3301] q29x2f3Part0010 q29x2f3Part0015 q29x2f3Part0020
    q29x2f3Part0025)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0027 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0028 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0029 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0030 : Tree := (.leaf [o29x2981])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0031 : Tree := (.split [o29x2553, o29x2834, o29x2762,
    o29x2594, o29x3263, o29x2721,
   o29x2461] q29x2f3Part0027 q29x2f3Part0028 q29x2f3Part0029 q29x2f3Part0030)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0032 : Tree := (.leaf [o29x2553,o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0033 : Tree := (.leaf [o29x2817,o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0034 : Tree := (.leaf [o29x2721, o29x2461,
   o29x2943])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0035 : Tree := (.leaf [o29x3133,o29x2760,o29x2943])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0036 : Tree := (.leaf [o29x3133,o29x2760,o29x3225])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0037 : Tree := (.leaf [o29x3133,o29x3072,o29x3129,o29x3225])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0038 : Tree := (.split [o29x2453, o29x2981, o29x2594,
    o29x3263, o29x3565, o29x2466] q29x2f3Part0034 q29x2f3Part0035 q29x2f3Part0036
    q29x2f3Part0037)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0039 : Tree := (.split [o29x3177, o29x3453, o29x3265,
    o29x2972, o29x3452, o29x2643, o29x2517, o29x2595,
   o29x2946, o29x3550, o29x3105, o29x3558, o29x3210, o29x2753, o29x3234, o29x2565, o29x3551,
   o29x2971, o29x3059, o29x3547, o29x3548, o29x3559, o29x3560, o29x3226, o29x3561, o29x3562,
   o29x3563, o29x3564] q29x2f3Part0031 q29x2f3Part0032 q29x2f3Part0033 q29x2f3Part0038)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0040 : Tree := (.split [o29x2767, o29x2650, o29x2973,
    o29x2947, o29x2742, o29x3266, o29x2596,
    o29x2822, o29x3233, o29x2547, o29x3525, o29x3241, o29x2658, o29x3526, o29x3246, o29x3418,
    o29x3269, o29x3527, o29x2806, o29x2736, o29x3528, o29x3529, o29x3530, o29x3531, o29x2703,
    o29x2778, o29x2737, o29x3257, o29x2573, o29x3532, o29x3533, o29x2601, o29x3281, o29x3534,
    o29x3535, o29x2578, o29x3536, o29x3537, o29x3538, o29x3539, o29x3540, o29x2961, o29x3394,
    o29x3541, o29x2965, o29x3542] q29x2f3Part0000 q29x2f3Part0005 q29x2f3Part0026
    q29x2f3Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0041 : Tree := (.leaf [o29x2677])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0042 : Tree := (.leaf [o29x2677])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0045 : Tree := (.split [o29x2511, o29x2651,
   o29x2559, o29x2595, o29x2464, o29x2599, o29x2668, o29x2690] q29x2f3Part0041 q29x2f3Part0042
    q29x2f3Part0043 q29x2f3Part0044)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0046 : Tree := (.leaf [o29x2464])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0047 : Tree := (.leaf [o29x2717])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0048 : Tree := (.leaf [o29x3292])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0049 : Tree := (.leaf [o29x3183])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0050 : Tree := (.split
    [o29x2511,o29x2651,o29x2559,o29x2598,o29x2668,o29x2785,o29x2690] q29x2f3Part0046
    q29x2f3Part0047 q29x2f3Part0048 q29x2f3Part0049)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0051 : Tree := (.leaf [o29x2511, o29x2651, o29x2690])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0052 : Tree := (.leaf [o29x2511,o29x2651,o29x3292,o29x2690])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0053 : Tree := (.leaf
    [o29x3298,o29x3292,o29x2821,o29x2690,o29x2793])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0054 : Tree := (.leaf [o29x2511,o29x2651])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0055 : Tree := (.split [o29x2559, o29x2809, o29x2947,
    o29x3183, o29x2664, o29x2665, o29x2668, o29x2785] q29x2f3Part0051 q29x2f3Part0052
    q29x2f3Part0053 q29x2f3Part0054)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0056 : Tree := (.leaf [o29x2973,o29x2599,o29x2668])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0057 : Tree := (.leaf [o29x2668,o29x2690])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0058 : Tree := (.leaf [o29x2668,o29x2785])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0059 : Tree := (.leaf [o29x2973,o29x3234,o29x2668])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0060 : Tree := (.split
    [o29x2511,o29x2651,o29x2595,o29x3183,o29x2469] q29x2f3Part0056 q29x2f3Part0057
    q29x2f3Part0058 q29x2f3Part0059)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0061 : Tree := (.split [o29x2732, o29x2650, o29x2768,
    o29x2834, o29x2562, o29x2654, o29x2656, o29x2822, o29x2697,
   o29x3525, o29x2734, o29x2465, o29x2467, o29x2838, o29x2736, o29x2526, o29x2700, o29x2776,
   o29x3242, o29x2626, o29x3577, o29x3478, o29x2663, o29x2737, o29x2779, o29x2478, o29x3255,
   o29x2479, o29x2859, o29x3532, o29x2810, o29x2601, o29x3578, o29x2910, o29x2912, o29x3579,
   o29x2607, o29x2873, o29x2590, o29x2678, o29x2748, o29x2961] q29x2f3Part0045 q29x2f3Part0050
    q29x2f3Part0055 q29x2f3Part0060)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0062 : Tree := (.leaf [o29x2511, o29x2822])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0063 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0065 : Tree := (.leaf [o29x2511,o29x2822])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0066 : Tree := (.split [o29x2651, o29x2559,
   o29x2834, o29x2598, o29x2690] q29x2f3Part0062 q29x2f3Part0063 q29x2f3Part0064
    q29x2f3Part0065)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0067 : Tree := (.leaf [o29x2651])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0069 : Tree := (.leaf [o29x2819,o29x3197])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0070 : Tree := (.leaf [o29x3197])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0071 : Tree := (.split
    [o29x2805,o29x2559,o29x2769,o29x2456,o29x2598,o29x2808] q29x2f3Part0067 q29x2f3Part0068
    q29x2f3Part0069 q29x2f3Part0070)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0076 : Tree := (.split
    [o29x2805,o29x3325,o29x3241,o29x2808,o29x2819,o29x2815,o29x3197,o29x3283] q29x2f3Part0072
    q29x2f3Part0073 q29x2f3Part0074 q29x2f3Part0075)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0077 : Tree := (.leaf [o29x2822,
   o29x2851])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0078 : Tree := (.leaf [o29x2851,o29x3124])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0079 : Tree := (.leaf [o29x2808,o29x2851])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0080 : Tree := (.leaf [o29x2822,o29x3124])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0081 : Tree := (.split [o29x2559, o29x3179, o29x2834,
    o29x3183, o29x3197, o29x2821, o29x3283] q29x2f3Part0077 q29x2f3Part0078 q29x2f3Part0079
    q29x2f3Part0080)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0082 : Tree := (.split [o29x2767, o29x2650, o29x2768,
    o29x2809, o29x2654, o29x2770, o29x3298, o29x2656,
   o29x3292, o29x2773, o29x2697, o29x3245, o29x2734, o29x3404, o29x2700, o29x2776, o29x2587,
   o29x2606, o29x2800, o29x2626, o29x3577, o29x2744, o29x3478, o29x2664, o29x2737, o29x2779,
   o29x2780, o29x2479, o29x2665, o29x2909, o29x2666, o29x2668, o29x2810, o29x2601, o29x2910,
   o29x2781, o29x2912, o29x2607, o29x2783, o29x2784, o29x2785, o29x2873, o29x2578, o29x2939,
   o29x2717, o29x2793, o29x2748, o29x2505, o29x2794, o29x2797] q29x2f3Part0066 q29x2f3Part0071
    q29x2f3Part0076 q29x2f3Part0081)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0083 : Tree := (.leaf [o29x2559, o29x2822, o29x3246])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0084 : Tree := (.leaf [o29x2559,o29x3295,o29x2808,o29x2815])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0085 : Tree := (.leaf [o29x3325,o29x3295,o29x2808,o29x2815])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0086 : Tree := (.leaf [o29x2822,o29x3246,o29x2819])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0087 : Tree := (.split [o29x3179,
   o29x2947, o29x3186, o29x2700, o29x2626, o29x2744, o29x2779, o29x2909, o29x2601, o29x2912,
   o29x2607] q29x2f3Part0083 q29x2f3Part0084 q29x2f3Part0085 q29x2f3Part0086)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0088 : Tree := (.leaf [o29x2947])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0089 : Tree := (.leaf [o29x2664])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0090 : Tree := (.leaf [o29x2947])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0091 : Tree := (.leaf [o29x2947])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0092 : Tree := (.split [o29x3136, o29x3266, o29x3325,
    o29x3295, o29x2700, o29x2808, o29x2744, o29x2819,
   o29x2779, o29x2815, o29x2601] q29x2f3Part0088 q29x2f3Part0089 q29x2f3Part0090
    q29x2f3Part0091)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0093 : Tree := (.leaf [o29x2779, o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0094 : Tree := (.leaf [o29x2880])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0095 : Tree := (.leaf [o29x3083])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0096 : Tree := (.leaf [o29x3083])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0097 : Tree := (.split [o29x3136, o29x2947, o29x3266,
    o29x3325, o29x2700, o29x2891, o29x3474, o29x2744,
   o29x3137, o29x2819, o29x2815] q29x2f3Part0093 q29x2f3Part0094 q29x2f3Part0095
    q29x2f3Part0096)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0098 : Tree := (.leaf [o29x2700, o29x2601, o29x2607])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0099 : Tree := (.leaf [o29x2700,o29x2601,o29x2607])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0100 : Tree := (.leaf [o29x2700,o29x2891])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0101 : Tree := (.leaf [o29x2891,o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0102 : Tree := (.split [o29x3179, o29x3136, o29x2947,
    o29x3266, o29x3246, o29x2819, o29x2779, o29x2909,
   o29x2815, o29x3275, o29x3581] q29x2f3Part0098 q29x2f3Part0099 q29x2f3Part0100
    q29x2f3Part0101)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0103 : Tree := (.split [o29x2805, o29x2767, o29x2768,
    o29x2809, o29x2770, o29x3298, o29x3292, o29x2775,
   o29x3241, o29x3245, o29x3580, o29x3404, o29x2814, o29x2776, o29x3242, o29x3118, o29x2587,
   o29x2800, o29x2828, o29x3577, o29x3406, o29x3478, o29x3272, o29x2780, o29x2665, o29x2668,
   o29x2910, o29x2781, o29x3197, o29x3283, o29x3124, o29x2797, o29x2813] q29x2f3Part0087
    q29x2f3Part0092 q29x2f3Part0097 q29x2f3Part0102)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0104 : Tree := (.leaf [o29x2511, o29x2651, o29x3234,
    o29x3582, o29x2700, o29x2469, o29x3583])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0105 : Tree := (.leaf
    [o29x2511,o29x3582,o29x2700,o29x2469,o29x2665])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0106 : Tree := (.leaf [o29x3582,o29x2700,o29x3354])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0107 : Tree := (.leaf [o29x3398,o29x3354])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0108 : Tree := (.split [o29x2650, o29x2768, o29x2973,
    o29x2636, o29x3109, o29x2595,
   o29x3266, o29x2465, o29x2526, o29x2626, o29x3478, o29x2479, o29x2873, o29x3549] q29x2f3Part0104
    q29x2f3Part0105 q29x2f3Part0106 q29x2f3Part0107)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0109 : Tree := (.leaf [o29x2650, o29x3584, o29x2965])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0110 : Tree := (.leaf [o29x2650,o29x3292,o29x3124,o29x2797])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0111 : Tree := (.leaf
    [o29x3292,o29x3585,o29x2483,o29x3124,o29x2797])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0112 : Tree := (.leaf [o29x2650,o29x3109,o29x3354,o29x3584])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0113 : Tree := (.split [o29x2768, o29x2654, o29x3298,
    o29x2465, o29x2526, o29x3582, o29x2700, o29x2587,
   o29x2800, o29x2626, o29x3478, o29x2479, o29x2665, o29x2969, o29x2910, o29x2912, o29x3197,
   o29x2785, o29x2873, o29x2716, o29x2748] q29x2f3Part0109 q29x2f3Part0110 q29x2f3Part0111
    q29x2f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0114 : Tree := (.leaf [o29x2650, o29x3588])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0115 : Tree := (.leaf
    [o29x2805,o29x2800,o29x2665,o29x3589,o29x2797])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0116 : Tree := (.leaf
    [o29x2805,o29x3053,o29x2800,o29x3590,o29x2665,o29x3102,o29x2797])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0117 : Tree := (.leaf
    [o29x2769,o29x3074,o29x3053,o29x3590,o29x3591,o29x3278,o29x3102])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0118 : Tree := (.split [o29x2768, o29x3109, o29x3136,
    o29x3266, o29x2775, o29x3554, o29x3118, o29x2587,
   o29x3478, o29x3272, o29x2479, o29x3586, o29x3354, o29x3275, o29x3197, o29x2785, o29x3549,
   o29x2716, o29x3584, o29x3124, o29x3587] q29x2f3Part0114 q29x2f3Part0115 q29x2f3Part0116
    q29x2f3Part0117)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0119 : Tree := (.leaf [o29x3400, o29x3398, o29x3588,
    o29x2873])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0120 : Tree := (.leaf
    [o29x2768,o29x2636,o29x2595,o29x3478,o29x3588,o29x3197,o29x2494])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0121 : Tree := (.leaf
    [o29x3592,o29x3074,o29x2776,o29x3197,o29x3593,o29x3124,o29x3587])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0122 : Tree := (.leaf [o29x3177,o29x3400,o29x3074,o29x3551])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0123 : Tree := (.split [o29x2650, o29x2973, o29x3109,
    o29x3136, o29x3266, o29x3053, o29x3554, o29x3121,
   o29x2737, o29x2479, o29x3354, o29x3549, o29x3090, o29x3402, o29x3584, o29x3041, o29x3301]
    q29x2f3Part0119 q29x2f3Part0120 q29x2f3Part0121 q29x2f3Part0122)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0124 : Tree := (.split [o29x2767, o29x3179, o29x2834,
    o29x2809, o29x2947, o29x2770, o29x2822, o29x3183,
   o29x2773, o29x2697, o29x3525, o29x3245, o29x3580, o29x3246, o29x2838, o29x3186, o29x2944,
   o29x3242, o29x3119, o29x3577, o29x2779, o29x2948, o29x2909, o29x2668, o29x2601, o29x2607,
   o29x2784, o29x3555] q29x2f3Part0108 q29x2f3Part0113 q29x2f3Part0118 q29x2f3Part0123)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0125 : Tree := (.split [o29x2817, o29x2837, o29x3253,
    o29x2752, o29x2593, o29x2742, o29x2763, o29x2771,
   o29x2760, o29x2954, o29x3543, o29x3526, o29x2753, o29x2659, o29x2698, o29x2806, o29x2566,
   o29x2799, o29x2660, o29x2754, o29x2548, o29x3566, o29x3567, o29x2777, o29x2662, o29x2831,
   o29x2569, o29x3568, o29x2801, o29x3569, o29x2842, o29x2487, o29x3570, o29x3243, o29x3571,
   o29x2604, o29x3572, o29x2755, o29x3256, o29x3282, o29x3415, o29x2756, o29x3545, o29x3552,
   o29x3573, o29x3574, o29x2804, o29x3575, o29x2823, o29x2718, o29x3576, o29x2729] q29x2f3Part0061
    q29x2f3Part0082 q29x2f3Part0103 q29x2f3Part0124)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0126 : Tree := (.leaf [o29x3177, o29x3133, o29x2650,
    o29x2742, o29x2771, o29x2779])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0127 : Tree := (.leaf
    [o29x2650,o29x2769,o29x2742,o29x2771,o29x3287,o29x2779,o29x3603,o29x3278,o29x3587])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0128 : Tree := (.leaf
    [o29x3133,o29x3604,o29x2769,o29x3589,o29x3278,o29x3587])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0129 : Tree := (.leaf
    [o29x3177,o29x3133,o29x2650,o29x2769,o29x2946])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0130 : Tree := (.split [o29x3400, o29x2697, o29x3543,
    o29x2698, o29x3126,
   o29x3553, o29x2548, o29x2569, o29x3601, o29x3090, o29x3124, o29x3602, o29x3349] q29x2f3Part0126
    q29x2f3Part0127 q29x2f3Part0128 q29x2f3Part0129)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0131 : Tree := (.leaf [o29x2768, o29x2742, o29x2601])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0132 : Tree := (.leaf [o29x2805,o29x2768,o29x2742,o29x2797])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0133 : Tree := (.leaf [o29x2805,o29x3133,o29x3308])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0134 : Tree := (.leaf [o29x2805,o29x3133,o29x3308])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0135 : Tree := (.split [o29x2769, o29x2771, o29x3287,
    o29x2697, o29x3543, o29x2698, o29x3118, o29x2548,
   o29x3590, o29x2569, o29x3348, o29x3605, o29x2604, o29x3589, o29x2756, o29x3603, o29x3593,
   o29x2718, o29x3278, o29x3587] q29x2f3Part0131 q29x2f3Part0132 q29x2f3Part0133
    q29x2f3Part0134)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0136 : Tree := (.leaf [o29x3281, o29x3587])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0137 : Tree := (.leaf [o29x2771])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0138 : Tree := (.leaf [o29x2825])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0139 : Tree := (.leaf [o29x3281,o29x3606,o29x3303])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0140 : Tree := (.split [o29x2805, o29x3133, o29x2769,
    o29x3117, o29x3308, o29x3126, o29x3118, o29x3589,
   o29x3230] q29x2f3Part0136 q29x2f3Part0137 q29x2f3Part0138 q29x2f3Part0139)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0141 : Tree := (.leaf [o29x3177, o29x2946, o29x3606])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0142 : Tree := (.leaf [o29x3177,o29x3308,o29x3589])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0143 : Tree := (.leaf [o29x3177,o29x3180,o29x3606])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0144 : Tree := (.leaf [o29x3177,o29x3180,o29x3606,o29x3205])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0145 : Tree := (.split [o29x3133, o29x3604, o29x2769,
    o29x3405, o29x3553, o29x3281, o29x3601, o29x3018,
   o29x3230, o29x3278, o29x3602, o29x3349] q29x2f3Part0141 q29x2f3Part0142 q29x2f3Part0143
    q29x2f3Part0144)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0146 : Tree := (.split [o29x2837, o29x2973, o29x2752,
    o29x2593, o29x3109, o29x3592,
   o29x3267, o29x3074, o29x2760, o29x2822, o29x3525, o29x3580, o29x3053, o29x3246, o29x2659,
   o29x2838, o29x2944, o29x3356, o29x3082, o29x3577, o29x3121, o29x3086, o29x2662, o29x2778,
   o29x2933, o29x2801, o29x2667, o29x3354, o29x3008, o29x3552, o29x3599, o29x3574, o29x3600,
   o29x3584, o29x3102, o29x3041] q29x2f3Part0130 q29x2f3Part0135 q29x2f3Part0140
    q29x2f3Part0145)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0147 : Tree := (.leaf [o29x3109, o29x2742, o29x3525,
    o29x3308, o29x3082, o29x3008])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0148 : Tree := (.leaf [o29x2742])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0149 : Tree := (.leaf
    [o29x3592,o29x3308,o29x3053,o29x3008,o29x3230])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0150 : Tree := (.leaf
    [o29x2973,o29x3109,o29x3592,o29x3308,o29x3053,o29x3008])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0151 : Tree := (.split [o29x2768, o29x2593, o29x2697,
    o29x3246, o29x2838, o29x3083, o29x3121, o29x2900,
   o29x3100, o29x3102] q29x2f3Part0147 q29x2f3Part0148 q29x2f3Part0149 q29x2f3Part0150)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0152 : Tree := (.leaf [o29x2742, o29x3246, o29x2900,
    o29x2744])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0153 : Tree := (.leaf [o29x2742,o29x3325])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0154 : Tree := (.leaf
    [o29x3082,o29x3474,o29x2900,o29x2744,o29x3230])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0155 : Tree := (.leaf [o29x3592,o29x3246,o29x2900,o29x3230])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0156 : Tree := (.split [o29x2768, o29x2593, o29x3067,
    o29x2587, o29x3083, o29x3607, o29x2801, o29x2815,
   o29x3608] q29x2f3Part0152 q29x2f3Part0153 q29x2f3Part0154 q29x2f3Part0155)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0157 : Tree := (.leaf [o29x2593, o29x3592, o29x2801,
    o29x3008])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0158 : Tree := (.leaf [o29x3592,o29x2587,o29x2801])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0159 : Tree := (.leaf [o29x3133,o29x2704,o29x3609])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0160 : Tree := (.leaf [o29x3133,o29x3109,o29x3592])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0161 : Tree := (.split [o29x2768, o29x3308, o29x3053,
    o29x3246, o29x2598, o29x3082, o29x2900, o29x3607,
   o29x3273, o29x3230] q29x2f3Part0157 q29x2f3Part0158 q29x2f3Part0159 q29x2f3Part0160)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0162 : Tree := (.leaf [o29x2593])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0163 : Tree := (.leaf [o29x2593])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0165 : Tree := (.leaf [o29x2593])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0166 : Tree := (.split
    [o29x3133,o29x3109,o29x3592,o29x3308,o29x3053,o29x3082,o29x3230] q29x2f3Part0162
    q29x2f3Part0163 q29x2f3Part0164 q29x2f3Part0165)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0167 : Tree := (.split [o29x2805, o29x2837, o29x2752,
    o29x2769, o29x2763, o29x2825, o29x3267, o29x3287,
   o29x2760, o29x2775, o29x3580, o29x3543, o29x2659, o29x2698, o29x3118, o29x2891, o29x2800,
   o29x2828, o29x3567, o29x3531, o29x3590, o29x2662, o29x2778, o29x2819, o29x3605, o29x3572,
   o29x3256, o29x2756, o29x3552, o29x3603, o29x3593, o29x3283, o29x3278, o29x2797, o29x2813]
    q29x2f3Part0151 q29x2f3Part0156 q29x2f3Part0161 q29x2f3Part0166)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0171 : Tree := (.leaf [o29x3217])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0172 : Tree := (.split [o29x2973, o29x3592, o29x2659]
    q29x2f3Part0168 q29x2f3Part0169 q29x2f3Part0170 q29x2f3Part0171)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0173 : Tree := (.leaf [o29x3592])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0176 : Tree := (.leaf [o29x3592])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0177 : Tree := (.split [o29x2659,o29x2698] q29x2f3Part0173
    q29x2f3Part0174 q29x2f3Part0175 q29x2f3Part0176)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0178 : Tree := (.leaf [o29x3592])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0181 : Tree := (.leaf [o29x3592,o29x3217])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0182 : Tree := (.split [o29x2991,o29x2659] q29x2f3Part0178
    q29x2f3Part0179 q29x2f3Part0180 q29x2f3Part0181)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0183 : Tree := (.leaf [o29x2981,o29x2973,o29x3257,o29x3217])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0184 : Tree := (.split [o29x2805, o29x3133, o29x2837,
    o29x2769, o29x3180, o29x3284, o29x2825, o29x3267,
   o29x3287, o29x3117, o29x3053, o29x3126, o29x3118, o29x2891, o29x2894, o29x3082, o29x2662,
   o29x2819, o29x3610, o29x3310, o29x3273, o29x3281, o29x3230, o29x3306, o29x3283, o29x3278,
   o29x2813] q29x2f3Part0172 q29x2f3Part0177 q29x2f3Part0182 q29x2f3Part0183)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0185 : Tree := (.leaf [o29x2837, o29x2659])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0186 : Tree := (.leaf [o29x2805,o29x2659])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0187 : Tree := (.leaf [o29x2805])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0188 : Tree := (.leaf [o29x2805])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0189 : Tree := (.split [o29x3177, o29x2593,
   o29x3376, o29x3580, o29x3606, o29x3612] q29x2f3Part0185 q29x2f3Part0186 q29x2f3Part0187
    q29x2f3Part0188)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0190 : Tree := (.leaf [o29x2593, o29x3606])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0191 : Tree := (.leaf [o29x2593,o29x3589])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0192 : Tree := (.leaf [o29x2894,o29x3606])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0193 : Tree := (.leaf [o29x3606])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0194 : Tree := (.split [o29x2805, o29x2837, o29x2769,
    o29x3580, o29x2659, o29x3196, o29x3599, o29x3303,
   o29x2813] q29x2f3Part0190 q29x2f3Part0191 q29x2f3Part0192 q29x2f3Part0193)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0195 : Tree := (.leaf [o29x2813])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0196 : Tree := (.leaf [o29x2894,o29x2813])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0197 : Tree := (.leaf [o29x2894,o29x2813])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0198 : Tree := (.leaf [o29x3193])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0199 : Tree := (.split [o29x2805, o29x2837, o29x2769,
    o29x3196, o29x3606, o29x3244, o29x3306, o29x3303] q29x2f3Part0195 q29x2f3Part0196
    q29x2f3Part0197 q29x2f3Part0198)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0201 : Tree := (.leaf [o29x3580])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0202 : Tree := (.leaf [o29x3306])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0204 : Tree := (.split
    [o29x2805,o29x3177,o29x3375,o29x3606,o29x3244] q29x2f3Part0200 q29x2f3Part0201
    q29x2f3Part0202 q29x2f3Part0203)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0205 : Tree := (.split [o29x3133, o29x3604, o29x2981,
    o29x2973, o29x2752, o29x3109, o29x3073, o29x3180,
   o29x3262, o29x3611, o29x3267, o29x3050, o29x3287, o29x3074, o29x3115, o29x3117, o29x3053,
   o29x3405, o29x3356, o29x3553, o29x3082, o29x2662, o29x2807, o29x3257, o29x3217, o29x3281,
   o29x3090, o29x3411, o29x3413, o29x3123, o29x3278, o29x3205] q29x2f3Part0189 q29x2f3Part0194
    q29x2f3Part0199 q29x2f3Part0204)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0206 : Tree := (.split [o29x2817, o29x2732, o29x3179,
    o29x2834, o29x2809, o29x3136, o29x2947, o29x2758,
   o29x2770, o29x3266, o29x2773, o29x3268, o29x3245, o29x3526, o29x3269, o29x3270, o29x3554,
   o29x3529, o29x2623, o29x3585, o29x3242, o29x3188, o29x2831, o29x3272, o29x3586, o29x3215,
   o29x2955, o29x2672, o29x3275, o29x3594, o29x3282, o29x3595, o29x3197, o29x3108, o29x3414,
   o29x2785, o29x3549, o29x3163, o29x3555, o29x2804, o29x3596, o29x3576, o29x3597, o29x3598,
   o29x3279, o29x3280] q29x2f3Part0146 q29x2f3Part0167 q29x2f3Part0184 q29x2f3Part0205)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0207 : Tree := (.leaf [o29x2979, o29x2650, o29x2837,
    o29x3072, o29x3129, o29x2753])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0209 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0210 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0211 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0212 : Tree := (.split
    [o29x2650,o29x2837,o29x3452,o29x2760,o29x2753] q29x2f3Part0208 q29x2f3Part0209
    q29x2f3Part0210 q29x2f3Part0211)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0213 : Tree := (.leaf [o29x2979, o29x2650])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0214 : Tree := (.leaf [o29x2650,o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0215 : Tree := (.leaf [o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0216 : Tree := (.leaf [o29x2979,o29x3052])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0217 : Tree := (.split [o29x2817, o29x3179, o29x3072,
    o29x2984, o29x2658, o29x3142, o29x2807, o29x3411] q29x2f3Part0213 q29x2f3Part0214
    q29x2f3Part0215 q29x2f3Part0216)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0218 : Tree := (.leaf [o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0219 : Tree := (.leaf [o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0220 : Tree := (.leaf [o29x2658])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0221 : Tree := (.leaf [o29x3264])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0222 : Tree := (.split
    [o29x2817,o29x2979,o29x3072,o29x2984,o29x3052,o29x3547,o29x3142] q29x2f3Part0218
    q29x2f3Part0219 q29x2f3Part0220 q29x2f3Part0221)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0223 : Tree := (.split [o29x2767, o29x2980, o29x2973,
    o29x2554, o29x3109, o29x2585, o29x3262,
   o29x3266, o29x3298, o29x3051, o29x3105, o29x3117, o29x3174, o29x3418, o29x2838, o29x3528,
   o29x2528, o29x2703, o29x3616, o29x2933, o29x3281, o29x3617, o29x3618, o29x3535, o29x3559,
   o29x3619, o29x3620, o29x3225, o29x3226, o29x3539, o29x3301, o29x2965, o29x3542] q29x2f3Part0207
    q29x2f3Part0212 q29x2f3Part0217 q29x2f3Part0222)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0224 : Tree := (.leaf [o29x2980, o29x2643])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0225 : Tree := (.leaf [o29x2980])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0226 : Tree := (.leaf [o29x2980,o29x3616])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0227 : Tree := (.leaf [o29x2980,o29x3616])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0228 : Tree := (.split [o29x2650, o29x2585, o29x2770,
    o29x2760,
   o29x2658, o29x3234, o29x3547, o29x3535] q29x2f3Part0224 q29x2f3Part0225 q29x2f3Part0226
    q29x2f3Part0227)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0229 : Tree := (.leaf [o29x3543, o29x3234])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0230 : Tree := (.leaf [o29x3543,o29x2698])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0231 : Tree := (.leaf [o29x2980,o29x3262])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0232 : Tree := (.leaf [o29x2980,o29x3234])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0233 : Tree := (.split [o29x2650, o29x2770, o29x2760,
    o29x2697, o29x2658, o29x3526, o29x3555, o29x3557] q29x2f3Part0229 q29x2f3Part0230
    q29x2f3Part0231 q29x2f3Part0232)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0234 : Tree := (.leaf [o29x2658,o29x3557])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0235 : Tree := (.leaf [o29x2659,o29x3594])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0236 : Tree := (.leaf [o29x2659,o29x3594,o29x3205])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0237 : Tree := (.leaf [o29x3205])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0238 : Tree := (.split
    [o29x2650,o29x2980,o29x3262,o29x2770,o29x3132] q29x2f3Part0234 q29x2f3Part0235
    q29x2f3Part0236 q29x2f3Part0237)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0239 : Tree := (.leaf [o29x2650, o29x2585, o29x2658,
    o29x3547])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0240 : Tree := (.leaf [o29x2650,o29x2585,o29x2658,o29x3547])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0241 : Tree := (.leaf [o29x2650,o29x2585,o29x3132])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0242 : Tree := (.leaf [o29x3173,o29x2658,o29x3617])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0243 : Tree := (.split [o29x2980, o29x3159, o29x3051,
    o29x3234, o29x2528, o29x3616, o29x3108, o29x3535,
   o29x3542] q29x2f3Part0239 q29x2f3Part0240 q29x2f3Part0241 q29x2f3Part0242)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0244 : Tree := (.split [o29x2817, o29x2767, o29x2837,
    o29x3179, o29x2554, o29x3109, o29x2947, o29x3266,
   o29x3074, o29x2773, o29x3246, o29x3418, o29x2838, o29x3528, o29x2623, o29x3356, o29x2807,
   o29x2933, o29x3275, o29x3103, o29x3621] q29x2f3Part0228 q29x2f3Part0233 q29x2f3Part0238
    q29x2f3Part0243)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0245 : Tree := (.leaf [o29x3173, o29x3535])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0246 : Tree := (.leaf [o29x3535])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0248 : Tree := (.leaf [o29x3173,o29x3535])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0249 : Tree := (.split [o29x3174, o29x2838, o29x3528,
    o29x3390, o29x3408] q29x2f3Part0245 q29x2f3Part0246 q29x2f3Part0247 q29x2f3Part0248)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0250 : Tree := (.leaf [o29x2838,o29x3408])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0251 : Tree := (.leaf [o29x2837,o29x2838,o29x3594])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0252 : Tree := (.leaf [o29x3117,o29x3594])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0253 : Tree := (.leaf [o29x3408])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0254 : Tree := (.split [o29x3604,o29x2773,o29x3414]
    q29x2f3Part0250 q29x2f3Part0251 q29x2f3Part0252 q29x2f3Part0253)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0255 : Tree := (.leaf [o29x3408])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0257 : Tree := (.leaf [o29x3408])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0258 : Tree := (.leaf [o29x3408])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0259 : Tree := (.split
    [o29x3604,o29x3180,o29x3117,o29x3414,o29x3125] q29x2f3Part0255 q29x2f3Part0256
    q29x2f3Part0257 q29x2f3Part0258)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0260 : Tree := (.leaf [o29x3173])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0261 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0262 : Tree := (.leaf [o29x3046])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0263 : Tree := (.leaf [o29x3046,o29x3173])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0264 : Tree := (.split
    [o29x3117,o29x3528,o29x3386,o29x3390,o29x3408] q29x2f3Part0260 q29x2f3Part0261
    q29x2f3Part0262 q29x2f3Part0263)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0265 : Tree := (.split [o29x2817, o29x2732, o29x2980,
    o29x3179, o29x2973, o29x3109, o29x3136, o29x2984,
   o29x3262, o29x3375, o29x3611, o29x3266, o29x3074, o29x3051, o29x3268, o29x3142, o29x2807,
   o29x3240, o29x3606, o29x3622, o29x3623, o29x3108, o29x3361, o29x3411, o29x3230, o29x3132,
   o29x3279, o29x3205] q29x2f3Part0249 q29x2f3Part0254 q29x2f3Part0259 q29x2f3Part0264)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0266 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0267 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0268 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0269 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0270 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0271 : Tree := (.leaf [o29x2732])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0272 : Tree := (.leaf [o29x2553,o29x3109])
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0273 : Tree := (.split
    [o29x2520,o29x3076,o29x3220,o29x3624,o29x3204] q29x2f3Part0269 q29x2f3Part0270
    q29x2f3Part0271 q29x2f3Part0272)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0274 : Tree := (.split [o29x2817, o29x2979, o29x2980,
    o29x2973, o29x3173, o29x2554, o29x3072, o29x3136,
   o29x2984, o29x3207, o29x3262, o29x3051, o29x3117, o29x3174, o29x3418, o29x3304, o29x3528,
   o29x2528, o29x3137, o29x3380, o29x3142, o29x2807, o29x3240, o29x3384, o29x3281, o29x3386,
   o29x3108, o29x3535, o29x3020, o29x3092, o29x3361, o29x3408, o29x3141, o29x3070, o29x3103]
    q29x2f3Part0266 q29x2f3Part0267 q29x2f3Part0268 q29x2f3Part0273)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0275 : Tree := (.split [o29x3177, o29x3133, o29x3265,
    o29x2981, o29x2752, o29x3284, o29x3263, o29x2946,
   o29x3114, o29x2772, o29x2822, o29x3376, o29x3183, o29x3558, o29x3210, o29x3233, o29x3053,
   o29x3404, o29x3405, o29x3186, o29x3551, o29x3530, o29x2944, o29x3585, o29x3553, o29x3406,
   o29x2777, o29x2737, o29x3218, o29x3396, o29x3579, o29x3612, o29x2785, o29x3549, o29x3388,
   o29x3198, o29x3285, o29x2738, o29x3560, o29x3613, o29x3614, o29x3615, o29x2823, o29x3172,
   o29x3410] q29x2f3Part0223 q29x2f3Part0244 q29x2f3Part0265 q29x2f3Part0274)
/-- Generated certificate helper. -/
noncomputable def q29x2f3Part0276 : Tree := (.split [] q29x2f3Part0040 q29x2f3Part0125
    q29x2f3Part0206 q29x2f3Part0275)

/-- Generated certificate tree. -/
noncomputable def q29x2f3 : Tree := q29x2f3Part0276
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
