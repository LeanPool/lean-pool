/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves19
public import LeanPool.SunFourSquareCubic.A273568TripleMasks19
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq19x3 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q19x3f3` for the tripleq19x3face3 case. -/
noncomputable def q19x3f3_part_0000 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0001 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0002 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0003 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0004 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0005 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0006 : Tree := (.leaf [o19x2906])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0008 : Tree := (.split [o19x2766,o19x2638,o19x3191,o19x3094]
    q19x3f3_part_0004 q19x3f3_part_0005 q19x3f3_part_0006 q19x3f3_part_0007)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0009 : Tree := (.leaf [o19x2830,o19x3191,o19x3193])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0010 : Tree := (.leaf [o19x2693,o19x2906])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0011 : Tree := (.leaf [o19x2693,o19x2749,o19x2906])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0012 : Tree := (.leaf [o19x2693,o19x2830,o19x2906])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0013 : Tree := (.split [o19x3192,o19x2638,o19x3094,o19x2935]
    q19x3f3_part_0009 q19x3f3_part_0010 q19x3f3_part_0011 q19x3f3_part_0012)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0014 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0015 : Tree := (.leaf [o19x2638,o19x3193])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0016 : Tree := (.leaf [o19x3196,o19x2638])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0017 : Tree := (.leaf [o19x3197])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0018 : Tree := (.split [o19x2830,o19x3194,o19x3094,o19x3195]
    q19x3f3_part_0014 q19x3f3_part_0015 q19x3f3_part_0016 q19x3f3_part_0017)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0019 : Tree := (.split [o19x2679, o19x2815, o19x2661,
    o19x3187, o19x2891, o19x2699, o19x2755, o19x2719,
   o19x3188, o19x3189, o19x2670, o19x2965, o19x3190] q19x3f3_part_0003 q19x3f3_part_0008
    q19x3f3_part_0013 q19x3f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0020 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0021 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0022 : Tree := (.leaf [o19x2679])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0023 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0024 : Tree := (.split [o19x3197, o19x2920, o19x3187,
    o19x2930, o19x2900, o19x3198, o19x3199, o19x3200,
   o19x3195, o19x3201, o19x3202, o19x3203, o19x3204, o19x3205] q19x3f3_part_0020 q19x3f3_part_0021
    q19x3f3_part_0022 q19x3f3_part_0023)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0025 : Tree := (.split [o19x2875, o19x2876, o19x2565,
    o19x2631, o19x2642, o19x2567, o19x2664, o19x2892,
   o19x2632, o19x2659, o19x3171, o19x3172, o19x2681, o19x2576, o19x2577, o19x2636, o19x3173,
   o19x2911, o19x3174, o19x3175, o19x3176, o19x2968, o19x2671, o19x2641, o19x2689, o19x2904,
   o19x2644, o19x3177, o19x3178, o19x3179, o19x2745, o19x3180, o19x3181, o19x3182, o19x2674,
   o19x3183, o19x3184, o19x3185, o19x2676, o19x3186] q19x3f3_part_0001 q19x3f3_part_0002
    q19x3f3_part_0019 q19x3f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0026 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0027 : Tree := (.leaf [o19x2679])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0028 : Tree := (.leaf [o19x2679])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0029 : Tree := (.leaf [o19x2815])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0030 : Tree := (.split [o19x3197, o19x2948,
   o19x3172, o19x3199, o19x2958, o19x3180] q19x3f3_part_0026 q19x3f3_part_0027 q19x3f3_part_0028
    q19x3f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0031 : Tree := (.leaf [o19x3197,o19x2679])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0032 : Tree := (.leaf [o19x2825])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0033 : Tree := (.leaf [o19x2679,o19x2628])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0034 : Tree := (.leaf [o19x2694,o19x2628])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0035 : Tree := (.leaf [o19x2825,o19x3220])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0036 : Tree := (.split [o19x2815, o19x2888, o19x2565,
    o19x2921, o19x2890, o19x2822, o19x3218, o19x2922,
   o19x2895, o19x2896, o19x2755, o19x2741, o19x3172, o19x2644, o19x2847, o19x3180, o19x3219,
   o19x2855, o19x2685] q19x3f3_part_0032 q19x3f3_part_0033 q19x3f3_part_0034 q19x3f3_part_0035)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0037 : Tree := (.leaf [o19x2956, o19x3177, o19x3180])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0038 : Tree := (.leaf
    [o19x2895,o19x2896,o19x2755,o19x2741,o19x2745,o19x2685])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0039 : Tree := (.leaf
    [o19x2895,o19x2896,o19x2741,o19x2841,o19x2745,o19x2685])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0040 : Tree := (.leaf
    [o19x2956,o19x2895,o19x2841,o19x2925,o19x2810])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0041 : Tree := (.split [o19x2815, o19x2567, o19x2819,
    o19x2948, o19x2822, o19x3218, o19x2922, o19x2824,
   o19x2825, o19x3220, o19x2611, o19x3221, o19x2855] q19x3f3_part_0037 q19x3f3_part_0038
    q19x3f3_part_0039 q19x3f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0042 : Tree := (.split [o19x2920, o19x2891, o19x2773,
    o19x2929,
   o19x2866, o19x3212, o19x3213, o19x2962, o19x2659, o19x3171, o19x3214, o19x2576, o19x2577,
   o19x2901, o19x2637, o19x3195, o19x3201, o19x3215, o19x2689, o19x2904, o19x2907, o19x3178,
   o19x3216, o19x3179, o19x3182, o19x3217, o19x3184, o19x3186] q19x3f3_part_0030 q19x3f3_part_0031
    q19x3f3_part_0036 q19x3f3_part_0041)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0043 : Tree := (.leaf [o19x2920, o19x2699, o19x3201])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0044 : Tree := (.leaf [o19x2693,o19x2699])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0045 : Tree := (.leaf [o19x2693,o19x2890,o19x2879])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0046 : Tree := (.leaf [o19x2920,o19x2567,o19x2890,o19x2699])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0047 : Tree := (.split [o19x2719, o19x2670, o19x3176,
    o19x3094] q19x3f3_part_0043 q19x3f3_part_0044 q19x3f3_part_0045 q19x3f3_part_0046)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0048 : Tree := (.leaf [o19x2699])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0049 : Tree := (.leaf [o19x2699])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0050 : Tree := (.leaf [o19x2861])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0051 : Tree := (.leaf [o19x2879])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0052 : Tree := (.split [o19x2693,o19x2890,o19x2749,o19x2906]
    q19x3f3_part_0048 q19x3f3_part_0049 q19x3f3_part_0050 q19x3f3_part_0051)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0057 : Tree := (.split
    [o19x2693,o19x2890,o19x2749,o19x2906,o19x2879] q19x3f3_part_0053 q19x3f3_part_0054
    q19x3f3_part_0055 q19x3f3_part_0056)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0058 : Tree := (.leaf [o19x2920,o19x2879,o19x3201])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0059 : Tree := (.leaf [o19x2693,o19x2906,o19x2879,o19x3176])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0060 : Tree := (.leaf [o19x2749,o19x2906,o19x2879])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0061 : Tree := (.leaf [o19x2879,o19x3201])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0062 : Tree := (.split [o19x2890,o19x3223,o19x2907]
    q19x3f3_part_0058 q19x3f3_part_0059 q19x3f3_part_0060 q19x3f3_part_0061)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0063 : Tree := (.split [o19x2679, o19x2815, o19x2565,
    o19x2664, o19x2891, o19x2628, o19x2659, o19x2896,
   o19x3214, o19x2576, o19x2577, o19x2689, o19x2690, o19x2904, o19x2644, o19x3222] q19x3f3_part_0047
    q19x3f3_part_0052 q19x3f3_part_0057 q19x3f3_part_0062)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0064 : Tree := (.leaf [o19x2628, o19x3201, o19x2689])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0065 : Tree := (.leaf
    [o19x2679,o19x2749,o19x2628,o19x2906,o19x2689])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0066 : Tree := (.leaf [o19x2764,o19x2628])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0067 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0068 : Tree := (.split [o19x3225] q19x3f3_part_0064
    q19x3f3_part_0065 q19x3f3_part_0066 q19x3f3_part_0067)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0069 : Tree := (.leaf [o19x2679,o19x2689])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0070 : Tree := (.leaf [o19x2679,o19x2689])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0071 : Tree := (.leaf [o19x2679])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0073 : Tree := (.split [o19x2693,o19x2764,o19x2628,o19x2906]
    q19x3f3_part_0069 q19x3f3_part_0070 q19x3f3_part_0071 q19x3f3_part_0072)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0074 : Tree := (.leaf [o19x2628,o19x2906])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0075 : Tree := (.leaf [o19x2905,o19x2628])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0076 : Tree := (.leaf [o19x2905,o19x2628])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0077 : Tree := (.leaf [o19x2905])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0078 : Tree := (.split [o19x2693,o19x2764] q19x3f3_part_0074
    q19x3f3_part_0075 q19x3f3_part_0076 q19x3f3_part_0077)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0079 : Tree := (.leaf [o19x2764])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0080 : Tree := (.leaf [o19x2764])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0081 : Tree := (.leaf [o19x2764])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0082 : Tree := (.leaf [o19x2886,o19x2764])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0083 : Tree := (.split [o19x3225] q19x3f3_part_0079
    q19x3f3_part_0080 q19x3f3_part_0081 q19x3f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0084 : Tree := (.split [o19x2815, o19x2694, o19x2750,
    o19x2888, o19x2889, o19x2961, o19x2890, o19x2891,
   o19x2929, o19x2822, o19x2824, o19x2896, o19x2826, o19x2831, o19x2577, o19x2669, o19x2841,
   o19x2879, o19x2904, o19x2644, o19x2907, o19x3224, o19x2854, o19x2918, o19x3219, o19x2855,
   o19x2685] q19x3f3_part_0068 q19x3f3_part_0073 q19x3f3_part_0078 q19x3f3_part_0083)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0085 : Tree := (.leaf [o19x2956, o19x2773, o19x3220])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0086 : Tree := (.leaf [o19x2889,o19x2896,o19x3220])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0087 : Tree := (.leaf [o19x2694,o19x2627,o19x2773,o19x2896])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0088 : Tree := (.leaf [o19x2956,o19x2958])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0089 : Tree := (.split [o19x3228, o19x2829, o19x3221,
    o19x2926, o19x2925, o19x2919] q19x3f3_part_0085 q19x3f3_part_0086 q19x3f3_part_0087
    q19x3f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0090 : Tree := (.leaf [o19x2919])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0091 : Tree := (.leaf [o19x3213])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0092 : Tree := (.leaf [o19x2750])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0093 : Tree := (.leaf [o19x2919])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0094 : Tree := (.split [o19x2694, o19x2888, o19x2889,
    o19x2659, o19x2896, o19x2689, o19x2644, o19x3229] q19x3f3_part_0090 q19x3f3_part_0091
    q19x3f3_part_0092 q19x3f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0096 : Tree := (.leaf [o19x2659])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0099 : Tree := (.split
    [o19x2915,o19x2816,o19x2888,o19x2889,o19x2799,o19x2896,o19x2919] q19x3f3_part_0095
    q19x3f3_part_0096 q19x3f3_part_0097 q19x3f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0100 : Tree := (.leaf [o19x2956,o19x2926,o19x2925])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0101 : Tree := (.leaf [o19x2926,o19x2925])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0102 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0103 : Tree := (.leaf [o19x2956,o19x2926,o19x2925])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0104 : Tree := (.split
    [o19x2859,o19x2915,o19x2816,o19x2627,o19x2919] q19x3f3_part_0100 q19x3f3_part_0101
    q19x3f3_part_0102 q19x3f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0105 : Tree := (.split [o19x2920, o19x2815, o19x2817,
    o19x2819, o19x2921, o19x2891, o19x2929, o19x2822,
   o19x3218, o19x2922, o19x2866, o19x3212, o19x2823, o19x2824, o19x2825, o19x2895, o19x2826,
   o19x2901, o19x2637, o19x3225, o19x2841, o19x3226, o19x3227, o19x2907, o19x2810, o19x2855,
   o19x2685, o19x2856] q19x3f3_part_0089 q19x3f3_part_0094 q19x3f3_part_0099 q19x3f3_part_0104)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0106 : Tree := (.split [o19x2875, o19x2876, o19x2885,
    o19x2878, o19x3187, o19x2818, o19x2892, o19x3206,
   o19x2893, o19x2897, o19x2633, o19x3207, o19x2899, o19x2830, o19x3192, o19x3173, o19x3208,
   o19x2671, o19x2640, o19x2641, o19x3209, o19x2934, o19x2846, o19x2935, o19x3190, o19x3181,
   o19x2645, o19x3210, o19x3211, o19x2857] q19x3f3_part_0042 q19x3f3_part_0063 q19x3f3_part_0084
    q19x3f3_part_0105)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0107 : Tree := (.leaf [o19x2621, o19x3197, o19x2563,
    o19x2567, o19x3068, o19x3167,
   o19x3217])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0108 : Tree := (.leaf [o19x3197, o19x2563, o19x2790,
    o19x3252])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0109 : Tree := (.leaf [o19x3197,o19x3171,o19x3252,o19x3167])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0110 : Tree := (.leaf [o19x2790,o19x2922])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0111 : Tree := (.leaf [o19x3197,o19x2563,o19x2790,o19x3167])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0112 : Tree := (.split [o19x2621, o19x2567, o19x2644,
    o19x2809, o19x3177, o19x3250, o19x3251, o19x3217,
   o19x3065] q19x3f3_part_0108 q19x3f3_part_0109 q19x3f3_part_0110 q19x3f3_part_0111)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0113 : Tree := (.leaf [o19x2621, o19x3197, o19x2563,
    o19x2567])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0114 : Tree := (.leaf [o19x2621,o19x2567,o19x3187,o19x3065])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0115 : Tree := (.leaf [o19x3187])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0116 : Tree := (.leaf [o19x3197,o19x2951,o19x2669,o19x3011])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0117 : Tree := (.split [o19x2790, o19x2664, o19x2820,
    o19x2922, o19x3253, o19x2932, o19x3250, o19x3254,
   o19x3217] q19x3f3_part_0113 q19x3f3_part_0114 q19x3f3_part_0115 q19x3f3_part_0116)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0118 : Tree := (.leaf [o19x2621,o19x3255,o19x2960])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0119 : Tree := (.leaf [o19x2621])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0120 : Tree := (.leaf [o19x2621,o19x2960])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0121 : Tree := (.leaf [o19x3000,o19x3255,o19x2960,o19x3070])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0122 : Tree := (.split
    [o19x3197,o19x2563,o19x2790,o19x3068,o19x3217] q19x3f3_part_0118 q19x3f3_part_0119
    q19x3f3_part_0120 q19x3f3_part_0121)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0123 : Tree := (.split [o19x2957, o19x2975, o19x2877,
    o19x2818, o19x2970, o19x3240, o19x2928,
   o19x2971, o19x3218, o19x2823, o19x3220, o19x3241, o19x2611, o19x3242, o19x2969, o19x2950,
   o19x2835, o19x3243, o19x2973, o19x3244, o19x2926, o19x3245, o19x3246, o19x3247, o19x3248,
   o19x3249, o19x2786] q19x3f3_part_0107 q19x3f3_part_0112 q19x3f3_part_0117 q19x3f3_part_0122)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0124 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0125 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0126 : Tree := (.leaf [o19x3197,o19x3187,o19x3258,o19x2856])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0127 : Tree := (.leaf
    [o19x2790,o19x3187,o19x2922,o19x3253,o19x2950,o19x3177])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0128 : Tree := (.split [o19x2621, o19x2975, o19x2567,
    o19x2773, o19x2823, o19x3243,
   o19x3244, o19x2644, o19x3257] q19x3f3_part_0124 q19x3f3_part_0125 q19x3f3_part_0126
    q19x3f3_part_0127)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0129 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0130 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0131 : Tree := (.leaf [o19x2823,o19x2926])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0132 : Tree := (.leaf [o19x2621])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0133 : Tree := (.split [o19x2875,o19x3197,o19x3187,o19x2893]
    q19x3f3_part_0129 q19x3f3_part_0130 q19x3f3_part_0131 q19x3f3_part_0132)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0134 : Tree := (.leaf [o19x2975, o19x2665])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0135 : Tree := (.leaf [o19x2815,o19x2659])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0136 : Tree := (.leaf
    [o19x2815,o19x2817,o19x2825,o19x2665,o19x2841])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0137 : Tree := (.leaf [o19x2859,o19x2817,o19x2825])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0138 : Tree := (.split [o19x2875, o19x2886, o19x2567,
    o19x2792, o19x2773, o19x2892, o19x2822, o19x2823,
   o19x2926, o19x2856] q19x3f3_part_0134 q19x3f3_part_0135 q19x3f3_part_0136 q19x3f3_part_0137)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0139 : Tree := (.leaf [o19x2621,
   o19x2567, o19x2773, o19x3254])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0140 : Tree := (.leaf [o19x2567,o19x2773,o19x2892,o19x2669])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0141 : Tree := (.leaf [o19x2859,o19x2567,o19x3254])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0142 : Tree := (.leaf [o19x2859,o19x3254])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0143 : Tree := (.split [o19x2790, o19x2975, o19x2886,
    o19x3187, o19x2664, o19x2922, o19x2823, o19x3241,
   o19x3253, o19x2969, o19x3259, o19x2973, o19x3244, o19x2926, o19x2932] q19x3f3_part_0139
    q19x3f3_part_0140 q19x3f3_part_0141 q19x3f3_part_0142)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0144 : Tree := (.split [o19x2957, o19x2876, o19x2877,
    o19x2818, o19x2970, o19x3240, o19x3220, o19x2611,
   o19x3171, o19x2576, o19x2901, o19x2835, o19x2637, o19x2925, o19x3245, o19x3247, o19x3256,
   o19x3248, o19x3217] q19x3f3_part_0128 q19x3f3_part_0133 q19x3f3_part_0138 q19x3f3_part_0143)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0145 : Tree := (.leaf [o19x2975])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0146 : Tree := (.leaf [o19x2975,o19x2825,o19x2846])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0147 : Tree := (.leaf
    [o19x2819,o19x2862,o19x2825,o19x2829,o19x2846,o19x2810])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0148 : Tree := (.leaf [o19x2975,o19x2825,o19x2829,o19x2810])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0149 : Tree := (.split [o19x2957, o19x2970, o19x2771,
    o19x3240, o19x3220,
   o19x3241, o19x2611, o19x3242, o19x2835, o19x3248, o19x3254] q19x3f3_part_0145 q19x3f3_part_0146
    q19x3f3_part_0147 q19x3f3_part_0148)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0150 : Tree := (.leaf [o19x2970, o19x2892, o19x3220,
    o19x3241,
   o19x3254])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0151 : Tree := (.leaf
    [o19x2875,o19x2773,o19x2892,o19x2824,o19x3220])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0152 : Tree := (.leaf [o19x2875,o19x2892,o19x2824])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0153 : Tree := (.leaf
    [o19x2970,o19x2868,o19x3220,o19x3241,o19x3254])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0154 : Tree := (.split [o19x2957, o19x2815, o19x3240,
    o19x2825, o19x2611, o19x2829, o19x2835, o19x2841,
   o19x2846, o19x2810, o19x2847, o19x3248] q19x3f3_part_0150 q19x3f3_part_0151 q19x3f3_part_0152
    q19x3f3_part_0153)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0155 : Tree := (.leaf [o19x3241, o19x3254])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0156 : Tree := (.leaf [o19x2875,o19x2915,o19x2892,o19x2824])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0157 : Tree := (.leaf [o19x2789,o19x2858,o19x2824])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0158 : Tree := (.leaf [o19x2789,o19x2927,o19x2915,o19x2824])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0159 : Tree := (.split [o19x2957, o19x2815, o19x2862,
    o19x2825, o19x2868, o19x2829, o19x2834, o19x2835,
   o19x2846, o19x2810, o19x2847] q19x3f3_part_0155 q19x3f3_part_0156 q19x3f3_part_0157
    q19x3f3_part_0158)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0160 : Tree := (.leaf [o19x2957, o19x2951])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0161 : Tree := (.leaf [o19x2957,o19x2815,o19x2868])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0162 : Tree := (.leaf [o19x2815,o19x2915,o19x2868,o19x2835])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0163 : Tree := (.leaf [o19x2915,o19x2868,o19x2951])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0164 : Tree := (.split [o19x2789, o19x2927, o19x2771,
    o19x3240, o19x2819, o19x2862, o19x2825, o19x2829,
   o19x2810] q19x3f3_part_0160 q19x3f3_part_0161 q19x3f3_part_0162 q19x3f3_part_0163)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0165 : Tree := (.split [o19x2859, o19x2660, o19x2877,
    o19x2886, o19x2817, o19x2792, o19x2818, o19x2822,
   o19x2922, o19x2823, o19x2826, o19x3253, o19x3260, o19x2637, o19x2926, o19x2932, o19x2925,
   o19x2918, o19x2919, o19x3217] q19x3f3_part_0149 q19x3f3_part_0154 q19x3f3_part_0159
    q19x3f3_part_0164)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0166 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0167 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0168 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0169 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0170 : Tree := (.split [o19x3197,
   o19x2954, o19x2971, o19x2960, o19x3220, o19x2835, o19x2951, o19x3262] q19x3f3_part_0166
    q19x3f3_part_0167 q19x3f3_part_0168 q19x3f3_part_0169)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0171 : Tree := (.leaf [o19x2954, o19x2971])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0172 : Tree := (.leaf [o19x2957])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0173 : Tree := (.leaf [o19x2789,o19x2957,o19x2927,o19x2829])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0174 : Tree := (.leaf
    [o19x2789,o19x2954,o19x2927,o19x2960,o19x2829])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0175 : Tree := (.split [o19x2817, o19x3187, o19x3220,
    o19x2611, o19x2835, o19x2951, o19x2637, o19x3248] q19x3f3_part_0171 q19x3f3_part_0172
    q19x3f3_part_0173 q19x3f3_part_0174)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0176 : Tree := (.leaf [o19x2954, o19x3220, o19x2959])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0177 : Tree := (.leaf [o19x2825,o19x3220,o19x2835])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0178 : Tree := (.leaf [o19x2915,o19x2825])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0179 : Tree := (.leaf [o19x2954,o19x2915])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0180 : Tree := (.split [o19x2789, o19x2927, o19x2817,
    o19x2792, o19x2960, o19x2829, o19x2951, o19x2637,
   o19x2810] q19x3f3_part_0176 q19x3f3_part_0177 q19x3f3_part_0178 q19x3f3_part_0179)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0181 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0182 : Tree := (.split [o19x2859, o19x2876, o19x2975,
    o19x2877, o19x2886, o19x2818, o19x2970, o19x3240,
   o19x2820, o19x2922, o19x2823, o19x2826, o19x3241, o19x3253, o19x3242, o19x2969, o19x3261,
   o19x2973, o19x2926, o19x2932, o19x2925, o19x2919, o19x3254, o19x3217] q19x3f3_part_0170
    q19x3f3_part_0175 q19x3f3_part_0180 q19x3f3_part_0181)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0183 : Tree := (.split [o19x2920, o19x2956, o19x3228,
    o19x2627, o19x2885, o19x2878, o19x2921, o19x2948,
   o19x2891, o19x2821, o19x2632, o19x2865, o19x2866, o19x2894, o19x2962, o19x2941, o19x2898,
   o19x3230, o19x2976, o19x3231, o19x3221, o19x2830, o19x3232, o19x2900, o19x3233, o19x2916,
   o19x3234, o19x3235, o19x2946, o19x3236, o19x3225, o19x3237, o19x3201, o19x2845, o19x2907,
   o19x3238, o19x3178, o19x3203, o19x2936, o19x2958, o19x2937, o19x3184, o19x3204, o19x3205,
   o19x3239] q19x3f3_part_0123 q19x3f3_part_0144 q19x3f3_part_0165 q19x3f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q19x3f3_part_0184 : Tree := (.split [] q19x3f3_part_0000 q19x3f3_part_0025
    q19x3f3_part_0106 q19x3f3_part_0183)

/-- Generated certificate tree. -/
noncomputable def q19x3f3 : Tree := q19x3f3_part_0184
theorem okq19x3f3 : (covered 19 dirs19 (1, 2, 4) (0, -1, 0) (1, 0, 1) q19x3f3 |||
  (sunMask% [
      "14z23/8z61/4z92/200200000014z23/8z487/81a200000344z17/a244008z21/1z14/900008z1",
      "8/58z21/300008z327/8100008z283/204000000028z30/2080004z16/4160014z18/c0002z327",
      "/601z105/4z143/4098z15/4z12/800000300004z35/2z14/14080000008100000002z59/82008",
      "0004z86/26000000c000100004z77/23000002408z132/d800000902z197/801z19/1z71/40200",
      "0000004z47/1z44/1002z10/1z62/1z10/4z114/41z13/2z91/8z118/2z85/2c9z29/304009224",
      "0008z12/44z21/8100048000020102c800000059z21/32000902000000008z103/44z21/810024",
      "8800000002cz30/300008z137/80000408z102/2z140/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
