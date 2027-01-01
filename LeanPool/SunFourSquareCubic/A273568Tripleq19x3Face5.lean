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


/-- Subdivision tree `q19x3f5` for the tripleq19x3face5 case. -/
noncomputable def q19x3f5Part0000 : Tree := (.leaf [o19x2648, o19x2714, o19x3088,
    o19x3090])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0001 : Tree := (.leaf [o19x2714,o19x2752])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0002 : Tree := (.leaf [o19x3100,o19x3088,o19x3090])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0003 : Tree := (.leaf [o19x3088,o19x3090])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0004 : Tree := (.split [o19x2762, o19x2712, o19x2764,
    o19x2634, o19x3079] q19x3f5Part0000 q19x3f5Part0001 q19x3f5Part0002 q19x3f5Part0003)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0005 : Tree := (.leaf
    [o19x2762,o19x2712,o19x2764,o19x3079,o19x2752])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0006 : Tree := (.leaf [o19x2740,o19x2712,o19x2608])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0007 : Tree := (.leaf [o19x2762,o19x2712,o19x2764,o19x3079])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0008 : Tree := (.leaf [o19x2762,o19x2712,o19x2764])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0009 : Tree := (.split [o19x2634] q19x3f5Part0005
    q19x3f5Part0006 q19x3f5Part0007 q19x3f5Part0008)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0011 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0012 : Tree := (.leaf [o19x2761])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0013 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0014 : Tree := (.split
    [o19x2762,o19x2712,o19x2764,o19x3100,o19x3088,o19x2758,o19x3090] q19x3f5Part0010
    q19x3f5Part0011 q19x3f5Part0012 q19x3f5Part0013)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0015 : Tree := (.leaf [o19x2712,o19x3100,o19x3088])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0016 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0017 : Tree := (.leaf [o19x3001,o19x3100,o19x3088,o19x2737])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0018 : Tree := (.leaf [o19x3100,o19x3088,o19x2737])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0019 : Tree := (.split
    [o19x2762,o19x2764,o19x2634,o19x3090,o19x3106] q19x3f5Part0015 q19x3f5Part0016
    q19x3f5Part0017 q19x3f5Part0018)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0020 : Tree := (.split [o19x2691,
    o19x2738, o19x2739, o19x2696, o19x2697, o19x2565, o19x2730, o19x2649, o19x2569, o19x2772,
    o19x2570, o19x2890, o19x2699, o19x2749, o19x2607, o19x2609, o19x2716, o19x2658, o19x3077,
    o19x2756, o19x2741, o19x2722, o19x2734, o19x3107, o19x2753, o19x2735, o19x3095, o19x2630,
    o19x2760, o19x2746, o19x2708] q19x3f5Part0004 q19x3f5Part0009 q19x3f5Part0014
    q19x3f5Part0019)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0021 : Tree := (.leaf [o19x2643, o19x2753])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0022 : Tree := (.leaf [o19x2643,o19x3318])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0023 : Tree := (.leaf [o19x2764,o19x2753])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0024 : Tree := (.leaf [o19x2643,o19x2753,o19x3318])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0025 : Tree := (.split [o19x2740, o19x2749, o19x2608,
    o19x2722, o19x2734] q19x3f5Part0021 q19x3f5Part0022 q19x3f5Part0023 q19x3f5Part0024)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0026 : Tree := (.leaf [o19x2568,o19x2734])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0027 : Tree := (.leaf [o19x2660])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0028 : Tree := (.leaf [o19x2749,o19x3172,o19x2734,o19x2645])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0029 : Tree := (.leaf [o19x2660])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0030 : Tree := (.split
    [o19x2739,o19x2740,o19x2608,o19x2643,o19x3318,o19x2687] q19x3f5Part0026 q19x3f5Part0027
    q19x3f5Part0028 q19x3f5Part0029)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0031 : Tree := (.leaf [o19x2762])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0032 : Tree := (.leaf [o19x2740,o19x3172,o19x2643,o19x3318])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0033 : Tree := (.leaf [o19x2762,o19x3100,o19x3318,o19x3106])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0034 : Tree := (.leaf
    [o19x2762,o19x2740,o19x3172,o19x3318,o19x3319,o19x2640])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0035 : Tree := (.split
    [o19x2764,o19x2722,o19x2734,o19x2753,o19x2708] q19x3f5Part0031 q19x3f5Part0032
    q19x3f5Part0033 q19x3f5Part0034)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0036 : Tree := (.leaf [o19x2749, o19x2734])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0037 : Tree := (.leaf [o19x2660,o19x2815])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0038 : Tree := (.leaf [o19x2815,o19x2764,o19x2734])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0039 : Tree := (.leaf [o19x2660,o19x2815])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0040 : Tree := (.split [o19x2740, o19x2608, o19x3172,
    o19x2643, o19x3318, o19x2687, o19x2849, o19x2645] q19x3f5Part0036 q19x3f5Part0037
    q19x3f5Part0038 q19x3f5Part0039)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0041 : Tree := (.split [o19x2691, o19x2738, o19x2696,
    o19x2697, o19x2750, o19x2565, o19x2730, o19x2623,
   o19x2602, o19x2649, o19x2569, o19x2570, o19x2571, o19x2699, o19x2607, o19x2633, o19x2574,
   o19x2741, o19x2634, o19x2682, o19x2742, o19x2583, o19x2652, o19x2589, o19x2630] q19x3f5Part0025
    q19x3f5Part0030 q19x3f5Part0035 q19x3f5Part0040)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0042 : Tree := (.leaf [o19x2609, o19x2761, o19x2723,
   o19x3087, o19x2708])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0043 : Tree := (.leaf [o19x2738,o19x2609,o19x2708])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0044 : Tree := (.leaf [o19x3108,o19x3089,o19x3105])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0045 : Tree := (.leaf [o19x3087])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0046 : Tree := (.split [o19x3001, o19x2570, o19x2716,
    o19x2741,
   o19x3113, o19x3037, o19x2758, o19x2735, o19x2746] q19x3f5Part0042 q19x3f5Part0043
    q19x3f5Part0044 q19x3f5Part0045)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0047 : Tree := (.leaf [o19x3001,
   o19x2609, o19x2708])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0048 : Tree := (.leaf [o19x2623,o19x2708])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0049 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0050 : Tree := (.leaf [o19x2750])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0051 : Tree := (.split [o19x2738, o19x2570, o19x2716,
    o19x2741, o19x2735, o19x2842, o19x2746] q19x3f5Part0047 q19x3f5Part0048 q19x3f5Part0049
    q19x3f5Part0050)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0052 : Tree := (.leaf [o19x2761])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0053 : Tree := (.leaf [o19x2758])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0054 : Tree := (.leaf [o19x2761])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0055 : Tree := (.leaf [o19x2842])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0056 : Tree := (.split [o19x3001, o19x2570, o19x3137,
    o19x3112, o19x3108, o19x3113, o19x3037, o19x3089,
   o19x3111, o19x3105] q19x3f5Part0052 q19x3f5Part0053 q19x3f5Part0054 q19x3f5Part0055)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0057 : Tree := (.leaf [o19x2570,
   o19x3112, o19x3108])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0058 : Tree := (.leaf [o19x2679,o19x2738,o19x3155])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0059 : Tree := (.leaf [o19x2679,o19x3155])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0060 : Tree := (.leaf [o19x2679,o19x3155])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0061 : Tree := (.split [o19x3113, o19x3157, o19x3037,
    o19x2735, o19x3038, o19x2842, o19x3111] q19x3f5Part0057 q19x3f5Part0058 q19x3f5Part0059
    q19x3f5Part0060)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0062 : Tree := (.split [o19x2711, o19x2691, o19x2697,
    o19x2762, o19x2889, o19x2730, o19x2764, o19x2569,
   o19x3100, o19x3077, o19x3088, o19x2722, o19x3091, o19x2753, o19x3104, o19x3090, o19x3109,
   o19x2652, o19x3106, o19x3022, o19x2737] q19x3f5Part0046 q19x3f5Part0051 q19x3f5Part0056
    q19x3f5Part0061)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0063 : Tree := (.leaf [o19x2739, o19x2708])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0064 : Tree := (.leaf [o19x2679,o19x2815,o19x2565,o19x3155])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0065 : Tree := (.leaf [o19x2711,o19x2679,o19x3155])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0066 : Tree := (.leaf [o19x2679,o19x2815,o19x3330,o19x3155])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0067 : Tree := (.split [o19x2691, o19x2696, o19x2697,
    o19x2762,
   o19x2730, o19x2649, o19x2570, o19x3075, o19x2716, o19x3077, o19x2574, o19x3088, o19x2741,
   o19x3091, o19x3329, o19x2753, o19x3318, o19x3101, o19x3106] q19x3f5Part0063 q19x3f5Part0064
    q19x3f5Part0065 q19x3f5Part0066)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0068 : Tree := (.leaf [o19x2762, o19x2565, o19x2643])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0069 : Tree := (.leaf [o19x2660,o19x2623])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0070 : Tree := (.leaf [o19x2762,o19x3330])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0071 : Tree := (.leaf [o19x2660])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0072 : Tree := (.split [o19x2679, o19x2691, o19x2815,
    o19x2696, o19x2730, o19x2642, o19x2649, o19x3331,
   o19x3332, o19x3098, o19x2574, o19x2742, o19x3155] q19x3f5Part0068 q19x3f5Part0069
    q19x3f5Part0070 q19x3f5Part0071)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0073 : Tree := (.leaf [o19x2875,o19x2711,o19x2679])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0074 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0076 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0078 : Tree := (.split [o19x2875, o19x2679, o19x2815,
    o19x3032, o19x2642, o19x3330, o19x2913, o19x3133,
   o19x3099] q19x3f5Part0074 q19x3f5Part0075 q19x3f5Part0076 q19x3f5Part0077)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0079 : Tree := (.split [o19x2738, o19x2750, o19x2764,
    o19x3320, o19x3100, o19x2890, o19x2571, o19x2905,
   o19x2893, o19x2867, o19x3321, o19x3322, o19x3323, o19x3146, o19x2682, o19x3324, o19x3325,
   o19x3326, o19x2735, o19x3319, o19x2842, o19x2652, o19x2588, o19x2591, o19x3327, o19x2849,
   o19x2630, o19x2746, o19x3328, o19x2737] q19x3f5Part0067 q19x3f5Part0072 q19x3f5Part0073
    q19x3f5Part0078)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0080 : Tree := (.split [o19x2693, o19x2694, o19x2888,
    o19x2566, o19x2661, o19x2603, o19x2604,
    o19x3102, o19x2754, o19x3315, o19x2869, o19x3123, o19x2647, o19x2733, o19x2757, o19x3316,
    o19x2763, o19x2678, o19x2580, o19x2765, o19x3317, o19x2584, o19x3093, o19x2639, o19x3094,
    o19x2690, o19x2692, o19x3131, o19x2706, o19x2656, o19x3151, o19x3097] q19x3f5Part0020
    q19x3f5Part0041 q19x3f5Part0062 q19x3f5Part0079)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0081 : Tree := (.leaf [o19x2601, o19x2730, o19x2687])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0082 : Tree := (.leaf [o19x2590])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0083 : Tree := (.leaf [o19x2679,o19x2687])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0084 : Tree := (.leaf [o19x2679,o19x2590])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0085 : Tree := (.split [o19x2691, o19x2693, o19x2815,
    o19x2696,
   o19x2694, o19x2697, o19x2607, o19x2583] q19x3f5Part0081 q19x3f5Part0082 q19x3f5Part0083
    q19x3f5Part0084)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0086 : Tree := (.leaf [o19x2651])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0087 : Tree := (.leaf [o19x2681,o19x2644])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0088 : Tree := (.leaf [o19x2693,o19x2681])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0089 : Tree := (.leaf [o19x2693,o19x2681,o19x2644])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0090 : Tree := (.split [o19x2679, o19x2563, o19x2631,
    o19x2568, o19x2664, o19x2576, o19x2583, o19x2669,
   o19x2689, o19x2590, o19x2656] q19x3f5Part0086 q19x3f5Part0087 q19x3f5Part0088
    q19x3f5Part0089)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0091 : Tree := (.leaf [o19x2733])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0092 : Tree := (.leaf [o19x2957,o19x2913,o19x2659])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0093 : Tree := (.leaf [o19x2957,o19x2913,o19x2659])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0094 : Tree := (.leaf [o19x2957,o19x2913,o19x2659])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0095 : Tree := (.split
    [o19x2679,o19x2691,o19x2693,o19x2815,o19x2583] q19x3f5Part0091 q19x3f5Part0092
    q19x3f5Part0093 q19x3f5Part0094)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0096 : Tree := (.leaf [o19x2656])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0098 : Tree := (.leaf [o19x2656])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0099 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0100 : Tree := (.split [o19x2679, o19x2957, o19x2693,
    o19x2815, o19x2631, o19x2659, o19x2681, o19x2576] q19x3f5Part0096 q19x3f5Part0097
    q19x3f5Part0098 q19x3f5Part0099)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0101 : Tree := (.split [o19x2738, o19x2565, o19x2566,
    o19x2623,
   o19x2740, o19x2602, o19x2662, o19x2604, o19x2649, o19x2570, o19x2608, o19x2686, o19x3123,
   o19x2574, o19x2757, o19x2763, o19x2634, o19x2577, o19x2655, o19x2682, o19x2742, o19x2765,
   o19x2586, o19x2639, o19x3318, o19x2640, o19x2779, o19x2882, o19x3335, o19x3327, o19x2593,
   o19x2594, o19x2645, o19x2599, o19x2600] q19x3f5Part0085 q19x3f5Part0090 q19x3f5Part0095
    q19x3f5Part0100)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0102 : Tree := (.leaf [o19x2617])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0103 : Tree := (.leaf [o19x2617])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0104 : Tree := (.leaf [o19x2639])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0105 : Tree := (.leaf [o19x2617])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0106 : Tree := (.split [o19x2623, o19x2602, o19x2604,
    o19x2632,
   o19x2665] q19x3f5Part0102 q19x3f5Part0103 q19x3f5Part0104 q19x3f5Part0105)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0107 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0108 : Tree := (.leaf [o19x2693])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0109 : Tree := (.leaf [o19x3187,o19x2632])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0110 : Tree := (.leaf [o19x2693,o19x3187])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0111 : Tree := (.leaf [o19x2693,o19x3187])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0112 : Tree := (.split [o19x2957,o19x2623,o19x2602,o19x2604]
    q19x3f5Part0108 q19x3f5Part0109 q19x3f5Part0110 q19x3f5Part0111)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0113 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0114 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0115 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0116 : Tree := (.leaf [o19x2562])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0117 : Tree := (.split [o19x2875,o19x3187,o19x2632]
    q19x3f5Part0113 q19x3f5Part0114 q19x3f5Part0115 q19x3f5Part0116)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0118 : Tree := (.split [o19x2679, o19x2738, o19x2815,
    o19x2885, o19x2567, o19x2662, o19x2568, o19x2570,
   o19x2664, o19x2890, o19x2699, o19x2574, o19x3171, o19x3086, o19x2681, o19x2682, o19x3028,
   o19x3110, o19x3259, o19x2636, o19x2669, o19x2689, o19x2904, o19x2644, o19x2779, o19x2882,
   o19x3336, o19x3335, o19x2593, o19x3190] q19x3f5Part0106 q19x3f5Part0107 q19x3f5Part0112
    q19x3f5Part0117)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0119 : Tree := (.leaf [o19x2696, o19x2623])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0120 : Tree := (.leaf [o19x2623,o19x3098])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0121 : Tree := (.leaf [o19x3338])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0122 : Tree := (.leaf [o19x3338])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0123 : Tree := (.split [o19x2740, o19x2861, o19x2604,
    o19x2699, o19x2574,
   o19x2757, o19x2639, o19x2882, o19x2656] q19x3f5Part0119 q19x3f5Part0120 q19x3f5Part0121
    q19x3f5Part0122)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0124 : Tree := (.leaf [o19x2639])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0125 : Tree := (.leaf [o19x3187])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0126 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0127 : Tree := (.leaf [o19x3187])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0128 : Tree := (.split [o19x2740, o19x2604, o19x2699,
    o19x2574, o19x3230, o19x3338, o19x2904, o19x2644,
   o19x2882] q19x3f5Part0124 q19x3f5Part0125 q19x3f5Part0126 q19x3f5Part0127)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0129 : Tree := (.leaf [o19x2699,o19x2656])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0130 : Tree := (.leaf [o19x2699])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0131 : Tree := (.leaf [o19x3133,o19x2656])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0132 : Tree := (.leaf [o19x3133])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0133 : Tree := (.split
    [o19x2875,o19x3032,o19x2764,o19x2604,o19x2754,o19x3146] q19x3f5Part0129 q19x3f5Part0130
    q19x3f5Part0131 q19x3f5Part0132)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0134 : Tree := (.leaf [o19x2875, o19x2574])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0135 : Tree := (.leaf [o19x2740,o19x2604,o19x2574,o19x2904])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0136 : Tree := (.leaf [o19x2875,o19x2764,o19x2574,o19x2904])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0137 : Tree := (.leaf [o19x2875,o19x2749,o19x3191,o19x2904])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0138 : Tree := (.split [o19x2861, o19x3187, o19x2892,
    o19x2699, o19x3339, o19x3188, o19x3338, o19x3340] q19x3f5Part0134 q19x3f5Part0135
    q19x3f5Part0136 q19x3f5Part0137)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0139 : Tree := (.split [o19x2679, o19x2957, o19x2693,
    o19x2738, o19x2815, o19x2662, o19x3102, o19x2664,
   o19x2890, o19x2913, o19x2659, o19x2828, o19x2763, o19x2655, o19x2682, o19x3252, o19x3337,
   o19x3317, o19x2689, o19x3099] q19x3f5Part0123 q19x3f5Part0128 q19x3f5Part0133
    q19x3f5Part0138)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0140 : Tree := (.leaf [o19x2604])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0141 : Tree := (.leaf [o19x2875,o19x3188])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0142 : Tree := (.leaf [o19x2604])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0143 : Tree := (.leaf [o19x2875,o19x3188])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0144 : Tree := (.split [o19x2740, o19x3102, o19x2890,
    o19x2574, o19x2682] q19x3f5Part0140 q19x3f5Part0141 q19x3f5Part0142 q19x3f5Part0143)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0145 : Tree := (.leaf [o19x2890])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0146 : Tree := (.leaf [o19x2738,o19x2876])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0147 : Tree := (.leaf [o19x2738])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0148 : Tree := (.leaf [o19x2876,o19x2632])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0149 : Tree := (.split [o19x2875,o19x3188,o19x3176,o19x3191]
    q19x3f5Part0145 q19x3f5Part0146 q19x3f5Part0147 q19x3f5Part0148)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0150 : Tree := (.leaf [o19x2740,o19x2890,o19x2574])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0151 : Tree := (.leaf [o19x2875,o19x2890,o19x3191])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0152 : Tree := (.leaf [o19x2875,o19x2890,o19x2749,o19x3191])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0153 : Tree := (.leaf [o19x2875,o19x2890,o19x2749,o19x3191])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0154 : Tree := (.split
    [o19x2738,o19x3188,o19x3147,o19x3337,o19x3341] q19x3f5Part0150 q19x3f5Part0151
    q19x3f5Part0152 q19x3f5Part0153)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0155 : Tree := (.leaf [o19x2738])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0156 : Tree := (.leaf [o19x2876])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0157 : Tree := (.leaf [o19x2738,o19x2876,o19x2749])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0158 : Tree := (.leaf [o19x2876,o19x2890,o19x2749])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0159 : Tree := (.split [o19x2875,o19x3188,o19x3176,o19x3191]
    q19x3f5Part0155 q19x3f5Part0156 q19x3f5Part0157 q19x3f5Part0158)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0160 : Tree := (.split [o19x2679, o19x2957, o19x2693,
    o19x2815, o19x2885, o19x3187, o19x2662, o19x2664,
   o19x2699, o19x2659, o19x3339, o19x3230, o19x2828, o19x2763, o19x2681, o19x3110, o19x3338,
   o19x3174, o19x2906, o19x3175, o19x3094, o19x2689, o19x2904, o19x2644, o19x3222, o19x2882,
   o19x3190] q19x3f5Part0144 q19x3f5Part0149 q19x3f5Part0154 q19x3f5Part0159)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0161 : Tree := (.split [o19x2660, o19x2680, o19x2750,
    o19x2642, o19x2661, o19x2571, o19x3332, o19x2766,
   o19x2893, o19x2572, o19x2867, o19x2666, o19x2719, o19x2647, o19x3321, o19x2721, o19x2741,
   o19x3172, o19x2667, o19x3322, o19x2678, o19x2635, o19x3148, o19x3333, o19x3155, o19x2670,
   o19x3093, o19x3334, o19x3199, o19x2638, o19x3109, o19x2672, o19x2914, o19x2683, o19x2588,
   o19x2589, o19x2591, o19x2883, o19x2598] q19x3f5Part0101 q19x3f5Part0118 q19x3f5Part0139
    q19x3f5Part0160)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0162 : Tree := (.leaf [o19x3001, o19x3145])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0163 : Tree := (.leaf [o19x3102,o19x3145,o19x3155])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0164 : Tree := (.leaf [o19x3145,o19x2963,o19x3155])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0165 : Tree := (.leaf [o19x3102,o19x3145,o19x2963,o19x3155])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0166 : Tree := (.split [o19x2691, o19x2722, o19x3317,
   o19x3093, o19x3094] q19x3f5Part0162 q19x3f5Part0163 q19x3f5Part0164 q19x3f5Part0165)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0167 : Tree := (.leaf [o19x2691,
   o19x3320, o19x3145])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0168 : Tree := (.leaf [o19x2875])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0169 : Tree := (.leaf [o19x3145,o19x2963,o19x3057])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0170 : Tree := (.leaf [o19x2875])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0171 : Tree := (.split [o19x3344, o19x3102, o19x2890,
    o19x2722, o19x3155, o19x3317, o19x2690] q19x3f5Part0167 q19x3f5Part0168 q19x3f5Part0169
    q19x3f5Part0170)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0172 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0173 : Tree := (.leaf [o19x3102])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0175 : Tree := (.leaf [o19x2826])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0176 : Tree := (.split
    [o19x3344,o19x3152,o19x2722,o19x2963,o19x3155,o19x3057,o19x2690] q19x3f5Part0172
    q19x3f5Part0173 q19x3f5Part0174 q19x3f5Part0175)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0177 : Tree := (.leaf [o19x2722,
   o19x2690])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0178 : Tree := (.leaf [o19x2875])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0179 : Tree := (.leaf [o19x2826,o19x2690])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0180 : Tree := (.leaf [o19x2875])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0181 : Tree := (.split [o19x3344, o19x3102, o19x3152,
    o19x2890, o19x2963, o19x3155, o19x3057] q19x3f5Part0177 q19x3f5Part0178 q19x3f5Part0179
    q19x3f5Part0180)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0182 : Tree := (.split [o19x2711, o19x2693,
   o19x2764, o19x2603, o19x2604, o19x3100, o19x3077, o19x3123, o19x3120, o19x3091, o19x3144,
   o19x3126, o19x3037, o19x3104, o19x3038, o19x2672] q19x3f5Part0166 q19x3f5Part0171
    q19x3f5Part0176 q19x3f5Part0181)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0183 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0184 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0185 : Tree := (.leaf [o19x2738])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0187 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0188 : Tree := (.split
    [o19x2664,o19x2571,o19x2754,o19x2647,o19x3346,o19x2591] q19x3f5Part0184 q19x3f5Part0185
    q19x3f5Part0186 q19x3f5Part0187)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0189 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0190 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0191 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0192 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0193 : Tree := (.split
    [o19x3075,o19x2754,o19x2864,o19x2896,o19x3077] q19x3f5Part0189 q19x3f5Part0190
    q19x3f5Part0191 q19x3f5Part0192)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0194 : Tree := (.leaf [o19x2754,o19x3346])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0195 : Tree := (.leaf [o19x3346])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0197 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0198 : Tree := (.split [o19x2664,o19x2896,o19x2904]
    q19x3f5Part0194 q19x3f5Part0195 q19x3f5Part0196 q19x3f5Part0197)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0199 : Tree := (.split [o19x2875, o19x2693, o19x2642,
    o19x2764, o19x2603, o19x2604, o19x2890, o19x3123,
   o19x2573, o19x2828, o19x2578, o19x2906, o19x2652, o19x3345, o19x3327, o19x3131] q19x3f5Part0183
    q19x3f5Part0188 q19x3f5Part0193 q19x3f5Part0198)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0200 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0201 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0202 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0203 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0204 : Tree := (.split [o19x2711, o19x2884, o19x2764]
    q19x3f5Part0200 q19x3f5Part0201 q19x3f5Part0202 q19x3f5Part0203)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0205 : Tree := (.leaf [o19x2875,o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0206 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0207 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0208 : Tree := (.split [o19x2604, o19x3344, o19x3100,
    o19x3152, o19x2796, o19x2864, o19x2749, o19x3092,
   o19x2895, o19x2896, o19x2826, o19x3077, o19x3123, o19x2827, o19x3052, o19x2763, o19x2829,
   o19x3108, o19x2963, o19x3120, o19x3124, o19x3153, o19x3035, o19x3103, o19x2836, o19x3155,
   o19x3057, o19x2839, o19x2910, o19x2801, o19x3347, o19x2906, o19x3126, o19x3348, o19x2639,
   o19x3104, o19x3090, o19x3038, o19x3349, o19x2807, o19x3350, o19x3130, o19x3131, o19x2873,
   o19x3351] q19x3f5Part0204 q19x3f5Part0205 q19x3f5Part0206 q19x3f5Part0207)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0209 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0210 : Tree := (.leaf [o19x2693,o19x3077,o19x2652])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0211 : Tree := (.leaf [o19x2711])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0212 : Tree := (.leaf [o19x2693,o19x2652,o19x2873])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0213 : Tree := (.split [o19x3052, o19x3120, o19x2801,
    o19x3130, o19x3131] q19x3f5Part0209 q19x3f5Part0210 q19x3f5Part0211 q19x3f5Part0212)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0214 : Tree := (.leaf [o19x2664])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0215 : Tree := (.leaf [o19x2664])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0216 : Tree := (.leaf [o19x3052,o19x3120])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0217 : Tree := (.leaf [o19x2664])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0218 : Tree := (.split [o19x2693,o19x2652] q19x3f5Part0214
    q19x3f5Part0215 q19x3f5Part0216 q19x3f5Part0217)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0219 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0220 : Tree := (.leaf [o19x3052,o19x2873])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0221 : Tree := (.leaf [o19x3052])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0222 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0223 : Tree := (.leaf [o19x2814])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0224 : Tree := (.split [o19x2693,o19x2817,o19x2821,o19x3352]
    q19x3f5Part0220 q19x3f5Part0221 q19x3f5Part0222 q19x3f5Part0223)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0225 : Tree := (.split [o19x2875, o19x2764, o19x2818,
    o19x2890, o19x2796, o19x2864, o19x2896, o19x2827,
   o19x2828, o19x3145, o19x2901, o19x2910, o19x2906, o19x3126, o19x3038, o19x2904, o19x3350]
    q19x3f5Part0213 q19x3f5Part0218 q19x3f5Part0219 q19x3f5Part0224)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0226 : Tree := (.split [o19x2679, o19x2762, o19x2889,
    o19x3032, o19x2566, o19x2861, o19x2913, o19x2686,
   o19x3088, o19x3323, o19x3146, o19x3147, o19x2834, o19x3148, o19x3116, o19x2837, o19x3110,
   o19x3326, o19x2670, o19x2880, o19x3109, o19x2842, o19x3111, o19x2914, o19x3080, o19x3082,
   o19x3342, o19x2630, o19x3133, o19x3099, o19x2912, o19x3343] q19x3f5Part0182 q19x3f5Part0199
    q19x3f5Part0208 q19x3f5Part0225)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0227 : Tree := (.leaf [o19x2738, o19x2754, o19x3053])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0228 : Tree := (.leaf [o19x2738])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0229 : Tree := (.leaf [o19x3053])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0230 : Tree := (.leaf [o19x3053])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0231 : Tree := (.split [o19x2815, o19x2661, o19x2603,
    o19x2604, o19x2647, o19x3146, o19x3082,
   o19x2591, o19x3133] q19x3f5Part0227 q19x3f5Part0228 q19x3f5Part0229 q19x3f5Part0230)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0232 : Tree := (.leaf [o19x3339, o19x3133])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0233 : Tree := (.leaf [o19x3187,o19x3339,o19x3357])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0234 : Tree := (.leaf [o19x2898,o19x3053])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0235 : Tree := (.leaf [o19x3187,o19x2898,o19x3357])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0236 : Tree := (.split [o19x2815, o19x2661, o19x2603,
    o19x2666, o19x2647, o19x2667, o19x3356, o19x3245,
   o19x2591] q19x3f5Part0232 q19x3f5Part0233 q19x3f5Part0234 q19x3f5Part0235)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0237 : Tree := (.leaf [o19x2815,
   o19x2603, o19x3346, o19x3358])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0238 : Tree := (.leaf [o19x2815,o19x2603,o19x3346,o19x3358])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0239 : Tree := (.leaf [o19x2757,o19x3145,o19x3358,o19x2851])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0240 : Tree := (.leaf
    [o19x2815,o19x2898,o19x3200,o19x3358,o19x2591])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0241 : Tree := (.split [o19x2818, o19x2826, o19x3053,
    o19x3146, o19x2880, o19x3342, o19x3133] q19x3f5Part0237 q19x3f5Part0238 q19x3f5Part0239
    q19x3f5Part0240)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0242 : Tree := (.leaf [o19x3346])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0243 : Tree := (.leaf [o19x2961,o19x3346])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0244 : Tree := (.leaf [o19x2961])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0245 : Tree := (.leaf [o19x2878,o19x2846])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0246 : Tree := (.split [o19x2815, o19x2818, o19x2891,
    o19x2826, o19x2898, o19x3053, o19x3245, o19x3358,
   o19x2591] q19x3f5Part0242 q19x3f5Part0243 q19x3f5Part0244 q19x3f5Part0245)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0247 : Tree := (.split [o19x2679,
   o19x2566, o19x2861, o19x2573, o19x3172, o19x2842, o19x2652, o19x2914, o19x3354, o19x2847,
   o19x3355] q19x3f5Part0231 q19x3f5Part0236 q19x3f5Part0241 q19x3f5Part0246)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0248 : Tree := (.leaf [o19x2571])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0249 : Tree := (.leaf [o19x2571])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0250 : Tree := (.leaf [o19x2571])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0251 : Tree := (.leaf [o19x2671])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0252 : Tree := (.split [o19x2661, o19x3339, o19x2647,
    o19x3175, o19x2591] q19x3f5Part0248 q19x3f5Part0249 q19x3f5Part0250 q19x3f5Part0251)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0253 : Tree := (.leaf
    [o19x2661,o19x2776,o19x2647,o19x3175,o19x2671,o19x2591])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0254 : Tree := (.leaf [o19x2661,o19x2591])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0255 : Tree := (.leaf [o19x2661,o19x2591])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0256 : Tree := (.leaf [o19x2591])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0257 : Tree := (.leaf [o19x2628])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0258 : Tree := (.split [o19x2878,o19x2671,o19x2846]
    q19x3f5Part0254 q19x3f5Part0255 q19x3f5Part0256 q19x3f5Part0257)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0259 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0260 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0261 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0262 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0263 : Tree := (.split [o19x2878,o19x2628,o19x2671,o19x2846]
    q19x3f5Part0259 q19x3f5Part0260 q19x3f5Part0261 q19x3f5Part0262)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0264 : Tree := (.split [o19x2679, o19x2815, o19x2861,
    o19x2891, o19x3359, o19x2755, o19x2573, o19x2898,
   o19x3188, o19x3172, o19x2577, o19x3189, o19x3237, o19x2914, o19x3222, o19x2935] q19x3f5Part0252
    q19x3f5Part0253 q19x3f5Part0258 q19x3f5Part0263)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0265 : Tree := (.leaf [o19x2757])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0266 : Tree := (.leaf [o19x2898,o19x2847])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0267 : Tree := (.leaf [o19x2762])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0268 : Tree := (.leaf [o19x2815,o19x2817,o19x2898])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0269 : Tree := (.split [o19x2573, o19x3145, o19x3146]
    q19x3f5Part0265 q19x3f5Part0266 q19x3f5Part0267 q19x3f5Part0268)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0270 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0271 : Tree := (.leaf [o19x2878,o19x2846])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0272 : Tree := (.leaf [o19x2878,o19x2846])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0273 : Tree := (.leaf [o19x2878,o19x2846])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0274 : Tree := (.split
    [o19x2815,o19x2961,o19x2891,o19x2573,o19x2898] q19x3f5Part0270 q19x3f5Part0271
    q19x3f5Part0272 q19x3f5Part0273)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0275 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0276 : Tree := (.leaf [o19x2815,o19x2878,o19x2846])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0277 : Tree := (.leaf [o19x2815])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0278 : Tree := (.leaf [o19x2815,o19x2878,o19x2846])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0279 : Tree := (.split
    [o19x2817,o19x2898,o19x2829,o19x3146,o19x3126,o19x2843] q19x3f5Part0275 q19x3f5Part0276
    q19x3f5Part0277 q19x3f5Part0278)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0280 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0281 : Tree := (.leaf [o19x2891])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0282 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0283 : Tree := (.leaf [o19x2891])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0284 : Tree := (.split
    [o19x2815,o19x2817,o19x2878,o19x3359,o19x2898,o19x2846] q19x3f5Part0280 q19x3f5Part0281
    q19x3f5Part0282 q19x3f5Part0283)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0285 : Tree := (.split [o19x2679, o19x2566, o19x2861,
    o19x2818, o19x2826, o19x2963, o19x3232, o19x3053,
   o19x3360, o19x3200, o19x2880, o19x2671, o19x2914, o19x3358, o19x3342, o19x3133, o19x2851]
    q19x3f5Part0269 q19x3f5Part0274 q19x3f5Part0279 q19x3f5Part0284)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0286 : Tree := (.leaf [o19x3133])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0287 : Tree := (.leaf [o19x2628])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0288 : Tree := (.leaf [o19x3133])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0289 : Tree := (.leaf [o19x3133])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0290 : Tree := (.split [o19x2679, o19x2861,
   o19x2914] q19x3f5Part0286 q19x3f5Part0287 q19x3f5Part0288 q19x3f5Part0289)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0291 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0292 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0293 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0294 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0295 : Tree := (.split [o19x2679,o19x2876,o19x2861,o19x2628]
    q19x3f5Part0291 q19x3f5Part0292 q19x3f5Part0293 q19x3f5Part0294)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0296 : Tree := (.leaf [o19x3133])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0297 : Tree := (.leaf [o19x3133])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0298 : Tree := (.leaf [o19x3133])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0299 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0300 : Tree := (.split [o19x2817,o19x2861,o19x3053]
    q19x3f5Part0296 q19x3f5Part0297 q19x3f5Part0298 q19x3f5Part0299)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0301 : Tree := (.leaf [o19x2861])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0302 : Tree := (.leaf [o19x2679,o19x2628])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0303 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0304 : Tree := (.leaf [o19x2628])
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0305 : Tree := (.split [o19x2876,o19x2817,o19x2905]
    q19x3f5Part0301 q19x3f5Part0302 q19x3f5Part0303 q19x3f5Part0304)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0306 : Tree := (.split [o19x2815, o19x2885, o19x2878,
    o19x2764, o19x2792, o19x2818, o19x2961, o19x2891,
   o19x2929, o19x2822, o19x2893, o19x2824, o19x2755, o19x2826, o19x2898, o19x2831, o19x2577,
   o19x2671, o19x2641, o19x3361, o19x2846, o19x2854, o19x3219] q19x3f5Part0290 q19x3f5Part0295
    q19x3f5Part0300 q19x3f5Part0305)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0307 : Tree := (.split [o19x2875, o19x2693, o19x2694,
    o19x2750, o19x2888, o19x2889, o19x2642, o19x2664,
   o19x2890, o19x2892, o19x2913, o19x2749, o19x2896, o19x2719, o19x2741, o19x2828, o19x2901,
   o19x2902, o19x2906, o19x2879, o19x3353, o19x2904, o19x3327, o19x3099, o19x2912, o19x3182,
   o19x3224, o19x2674, o19x3151, o19x3328, o19x2855, o19x2685, o19x3211] q19x3f5Part0247
    q19x3f5Part0264 q19x3f5Part0285 q19x3f5Part0306)
/-- Generated certificate helper. -/
noncomputable def q19x3f5Part0308 : Tree := (.split [] q19x3f5Part0080 q19x3f5Part0161
    q19x3f5Part0226 q19x3f5Part0307)

/-- Generated certificate tree. -/
noncomputable def q19x3f5 : Tree := q19x3f5Part0308
theorem okq19x3f5 : (covered 19 dirs19 (1, 2, 4) (0, 0, -1) (1, 1, 0) q19x3f5 |||
  (sunMask% [
      "1404z10/101z31/4z46/24z80/8z12/148z12/200001z18/804000000322z14/91040000004z37",
      "/42000000008z19/1bz17/16030002z85/10000000008z92/8z54/8z42/4z68/8z189/2z696/82",
      "04z10/408z44/102z17/4400001z69/22z16/160300024z327/4000002z19/91z19/1180000c00",
      "1z15/2z117/8z24/808z13/40400008z14/586400000c12z13/25902400002000080000000422z",
      "24/800000000080000000001z10/2z15/1z67/109z481/cz46/30010400000080000800cz74/22",
      "z15/101603z607/1z210/"]))
  =
  (sunMask% [
      "g4275/"])
  := by
  rw [← fastCovered_eq masks19_checked]
  decide +kernel

end Sun273568.Triples
