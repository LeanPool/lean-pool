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


/-- Subdivision tree `q29x2f4` for the tripleq29x2face4 case. -/
noncomputable def q29x2f4_part_0000 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0001 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0003 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0004 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0005 : Tree := (.split [o29x2556] q29x2f4_part_0001
    q29x2f4_part_0002 q29x2f4_part_0003 q29x2f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0006 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0007 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0008 : Tree := (.split [o29x2510, o29x2453, o29x2513,
    o29x2517, o29x2518, o29x2653, o29x2456,
    o29x2521, o29x2523, o29x2774, o29x2465, o29x2526, o29x2534, o29x3027, o29x3165, o29x2555,
    o29x2544] q29x2f4_part_0000 q29x2f4_part_0005 q29x2f4_part_0006 q29x2f4_part_0007)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0009 : Tree := (.leaf [o29x2534])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0011 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0012 : Tree := (.leaf [o29x3044,o29x3405])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0013 : Tree := (.split [o29x2536, o29x2639] q29x2f4_part_0009
    q29x2f4_part_0010 q29x2f4_part_0011 q29x2f4_part_0012)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0014 : Tree := (.leaf [o29x2639])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0015 : Tree := (.leaf [o29x2949])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0016 : Tree := (.leaf [o29x2639])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0017 : Tree := (.leaf [o29x2639])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0018 : Tree := (.split [o29x3405,o29x2648,o29x2647,o29x2646]
    q29x2f4_part_0014 q29x2f4_part_0015 q29x2f4_part_0016 q29x2f4_part_0017)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0019 : Tree := (.leaf [o29x3044,o29x3447])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0020 : Tree := (.leaf [o29x3044,o29x3405])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0021 : Tree := (.split [o29x2510, o29x2453, o29x2559,
    o29x2643, o29x2517, o29x2518, o29x2653, o29x2456,
   o29x2521, o29x2523, o29x2461, o29x2526, o29x2944, o29x2556, o29x3630, o29x2484, o29x3165,
   o29x2555, o29x2582] q29x2f4_part_0013 q29x2f4_part_0018 q29x2f4_part_0019 q29x2f4_part_0020)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0022 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0023 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0024 : Tree := (.leaf [o29x3633])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0025 : Tree := (.leaf [o29x3633])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0026 : Tree := (.split [o29x2510, o29x2546,
   o29x2513, o29x2518, o29x2456, o29x2985] q29x2f4_part_0022 q29x2f4_part_0023 q29x2f4_part_0024
    q29x2f4_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0027 : Tree := (.leaf
    [o29x2510,o29x2453,o29x2518,o29x2870,o29x2456,o29x2523,o29x2526])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0028 : Tree := (.leaf [o29x2546, o29x2456])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0029 : Tree := (.leaf [o29x2510,o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0030 : Tree := (.leaf [o29x2546,o29x3004])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0031 : Tree := (.leaf [o29x3263,o29x3634])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0032 : Tree := (.split [o29x2513, o29x3047, o29x3315,
    o29x3454, o29x3444, o29x3424, o29x2534, o29x3456] q29x2f4_part_0028 q29x2f4_part_0029
    q29x2f4_part_0030 q29x2f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0033 : Tree := (.leaf [o29x2510, o29x2870, o29x2523])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0034 : Tree := (.leaf [o29x2510,o29x2870,o29x2523])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0035 : Tree := (.leaf [o29x3315,o29x3329,o29x3456])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0036 : Tree := (.leaf [o29x2510,o29x3405,o29x3456])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0037 : Tree := (.split [o29x3047, o29x2983, o29x2518,
    o29x2456, o29x3263, o29x3076, o29x2526, o29x3424,
   o29x3553] q29x2f4_part_0033 q29x2f4_part_0034 q29x2f4_part_0035 q29x2f4_part_0036)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0038 : Tree := (.split [o29x3044, o29x2972, o29x3048,
    o29x3374, o29x2521, o29x2988, o29x3351, o29x3461,
   o29x3304, o29x3447, o29x2997, o29x3379, o29x2533, o29x3511, o29x3427, o29x3631, o29x3457,
   o29x3165, o29x3061, o29x2639, o29x2620, o29x3632, o29x2830] q29x2f4_part_0026 q29x2f4_part_0027
    q29x2f4_part_0032 q29x2f4_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0039 : Tree := (.leaf [o29x2453,
   o29x3374])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0040 : Tree := (.leaf [o29x2453,o29x3047])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0041 : Tree := (.leaf [o29x3374,o29x3538,o29x2830])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0042 : Tree := (.leaf [o29x2740,o29x3047])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0043 : Tree := (.split [o29x2510, o29x3044, o29x3048,
    o29x2982, o29x2517, o29x2870, o29x2653, o29x2946,
   o29x2521, o29x2523, o29x3351, o29x3405, o29x2526, o29x3447, o29x3553, o29x3056, o29x2723,
   o29x3142, o29x3511, o29x3635, o29x3636, o29x2726, o29x2639, o29x3368] q29x2f4_part_0039
    q29x2f4_part_0040 q29x2f4_part_0041 q29x2f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0044 : Tree := (.split [o29x2553, o29x2511, o29x3452,
    o29x2514, o29x2454, o29x3173, o29x2516,
    o29x2637, o29x2762, o29x2594, o29x2974, o29x2640, o29x2975, o29x3443, o29x3174, o29x2525,
    o29x3625, o29x3264, o29x2527, o29x2528, o29x3626, o29x2531, o29x2856, o29x2932, o29x2702,
    o29x2535, o29x3120, o29x3616, o29x2477, o29x3627, o29x3007, o29x3383, o29x2537, o29x2644,
    o29x2645, o29x2945, o29x2500, o29x3628, o29x2621, o29x2766, o29x3629, o29x3143, o29x3482,
    o29x3522] q29x2f4_part_0008 q29x2f4_part_0021 q29x2f4_part_0038 q29x2f4_part_0043)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0045 : Tree := (.leaf [o29x2555])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0046 : Tree := (.leaf [o29x2948])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0047 : Tree := (.leaf [o29x2948])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0048 : Tree := (.leaf [o29x2948])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0049 : Tree := (.split [o29x3120, o29x2480, o29x2648,
    o29x2647] q29x2f4_part_0045 q29x2f4_part_0046 q29x2f4_part_0047 q29x2f4_part_0048)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0051 : Tree := (.leaf [o29x2736])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0052 : Tree := (.leaf [o29x3177,o29x3120])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0053 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0054 : Tree := (.split [o29x2948,o29x2612] q29x2f4_part_0050
    q29x2f4_part_0051 q29x2f4_part_0052 q29x2f4_part_0053)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0055 : Tree := (.leaf [o29x3177,o29x3120])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0056 : Tree := (.leaf [o29x3177,o29x3553])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0057 : Tree := (.split [o29x2553, o29x2511, o29x2514,
    o29x2516, o29x2762, o29x2652, o29x2947, o29x2653,
   o29x2456, o29x2523, o29x2461, o29x2531, o29x2951, o29x2471, o29x2477, o29x2482, o29x2949,
   o29x3384, o29x2621] q29x2f4_part_0049 q29x2f4_part_0054 q29x2f4_part_0055 q29x2f4_part_0056)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0059 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0060 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0061 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0062 : Tree := (.split [o29x2951] q29x2f4_part_0058
    q29x2f4_part_0059 q29x2f4_part_0060 q29x2f4_part_0061)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0063 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0064 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0065 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0066 : Tree := (.split [o29x2553, o29x2511, o29x2650,
    o29x2762, o29x2652, o29x2947, o29x2653, o29x2854,
   o29x2523, o29x2461, o29x2736, o29x2930, o29x2471, o29x2750, o29x2949, o29x3384, o29x3359]
    q29x2f4_part_0062 q29x2f4_part_0063 q29x2f4_part_0064 q29x2f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0067 : Tree := (.leaf [o29x2511,
   o29x2979])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0068 : Tree := (.leaf [o29x2511,o29x3105])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0069 : Tree := (.leaf [o29x2979,o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0070 : Tree := (.leaf [o29x3105,o29x3426,o29x2673])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0071 : Tree := (.split [o29x2553, o29x3044, o29x3173,
    o29x3072, o29x2762, o29x2947, o29x2653, o29x3263,
   o29x2695, o29x2523, o29x2640, o29x3264, o29x3447, o29x3553, o29x2471, o29x3120, o29x2999,
   o29x2568, o29x2948, o29x3635, o29x2725, o29x3011, o29x3641, o29x3642] q29x2f4_part_0067
    q29x2f4_part_0068 q29x2f4_part_0069 q29x2f4_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0072 : Tree := (.leaf [o29x2553, o29x2511,
   o29x2652, o29x2653, o29x2695, o29x2461, o29x2471])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0073 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0074 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0075 : Tree := (.leaf [o29x3644])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0076 : Tree := (.leaf [o29x3644])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0077 : Tree := (.split
    [o29x2553,o29x2767,o29x2650,o29x2652,o29x2461,o29x3210] q29x2f4_part_0073 q29x2f4_part_0074
    q29x2f4_part_0075 q29x2f4_part_0076)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0078 : Tree := (.leaf [o29x2553, o29x2653, o29x2695])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0079 : Tree := (.leaf [o29x2553,o29x2653,o29x2695])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0080 : Tree := (.leaf [o29x2553,o29x3120,o29x3561])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0081 : Tree := (.leaf [o29x2981,o29x3233,o29x3561])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0082 : Tree := (.split [o29x2979, o29x3109, o29x2652,
    o29x3050, o29x3351, o29x2461, o29x3530, o29x3447,
   o29x2471] q29x2f4_part_0078 q29x2f4_part_0079 q29x2f4_part_0080 q29x2f4_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0083 : Tree := (.leaf [o29x2553, o29x2767])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0084 : Tree := (.leaf [o29x2767,o29x2461])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0085 : Tree := (.leaf [o29x3351,o29x2725])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0086 : Tree := (.leaf [o29x2767,o29x3225])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0087 : Tree := (.split [o29x2979, o29x2650, o29x2981,
    o29x3558, o29x2736, o29x3551, o29x3530, o29x3561] q29x2f4_part_0083 q29x2f4_part_0084
    q29x2f4_part_0085 q29x2f4_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0088 : Tree := (.split [o29x3044, o29x2512, o29x3173,
    o29x2947, o29x3262, o29x3263, o29x3565, o29x3105,
   o29x3110, o29x3234, o29x2806, o29x3553, o29x3055, o29x2948, o29x2969, o29x2843, o29x3384,
   o29x3396, o29x3011, o29x3643, o29x2673, o29x3539, o29x3562] q29x2f4_part_0072 q29x2f4_part_0077
    q29x2f4_part_0082 q29x2f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0089 : Tree := (.split [o29x2510, o29x2453, o29x3453,
    o29x2559, o29x3048, o29x2636, o29x2554, o29x2643,
   o29x2517, o29x2946, o29x3550, o29x2520, o29x3052, o29x2721, o29x2524, o29x2753, o29x2466,
   o29x3405, o29x2838, o29x2565, o29x2971, o29x2943, o29x2944, o29x3637, o29x2977, o29x3056,
   o29x3638, o29x3515, o29x3630, o29x2484, o29x2572, o29x2649, o29x2537, o29x2644, o29x3622,
   o29x3401, o29x3583, o29x3639, o29x2945, o29x2500, o29x3365, o29x3167, o29x2582, o29x3640]
    q29x2f4_part_0057 q29x2f4_part_0066 q29x2f4_part_0071 q29x2f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0090 : Tree := (.leaf [o29x2546, o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0091 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0092 : Tree := (.leaf [o29x2546,o29x2868])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0093 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0094 : Tree := (.split [o29x3045, o29x3315,
   o29x3329, o29x3316, o29x2534, o29x3057, o29x3363] q29x2f4_part_0090 q29x2f4_part_0091
    q29x2f4_part_0092 q29x2f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0095 : Tree := (.leaf [o29x3045,
   o29x3329])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0097 : Tree := (.leaf [o29x3045,o29x3329])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0098 : Tree := (.leaf [o29x3045,o29x2993,o29x3200])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0099 : Tree := (.split [o29x2510, o29x2594, o29x2946,
    o29x3316, o29x3405, o29x3456, o29x3653] q29x2f4_part_0095 q29x2f4_part_0096 q29x2f4_part_0097
    q29x2f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0100 : Tree := (.leaf [o29x2545,o29x2989,o29x2990,o29x3116])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0101 : Tree := (.leaf [o29x2545,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0102 : Tree := (.split [o29x3338, o29x2972, o29x3452,
    o29x2634, o29x3072, o29x2637, o29x2455,
   o29x2585, o29x3454, o29x2521, o29x2988, o29x2640, o29x3443, o29x3293, o29x2764, o29x3650,
   o29x3264, o29x3423, o29x3424, o29x3626, o29x3484, o29x2856, o29x2932, o29x3511, o29x3455,
   o29x3004, o29x3012, o29x3651, o29x3061, o29x3062, o29x3652] q29x2f4_part_0094 q29x2f4_part_0099
    q29x2f4_part_0100 q29x2f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0103 : Tree := (.leaf [o29x3484, o29x2830])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0104 : Tree := (.leaf [o29x2523,o29x3538,o29x2830])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0105 : Tree := (.leaf [o29x3045,o29x2993])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0106 : Tree := (.leaf [o29x2979,o29x3484,o29x3654])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0107 : Tree := (.split [o29x2558,
   o29x2946, o29x3627, o29x3651] q29x2f4_part_0103 q29x2f4_part_0104 q29x2f4_part_0105
    q29x2f4_part_0106)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0108 : Tree := (.leaf [o29x2870])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0109 : Tree := (.leaf [o29x2740])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0110 : Tree := (.leaf [o29x3175])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0111 : Tree := (.leaf [o29x2740])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0112 : Tree := (.split [o29x2979,o29x2558,o29x3655,o29x3654]
    q29x2f4_part_0108 q29x2f4_part_0109 q29x2f4_part_0110 q29x2f4_part_0111)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0113 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0114 : Tree := (.leaf [o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0115 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0116 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0117 : Tree := (.split [o29x3045, o29x3454, o29x2990,
    o29x3484, o29x3356, o29x2993, o29x3656, o29x3657,
   o29x3061] q29x2f4_part_0113 q29x2f4_part_0114 q29x2f4_part_0115 q29x2f4_part_0116)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0118 : Tree := (.leaf [o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0119 : Tree := (.leaf [o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0120 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0121 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0122 : Tree := (.split [o29x2979, o29x3262, o29x2946,
    o29x3484, o29x2993, o29x3175, o29x3010, o29x3656,
   o29x3562] q29x2f4_part_0118 q29x2f4_part_0119 q29x2f4_part_0120 q29x2f4_part_0121)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0123 : Tree := (.split [o29x2510, o29x2454, o29x3072,
    o29x2637, o29x2455, o29x2585, o29x3263, o29x2988,
   o29x2989, o29x2462, o29x2640, o29x3293, o29x3405, o29x3264, o29x3553, o29x3000, o29x3142,
   o29x3235, o29x3511, o29x3455, o29x3387, o29x2645, o29x3200, o29x3032] q29x2f4_part_0107
    q29x2f4_part_0112 q29x2f4_part_0117 q29x2f4_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0124 : Tree := (.leaf [o29x2545,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0125 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0126 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0127 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0128 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0129 : Tree := (.split [o29x2510, o29x2979, o29x2516,
    o29x2984, o29x3207, o29x2585, o29x3263, o29x3490,
   o29x2989, o29x2990, o29x3129, o29x3484, o29x2993, o29x3553, o29x3000, o29x3175, o29x3142,
   o29x3591, o29x3656, o29x3387, o29x3032] q29x2f4_part_0125 q29x2f4_part_0126 q29x2f4_part_0127
    q29x2f4_part_0128)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0130 : Tree := (.split [o29x2553, o29x3177, o29x3047,
    o29x3048, o29x2982, o29x3374, o29x3375, o29x3105,
   o29x3351, o29x3378, o29x2975, o29x3113, o29x3174, o29x3066, o29x3551, o29x2971, o29x2997,
   o29x2977, o29x3379, o29x3068, o29x2999, o29x3059, o29x3161, o29x3634, o29x3212, o29x2648,
   o29x3427, o29x2649, o29x3457, o29x3360, o29x3165, o29x2639, o29x3645, o29x3489, o29x3168,
   o29x3646, o29x3169, o29x3170, o29x3629, o29x3408, o29x3524, o29x3647, o29x3522, o29x3648,
   o29x3649] q29x2f4_part_0102 q29x2f4_part_0123 q29x2f4_part_0124 q29x2f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0131 : Tree := (.leaf [o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0132 : Tree := (.leaf [o29x2695])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0133 : Tree := (.leaf [o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0134 : Tree := (.leaf [o29x3000])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0135 : Tree := (.split [o29x2740, o29x3047, o29x3663,
    o29x3645] q29x2f4_part_0131 q29x2f4_part_0132 q29x2f4_part_0133 q29x2f4_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0136 : Tree := (.leaf [o29x2653,o29x3426,o29x2673])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0137 : Tree := (.leaf [o29x3585,o29x2673])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0138 : Tree := (.leaf [o29x3047,o29x3585,o29x3663])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0139 : Tree := (.leaf [o29x3133,o29x3356])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0140 : Tree := (.split [o29x2740,o29x2640,o29x2644,o29x3640]
    q29x2f4_part_0136 q29x2f4_part_0137 q29x2f4_part_0138 q29x2f4_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0141 : Tree := (.leaf [o29x2740])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0142 : Tree := (.leaf [o29x2740])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0143 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0144 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0145 : Tree := (.split [o29x3047, o29x2984, o29x2640,
    o29x3356, o29x3585, o29x3000, o29x3457, o29x3664,
   o29x3170] q29x2f4_part_0141 q29x2f4_part_0142 q29x2f4_part_0143 q29x2f4_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0146 : Tree := (.leaf [o29x2740])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0147 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0148 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0149 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0150 : Tree := (.split [o29x3133, o29x2984, o29x3558,
    o29x3356, o29x3585, o29x2993, o29x3396, o29x3665,
   o29x3666] q29x2f4_part_0146 q29x2f4_part_0147 q29x2f4_part_0148 q29x2f4_part_0149)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0151 : Tree := (.split [o29x2553, o29x2636, o29x2554,
    o29x2982, o29x2561, o29x3207, o29x3262,
   o29x2929, o29x2946, o29x3521, o29x3351, o29x3447, o29x3190, o29x3056, o29x3120, o29x2999,
   o29x3175, o29x3212, o29x2649, o29x3360, o29x3560, o29x3228, o29x3613, o29x3169] q29x2f4_part_0135
    q29x2f4_part_0140 q29x2f4_part_0145 q29x2f4_part_0150)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0152 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0153 : Tree := (.leaf [o29x3133,o29x3233])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0154 : Tree := (.leaf [o29x3133,o29x3356,o29x3212])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0155 : Tree := (.leaf [o29x3133,o29x3233])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0156 : Tree := (.split [o29x2553, o29x3207,
   o29x3298, o29x2640, o29x3120, o29x2673, o29x3561] q29x2f4_part_0152 q29x2f4_part_0153
    q29x2f4_part_0154 q29x2f4_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0157 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0158 : Tree := (.leaf [o29x2767,o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0159 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0160 : Tree := (.leaf [o29x2767,o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0161 : Tree := (.split
    [o29x3133,o29x2981,o29x3298,o29x3233,o29x2736,o29x3406,o29x3009] q29x2f4_part_0157
    q29x2f4_part_0158 q29x2f4_part_0159 q29x2f4_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0162 : Tree := (.leaf [o29x2553,o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0163 : Tree := (.leaf [o29x2817,o29x2984,o29x3207,o29x3114])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0164 : Tree := (.split [o29x2512, o29x3453, o29x3265,
    o29x2752, o29x2554, o29x2982, o29x2561, o29x2947,
   o29x3284, o29x3262, o29x2946, o29x3550, o29x3558, o29x2753, o29x2466, o29x3270, o29x3528,
   o29x3530, o29x3585, o29x3637, o29x3190, o29x2926, o29x3056, o29x3667, o29x3396, o29x3281,
   o29x3668, o29x3560, o29x3225, o29x3613, o29x3367, o29x3664] q29x2f4_part_0156 q29x2f4_part_0161
    q29x2f4_part_0162 q29x2f4_part_0163)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0165 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0166 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0167 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0168 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0169 : Tree := (.split [o29x2553, o29x3047, o29x2643,
    o29x3592, o29x2984, o29x3207, o29x3262, o29x3375,
   o29x3521, o29x2989, o29x3351, o29x3447, o29x3356, o29x3585, o29x2999, o29x3000, o29x3175,
   o29x3360, o29x3489, o29x3664, o29x3169] q29x2f4_part_0165 q29x2f4_part_0166 q29x2f4_part_0167
    q29x2f4_part_0168)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0170 : Tree := (.leaf [o29x2553,o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0171 : Tree := (.split [o29x2510, o29x3044, o29x2979,
    o29x3173, o29x3072, o29x3374, o29x3263, o29x3051,
   o29x3376, o29x2520, o29x3052, o29x3105, o29x3129, o29x3110, o29x2525, o29x3234, o29x3527,
   o29x3444, o29x2527, o29x3420, o29x3380, o29x3381, o29x3142, o29x2948, o29x3655, o29x3591,
   o29x3384, o29x3010, o29x3386, o29x3658, o29x3387, o29x3622, o29x3659, o29x3660, o29x3639,
   o29x3624, o29x3148, o29x3661, o29x2645, o29x3200, o29x2647, o29x3539, o29x3662, o29x3032,
   o29x3562] q29x2f4_part_0151 q29x2f4_part_0164 q29x2f4_part_0169 q29x2f4_part_0170)
/-- Generated certificate helper. -/
noncomputable def q29x2f4_part_0172 : Tree := (.split [] q29x2f4_part_0044 q29x2f4_part_0089
    q29x2f4_part_0130 q29x2f4_part_0171)

/-- Generated certificate tree. -/
noncomputable def q29x2f4 : Tree := q29x2f4_part_0172
theorem okq29x2f4 : (covered 29 dirs29 (1, 0, 3) (0, 0, 1) (1, 1, 0) q29x2f4 |||
  (sunMask% [
      "20008z42/8z28/4z88/4080024042z10/8001z246/201z102/14z77/28000060100040001z32/4",
      "z65/4000000004z126/1z166/4800020400cz12/az222/1000008z6844/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
