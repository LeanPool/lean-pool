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
noncomputable def q29x2f4Part0000 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0001 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0002 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0003 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0004 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0005 : Tree := (.split [o29x2556] q29x2f4Part0001
    q29x2f4Part0002 q29x2f4Part0003 q29x2f4Part0004)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0006 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0007 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0008 : Tree := (.split [o29x2510, o29x2453, o29x2513,
    o29x2517, o29x2518, o29x2653, o29x2456,
    o29x2521, o29x2523, o29x2774, o29x2465, o29x2526, o29x2534, o29x3027, o29x3165, o29x2555,
    o29x2544] q29x2f4Part0000 q29x2f4Part0005 q29x2f4Part0006 q29x2f4Part0007)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0009 : Tree := (.leaf [o29x2534])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0010 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0011 : Tree := (.leaf [o29x3044])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0012 : Tree := (.leaf [o29x3044,o29x3405])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0013 : Tree := (.split [o29x2536, o29x2639] q29x2f4Part0009
    q29x2f4Part0010 q29x2f4Part0011 q29x2f4Part0012)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0014 : Tree := (.leaf [o29x2639])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0015 : Tree := (.leaf [o29x2949])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0016 : Tree := (.leaf [o29x2639])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0017 : Tree := (.leaf [o29x2639])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0018 : Tree := (.split [o29x3405,o29x2648,o29x2647,o29x2646]
    q29x2f4Part0014 q29x2f4Part0015 q29x2f4Part0016 q29x2f4Part0017)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0019 : Tree := (.leaf [o29x3044,o29x3447])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0020 : Tree := (.leaf [o29x3044,o29x3405])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0021 : Tree := (.split [o29x2510, o29x2453, o29x2559,
    o29x2643, o29x2517, o29x2518, o29x2653, o29x2456,
   o29x2521, o29x2523, o29x2461, o29x2526, o29x2944, o29x2556, o29x3630, o29x2484, o29x3165,
   o29x2555, o29x2582] q29x2f4Part0013 q29x2f4Part0018 q29x2f4Part0019 q29x2f4Part0020)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0022 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0023 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0024 : Tree := (.leaf [o29x3633])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0025 : Tree := (.leaf [o29x3633])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0026 : Tree := (.split [o29x2510, o29x2546,
   o29x2513, o29x2518, o29x2456, o29x2985] q29x2f4Part0022 q29x2f4Part0023 q29x2f4Part0024
    q29x2f4Part0025)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0027 : Tree := (.leaf
    [o29x2510,o29x2453,o29x2518,o29x2870,o29x2456,o29x2523,o29x2526])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0028 : Tree := (.leaf [o29x2546, o29x2456])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0029 : Tree := (.leaf [o29x2510,o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0030 : Tree := (.leaf [o29x2546,o29x3004])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0031 : Tree := (.leaf [o29x3263,o29x3634])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0032 : Tree := (.split [o29x2513, o29x3047, o29x3315,
    o29x3454, o29x3444, o29x3424, o29x2534, o29x3456] q29x2f4Part0028 q29x2f4Part0029
    q29x2f4Part0030 q29x2f4Part0031)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0033 : Tree := (.leaf [o29x2510, o29x2870, o29x2523])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0034 : Tree := (.leaf [o29x2510,o29x2870,o29x2523])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0035 : Tree := (.leaf [o29x3315,o29x3329,o29x3456])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0036 : Tree := (.leaf [o29x2510,o29x3405,o29x3456])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0037 : Tree := (.split [o29x3047, o29x2983, o29x2518,
    o29x2456, o29x3263, o29x3076, o29x2526, o29x3424,
   o29x3553] q29x2f4Part0033 q29x2f4Part0034 q29x2f4Part0035 q29x2f4Part0036)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0038 : Tree := (.split [o29x3044, o29x2972, o29x3048,
    o29x3374, o29x2521, o29x2988, o29x3351, o29x3461,
   o29x3304, o29x3447, o29x2997, o29x3379, o29x2533, o29x3511, o29x3427, o29x3631, o29x3457,
   o29x3165, o29x3061, o29x2639, o29x2620, o29x3632, o29x2830] q29x2f4Part0026 q29x2f4Part0027
    q29x2f4Part0032 q29x2f4Part0037)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0039 : Tree := (.leaf [o29x2453,
   o29x3374])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0040 : Tree := (.leaf [o29x2453,o29x3047])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0041 : Tree := (.leaf [o29x3374,o29x3538,o29x2830])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0042 : Tree := (.leaf [o29x2740,o29x3047])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0043 : Tree := (.split [o29x2510, o29x3044, o29x3048,
    o29x2982, o29x2517, o29x2870, o29x2653, o29x2946,
   o29x2521, o29x2523, o29x3351, o29x3405, o29x2526, o29x3447, o29x3553, o29x3056, o29x2723,
   o29x3142, o29x3511, o29x3635, o29x3636, o29x2726, o29x2639, o29x3368] q29x2f4Part0039
    q29x2f4Part0040 q29x2f4Part0041 q29x2f4Part0042)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0044 : Tree := (.split [o29x2553, o29x2511, o29x3452,
    o29x2514, o29x2454, o29x3173, o29x2516,
    o29x2637, o29x2762, o29x2594, o29x2974, o29x2640, o29x2975, o29x3443, o29x3174, o29x2525,
    o29x3625, o29x3264, o29x2527, o29x2528, o29x3626, o29x2531, o29x2856, o29x2932, o29x2702,
    o29x2535, o29x3120, o29x3616, o29x2477, o29x3627, o29x3007, o29x3383, o29x2537, o29x2644,
    o29x2645, o29x2945, o29x2500, o29x3628, o29x2621, o29x2766, o29x3629, o29x3143, o29x3482,
    o29x3522] q29x2f4Part0008 q29x2f4Part0021 q29x2f4Part0038 q29x2f4Part0043)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0045 : Tree := (.leaf [o29x2555])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0046 : Tree := (.leaf [o29x2948])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0047 : Tree := (.leaf [o29x2948])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0048 : Tree := (.leaf [o29x2948])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0049 : Tree := (.split [o29x3120, o29x2480, o29x2648,
    o29x2647] q29x2f4Part0045 q29x2f4Part0046 q29x2f4Part0047 q29x2f4Part0048)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0050 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0051 : Tree := (.leaf [o29x2736])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0052 : Tree := (.leaf [o29x3177,o29x3120])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0053 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0054 : Tree := (.split [o29x2948,o29x2612] q29x2f4Part0050
    q29x2f4Part0051 q29x2f4Part0052 q29x2f4Part0053)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0055 : Tree := (.leaf [o29x3177,o29x3120])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0056 : Tree := (.leaf [o29x3177,o29x3553])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0057 : Tree := (.split [o29x2553, o29x2511, o29x2514,
    o29x2516, o29x2762, o29x2652, o29x2947, o29x2653,
   o29x2456, o29x2523, o29x2461, o29x2531, o29x2951, o29x2471, o29x2477, o29x2482, o29x2949,
   o29x3384, o29x2621] q29x2f4Part0049 q29x2f4Part0054 q29x2f4Part0055 q29x2f4Part0056)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0058 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0059 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0060 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0061 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0062 : Tree := (.split [o29x2951] q29x2f4Part0058
    q29x2f4Part0059 q29x2f4Part0060 q29x2f4Part0061)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0063 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0064 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0065 : Tree := (.leaf [o29x3177])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0066 : Tree := (.split [o29x2553, o29x2511, o29x2650,
    o29x2762, o29x2652, o29x2947, o29x2653, o29x2854,
   o29x2523, o29x2461, o29x2736, o29x2930, o29x2471, o29x2750, o29x2949, o29x3384, o29x3359]
    q29x2f4Part0062 q29x2f4Part0063 q29x2f4Part0064 q29x2f4Part0065)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0067 : Tree := (.leaf [o29x2511,
   o29x2979])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0068 : Tree := (.leaf [o29x2511,o29x3105])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0069 : Tree := (.leaf [o29x2979,o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0070 : Tree := (.leaf [o29x3105,o29x3426,o29x2673])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0071 : Tree := (.split [o29x2553, o29x3044, o29x3173,
    o29x3072, o29x2762, o29x2947, o29x2653, o29x3263,
   o29x2695, o29x2523, o29x2640, o29x3264, o29x3447, o29x3553, o29x2471, o29x3120, o29x2999,
   o29x2568, o29x2948, o29x3635, o29x2725, o29x3011, o29x3641, o29x3642] q29x2f4Part0067
    q29x2f4Part0068 q29x2f4Part0069 q29x2f4Part0070)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0072 : Tree := (.leaf [o29x2553, o29x2511,
   o29x2652, o29x2653, o29x2695, o29x2461, o29x2471])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0073 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0074 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0075 : Tree := (.leaf [o29x3644])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0076 : Tree := (.leaf [o29x3644])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0077 : Tree := (.split
    [o29x2553,o29x2767,o29x2650,o29x2652,o29x2461,o29x3210] q29x2f4Part0073 q29x2f4Part0074
    q29x2f4Part0075 q29x2f4Part0076)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0078 : Tree := (.leaf [o29x2553, o29x2653, o29x2695])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0079 : Tree := (.leaf [o29x2553,o29x2653,o29x2695])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0080 : Tree := (.leaf [o29x2553,o29x3120,o29x3561])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0081 : Tree := (.leaf [o29x2981,o29x3233,o29x3561])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0082 : Tree := (.split [o29x2979, o29x3109, o29x2652,
    o29x3050, o29x3351, o29x2461, o29x3530, o29x3447,
   o29x2471] q29x2f4Part0078 q29x2f4Part0079 q29x2f4Part0080 q29x2f4Part0081)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0083 : Tree := (.leaf [o29x2553, o29x2767])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0084 : Tree := (.leaf [o29x2767,o29x2461])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0085 : Tree := (.leaf [o29x3351,o29x2725])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0086 : Tree := (.leaf [o29x2767,o29x3225])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0087 : Tree := (.split [o29x2979, o29x2650, o29x2981,
    o29x3558, o29x2736, o29x3551, o29x3530, o29x3561] q29x2f4Part0083 q29x2f4Part0084
    q29x2f4Part0085 q29x2f4Part0086)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0088 : Tree := (.split [o29x3044, o29x2512, o29x3173,
    o29x2947, o29x3262, o29x3263, o29x3565, o29x3105,
   o29x3110, o29x3234, o29x2806, o29x3553, o29x3055, o29x2948, o29x2969, o29x2843, o29x3384,
   o29x3396, o29x3011, o29x3643, o29x2673, o29x3539, o29x3562] q29x2f4Part0072 q29x2f4Part0077
    q29x2f4Part0082 q29x2f4Part0087)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0089 : Tree := (.split [o29x2510, o29x2453, o29x3453,
    o29x2559, o29x3048, o29x2636, o29x2554, o29x2643,
   o29x2517, o29x2946, o29x3550, o29x2520, o29x3052, o29x2721, o29x2524, o29x2753, o29x2466,
   o29x3405, o29x2838, o29x2565, o29x2971, o29x2943, o29x2944, o29x3637, o29x2977, o29x3056,
   o29x3638, o29x3515, o29x3630, o29x2484, o29x2572, o29x2649, o29x2537, o29x2644, o29x3622,
   o29x3401, o29x3583, o29x3639, o29x2945, o29x2500, o29x3365, o29x3167, o29x2582, o29x3640]
    q29x2f4Part0057 q29x2f4Part0066 q29x2f4Part0071 q29x2f4Part0088)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0090 : Tree := (.leaf [o29x2546, o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0091 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0092 : Tree := (.leaf [o29x2546,o29x2868])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0093 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0094 : Tree := (.split [o29x3045, o29x3315,
   o29x3329, o29x3316, o29x2534, o29x3057, o29x3363] q29x2f4Part0090 q29x2f4Part0091
    q29x2f4Part0092 q29x2f4Part0093)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0095 : Tree := (.leaf [o29x3045,
   o29x3329])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0096 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0097 : Tree := (.leaf [o29x3045,o29x3329])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0098 : Tree := (.leaf [o29x3045,o29x2993,o29x3200])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0099 : Tree := (.split [o29x2510, o29x2594, o29x2946,
    o29x3316, o29x3405, o29x3456, o29x3653] q29x2f4Part0095 q29x2f4Part0096 q29x2f4Part0097
    q29x2f4Part0098)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0100 : Tree := (.leaf [o29x2545,o29x2989,o29x2990,o29x3116])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0101 : Tree := (.leaf [o29x2545,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0102 : Tree := (.split [o29x3338, o29x2972, o29x3452,
    o29x2634, o29x3072, o29x2637, o29x2455,
   o29x2585, o29x3454, o29x2521, o29x2988, o29x2640, o29x3443, o29x3293, o29x2764, o29x3650,
   o29x3264, o29x3423, o29x3424, o29x3626, o29x3484, o29x2856, o29x2932, o29x3511, o29x3455,
   o29x3004, o29x3012, o29x3651, o29x3061, o29x3062, o29x3652] q29x2f4Part0094 q29x2f4Part0099
    q29x2f4Part0100 q29x2f4Part0101)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0103 : Tree := (.leaf [o29x3484, o29x2830])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0104 : Tree := (.leaf [o29x2523,o29x3538,o29x2830])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0105 : Tree := (.leaf [o29x3045,o29x2993])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0106 : Tree := (.leaf [o29x2979,o29x3484,o29x3654])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0107 : Tree := (.split [o29x2558,
   o29x2946, o29x3627, o29x3651] q29x2f4Part0103 q29x2f4Part0104 q29x2f4Part0105
    q29x2f4Part0106)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0108 : Tree := (.leaf [o29x2870])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0109 : Tree := (.leaf [o29x2740])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0110 : Tree := (.leaf [o29x3175])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0111 : Tree := (.leaf [o29x2740])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0112 : Tree := (.split [o29x2979,o29x2558,o29x3655,o29x3654]
    q29x2f4Part0108 q29x2f4Part0109 q29x2f4Part0110 q29x2f4Part0111)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0113 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0114 : Tree := (.leaf [o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0115 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0116 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0117 : Tree := (.split [o29x3045, o29x3454, o29x2990,
    o29x3484, o29x3356, o29x2993, o29x3656, o29x3657,
   o29x3061] q29x2f4Part0113 q29x2f4Part0114 q29x2f4Part0115 q29x2f4Part0116)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0118 : Tree := (.leaf [o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0119 : Tree := (.leaf [o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0120 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0121 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0122 : Tree := (.split [o29x2979, o29x3262, o29x2946,
    o29x3484, o29x2993, o29x3175, o29x3010, o29x3656,
   o29x3562] q29x2f4Part0118 q29x2f4Part0119 q29x2f4Part0120 q29x2f4Part0121)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0123 : Tree := (.split [o29x2510, o29x2454, o29x3072,
    o29x2637, o29x2455, o29x2585, o29x3263, o29x2988,
   o29x2989, o29x2462, o29x2640, o29x3293, o29x3405, o29x3264, o29x3553, o29x3000, o29x3142,
   o29x3235, o29x3511, o29x3455, o29x3387, o29x2645, o29x3200, o29x3032] q29x2f4Part0107
    q29x2f4Part0112 q29x2f4Part0117 q29x2f4Part0122)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0124 : Tree := (.leaf [o29x2545,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0125 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0126 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0127 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0128 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0129 : Tree := (.split [o29x2510, o29x2979, o29x2516,
    o29x2984, o29x3207, o29x2585, o29x3263, o29x3490,
   o29x2989, o29x2990, o29x3129, o29x3484, o29x2993, o29x3553, o29x3000, o29x3175, o29x3142,
   o29x3591, o29x3656, o29x3387, o29x3032] q29x2f4Part0125 q29x2f4Part0126 q29x2f4Part0127
    q29x2f4Part0128)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0130 : Tree := (.split [o29x2553, o29x3177, o29x3047,
    o29x3048, o29x2982, o29x3374, o29x3375, o29x3105,
   o29x3351, o29x3378, o29x2975, o29x3113, o29x3174, o29x3066, o29x3551, o29x2971, o29x2997,
   o29x2977, o29x3379, o29x3068, o29x2999, o29x3059, o29x3161, o29x3634, o29x3212, o29x2648,
   o29x3427, o29x2649, o29x3457, o29x3360, o29x3165, o29x2639, o29x3645, o29x3489, o29x3168,
   o29x3646, o29x3169, o29x3170, o29x3629, o29x3408, o29x3524, o29x3647, o29x3522, o29x3648,
   o29x3649] q29x2f4Part0102 q29x2f4Part0123 q29x2f4Part0124 q29x2f4Part0129)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0131 : Tree := (.leaf [o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0132 : Tree := (.leaf [o29x2695])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0133 : Tree := (.leaf [o29x2558])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0134 : Tree := (.leaf [o29x3000])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0135 : Tree := (.split [o29x2740, o29x3047, o29x3663,
    o29x3645] q29x2f4Part0131 q29x2f4Part0132 q29x2f4Part0133 q29x2f4Part0134)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0136 : Tree := (.leaf [o29x2653,o29x3426,o29x2673])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0137 : Tree := (.leaf [o29x3585,o29x2673])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0138 : Tree := (.leaf [o29x3047,o29x3585,o29x3663])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0139 : Tree := (.leaf [o29x3133,o29x3356])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0140 : Tree := (.split [o29x2740,o29x2640,o29x2644,o29x3640]
    q29x2f4Part0136 q29x2f4Part0137 q29x2f4Part0138 q29x2f4Part0139)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0141 : Tree := (.leaf [o29x2740])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0142 : Tree := (.leaf [o29x2740])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0143 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0144 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0145 : Tree := (.split [o29x3047, o29x2984, o29x2640,
    o29x3356, o29x3585, o29x3000, o29x3457, o29x3664,
   o29x3170] q29x2f4Part0141 q29x2f4Part0142 q29x2f4Part0143 q29x2f4Part0144)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0146 : Tree := (.leaf [o29x2740])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0147 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0148 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0149 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0150 : Tree := (.split [o29x3133, o29x2984, o29x3558,
    o29x3356, o29x3585, o29x2993, o29x3396, o29x3665,
   o29x3666] q29x2f4Part0146 q29x2f4Part0147 q29x2f4Part0148 q29x2f4Part0149)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0151 : Tree := (.split [o29x2553, o29x2636, o29x2554,
    o29x2982, o29x2561, o29x3207, o29x3262,
   o29x2929, o29x2946, o29x3521, o29x3351, o29x3447, o29x3190, o29x3056, o29x3120, o29x2999,
   o29x3175, o29x3212, o29x2649, o29x3360, o29x3560, o29x3228, o29x3613, o29x3169] q29x2f4Part0135
    q29x2f4Part0140 q29x2f4Part0145 q29x2f4Part0150)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0152 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0153 : Tree := (.leaf [o29x3133,o29x3233])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0154 : Tree := (.leaf [o29x3133,o29x3356,o29x3212])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0155 : Tree := (.leaf [o29x3133,o29x3233])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0156 : Tree := (.split [o29x2553, o29x3207,
   o29x3298, o29x2640, o29x3120, o29x2673, o29x3561] q29x2f4Part0152 q29x2f4Part0153
    q29x2f4Part0154 q29x2f4Part0155)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0157 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0158 : Tree := (.leaf [o29x2767,o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0159 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0160 : Tree := (.leaf [o29x2767,o29x2837])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0161 : Tree := (.split
    [o29x3133,o29x2981,o29x3298,o29x3233,o29x2736,o29x3406,o29x3009] q29x2f4Part0157
    q29x2f4Part0158 q29x2f4Part0159 q29x2f4Part0160)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0162 : Tree := (.leaf [o29x2553,o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0163 : Tree := (.leaf [o29x2817,o29x2984,o29x3207,o29x3114])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0164 : Tree := (.split [o29x2512, o29x3453, o29x3265,
    o29x2752, o29x2554, o29x2982, o29x2561, o29x2947,
   o29x3284, o29x3262, o29x2946, o29x3550, o29x3558, o29x2753, o29x2466, o29x3270, o29x3528,
   o29x3530, o29x3585, o29x3637, o29x3190, o29x2926, o29x3056, o29x3667, o29x3396, o29x3281,
   o29x3668, o29x3560, o29x3225, o29x3613, o29x3367, o29x3664] q29x2f4Part0156 q29x2f4Part0161
    q29x2f4Part0162 q29x2f4Part0163)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0165 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0166 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0167 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0168 : Tree := (.leaf [o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0169 : Tree := (.split [o29x2553, o29x3047, o29x2643,
    o29x3592, o29x2984, o29x3207, o29x3262, o29x3375,
   o29x3521, o29x2989, o29x3351, o29x3447, o29x3356, o29x3585, o29x2999, o29x3000, o29x3175,
   o29x3360, o29x3489, o29x3664, o29x3169] q29x2f4Part0165 q29x2f4Part0166 q29x2f4Part0167
    q29x2f4Part0168)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0170 : Tree := (.leaf [o29x2553,o29x2817])
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0171 : Tree := (.split [o29x2510, o29x3044, o29x2979,
    o29x3173, o29x3072, o29x3374, o29x3263, o29x3051,
   o29x3376, o29x2520, o29x3052, o29x3105, o29x3129, o29x3110, o29x2525, o29x3234, o29x3527,
   o29x3444, o29x2527, o29x3420, o29x3380, o29x3381, o29x3142, o29x2948, o29x3655, o29x3591,
   o29x3384, o29x3010, o29x3386, o29x3658, o29x3387, o29x3622, o29x3659, o29x3660, o29x3639,
   o29x3624, o29x3148, o29x3661, o29x2645, o29x3200, o29x2647, o29x3539, o29x3662, o29x3032,
   o29x3562] q29x2f4Part0151 q29x2f4Part0164 q29x2f4Part0169 q29x2f4Part0170)
/-- Generated certificate helper. -/
noncomputable def q29x2f4Part0172 : Tree := (.split [] q29x2f4Part0044 q29x2f4Part0089
    q29x2f4Part0130 q29x2f4Part0171)

/-- Generated certificate tree. -/
noncomputable def q29x2f4 : Tree := q29x2f4Part0172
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
