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


/-- Subdivision tree `q29x2f2` for the tripleq29x2face2 case. -/
noncomputable def q29x2f2_part_0000 : Tree := (.leaf [o29x2545, o29x2510, o29x2511,
    o29x2453, o29x2512])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0001 : Tree := (.leaf [o29x2510, o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0002 : Tree := (.leaf [o29x2510,o29x2634])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0003 : Tree := (.leaf [o29x2510,o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0004 : Tree := (.leaf [o29x2510,o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0005 : Tree := (.split [o29x2545, o29x2453, o29x2557,
    o29x2868, o29x2454, o29x2516, o29x2864, o29x2762,
   o29x2855, o29x2625, o29x3437, o29x2458, o29x2695, o29x2459, o29x2460, o29x2657, o29x2761,
   o29x2930, o29x2532, o29x2867, o29x2995, o29x2549, o29x2471, o29x2609, o29x2627, o29x2611,
   o29x2490, o29x2493, o29x2679, o29x2503, o29x3438, o29x2852] q29x2f2_part_0001 q29x2f2_part_0002
    q29x2f2_part_0003 q29x2f2_part_0004)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0006 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0007 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0008 : Tree := (.leaf [o29x3071,o29x3128,o29x2907])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0009 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0010 : Tree := (.split [o29x3044, o29x2511, o29x2557,
    o29x3443, o29x3113,
   o29x3444, o29x2856, o29x2471, o29x2747] q29x2f2_part_0006 q29x2f2_part_0007 q29x2f2_part_0008
    q29x2f2_part_0009)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0011 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0012 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0013 : Tree := (.leaf [o29x3071,o29x3446])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0014 : Tree := (.leaf [o29x3071,o29x3113])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0015 : Tree := (.split [o29x2557, o29x2634, o29x2454,
    o29x3128, o29x2906, o29x2907, o29x2856, o29x2642,
   o29x2471, o29x2661, o29x2611, o29x2583, o29x3445] q29x2f2_part_0011 q29x2f2_part_0012
    q29x2f2_part_0013 q29x2f2_part_0014)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0016 : Tree := (.leaf [o29x2997, o29x2549, o29x2747])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0017 : Tree := (.leaf
    [o29x2454,o29x3448,o29x2997,o29x2549,o29x2747,o29x2869])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0018 : Tree := (.leaf [o29x3185,o29x3448,o29x2549,o29x3449])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0019 : Tree := (.leaf [o29x2997,o29x3380,o29x3450])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0020 : Tree := (.split [o29x3044, o29x3071, o29x3128,
    o29x2904, o29x3113, o29x2907, o29x3444, o29x3447,
   o29x3084, o29x2701, o29x2892, o29x3445] q29x2f2_part_0016 q29x2f2_part_0017 q29x2f2_part_0018
    q29x2f2_part_0019)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0021 : Tree := (.leaf [o29x2512,
   o29x3452])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0022 : Tree := (.leaf [o29x2557,o29x2747])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0023 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0024 : Tree := (.leaf [o29x3045,o29x2557])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0025 : Tree := (.split [o29x3044, o29x3071, o29x3128,
    o29x2762, o29x3351, o29x2890, o29x3113, o29x2907,
   o29x3444, o29x3447, o29x3084, o29x2997, o29x3380, o29x3451, o29x3445] q29x2f2_part_0021
    q29x2f2_part_0022 q29x2f2_part_0023 q29x2f2_part_0024)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0026 : Tree := (.split [o29x2545, o29x3178, o29x2868,
    o29x2516, o29x2864, o29x2637, o29x2983, o29x2855,
   o29x3437, o29x2459, o29x2460, o29x2761, o29x2531, o29x3439, o29x2867, o29x2995, o29x2535,
   o29x3440, o29x2857, o29x2609, o29x2627, o29x2878, o29x2493, o29x3021, o29x3237, o29x3441,
   o29x2684, o29x2970, o29x3442] q29x2f2_part_0010 q29x2f2_part_0015 q29x2f2_part_0020
    q29x2f2_part_0025)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0027 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0028 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0029 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0030 : Tree := (.leaf [o29x3315])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0031 : Tree := (.split [o29x2510, o29x2864, o29x2517,
    o29x2594, o29x2456,
   o29x2749, o29x3351] q29x2f2_part_0027 q29x2f2_part_0028 q29x2f2_part_0029 q29x2f2_part_0030)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0032 : Tree := (.leaf [o29x2545,o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0033 : Tree := (.leaf [o29x2545,o29x2868])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0034 : Tree := (.leaf [o29x2594, o29x2456,
   o29x2528])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0035 : Tree := (.leaf [o29x3045,o29x2456,o29x2528])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0036 : Tree := (.leaf [o29x3045,o29x2761,o29x3004])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0037 : Tree := (.leaf [o29x3045,o29x2982,o29x3375,o29x3004])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0038 : Tree := (.split [o29x2511, o29x3315, o29x2721,
    o29x3351, o29x3461, o29x2932] q29x2f2_part_0034 q29x2f2_part_0035 q29x2f2_part_0036
    q29x2f2_part_0037)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0039 : Tree := (.split [o29x3044, o29x3338, o29x2512,
    o29x3453, o29x3452, o29x2516, o29x2762, o29x3374,
   o29x2985, o29x3454, o29x2459, o29x2640, o29x3443, o29x3444, o29x2527, o29x3447, o29x2856,
   o29x2997, o29x2702, o29x3440, o29x3380, o29x3455, o29x3347, o29x3456, o29x3457, o29x3458,
   o29x3459, o29x3441, o29x3460] q29x2f2_part_0031 q29x2f2_part_0032 q29x2f2_part_0033
    q29x2f2_part_0038)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0040 : Tree := (.split [o29x2546, o29x2513, o29x2515,
    o29x2563, o29x3329, o29x2457, o29x2564,
    o29x3350, o29x3421, o29x2521, o29x2522, o29x3157, o29x2463, o29x2865, o29x3422, o29x3423,
    o29x3424, o29x3317, o29x3054, o29x2998, o29x3068, o29x2533, o29x2534, o29x2474, o29x2613,
    o29x2872, o29x3425, o29x3426, o29x3427, o29x3428, o29x3429, o29x2539, o29x2632, o29x3430,
    o29x3138, o29x3431, o29x3131, o29x3432, o29x2502, o29x3062, o29x3433, o29x2712, o29x2916,
    o29x3434, o29x3435, o29x3436] q29x2f2_part_0000 q29x2f2_part_0005 q29x2f2_part_0026
    q29x2f2_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0041 : Tree := (.leaf [o29x2538])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0042 : Tree := (.leaf [o29x2851])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0043 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0044 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0045 : Tree := (.split [o29x2453, o29x2557,
   o29x2514, o29x2458, o29x2550, o29x2641, o29x2503] q29x2f2_part_0041 q29x2f2_part_0042
    q29x2f2_part_0043 q29x2f2_part_0044)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0046 : Tree := (.leaf [o29x2458])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0047 : Tree := (.leaf [o29x2608])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0048 : Tree := (.leaf [o29x3295])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0049 : Tree := (.leaf [o29x2458])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0050 : Tree := (.split
    [o29x2453,o29x2557,o29x2514,o29x2597,o29x2550,o29x2641,o29x2915] q29x2f2_part_0046
    q29x2f2_part_0047 q29x2f2_part_0048 q29x2f2_part_0049)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0051 : Tree := (.leaf [o29x2453, o29x2557, o29x2550])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0052 : Tree := (.leaf [o29x2453,o29x2557,o29x3295,o29x2550])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0053 : Tree := (.leaf
    [o29x3316,o29x3295,o29x2550,o29x2675,o29x3477])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0054 : Tree := (.leaf [o29x2453,o29x2557])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0055 : Tree := (.split [o29x2514, o29x2904, o29x2521,
    o29x3307, o29x2476, o29x2641, o29x2622, o29x2915] q29x2f2_part_0051 q29x2f2_part_0052
    q29x2f2_part_0053 q29x2f2_part_0054)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0056 : Tree := (.leaf [o29x2515,o29x2641,o29x2503])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0057 : Tree := (.leaf [o29x2550,o29x2641])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0058 : Tree := (.leaf [o29x2641,o29x2915])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0059 : Tree := (.leaf [o29x2515,o29x2997,o29x2641])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0060 : Tree := (.split [o29x2453,o29x2557,o29x2458,o29x2930]
    q29x2f2_part_0056 q29x2f2_part_0057 q29x2f2_part_0058 q29x2f2_part_0059)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0061 : Tree := (.split [o29x2592, o29x2513, o29x2880,
    o29x2864, o29x2457, o29x2855, o29x2881, o29x2826, o29x2460,
   o29x2657, o29x2865, o29x2532, o29x2866, o29x2995, o29x2606, o29x2931, o29x2642, o29x2471,
   o29x2534, o29x3474, o29x2610, o29x2858, o29x2627, o29x3475, o29x2661, o29x2611, o29x2860,
   o29x2539, o29x2787, o29x3432, o29x2937, o29x3323, o29x2583, o29x2789, o29x2917, o29x2712,
   o29x3476, o29x2791, o29x2727, o29x2869, o29x2852, o29x2730] q29x2f2_part_0045 q29x2f2_part_0050
    q29x2f2_part_0055 q29x2f2_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0062 : Tree := (.leaf [o29x2453, o29x2865])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0063 : Tree := (.leaf [o29x2453])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0065 : Tree := (.leaf [o29x2453,o29x2865])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0066 : Tree := (.split [o29x2557, o29x2514, o29x2864,
   o29x2597, o29x2550] q29x2f2_part_0062 q29x2f2_part_0063 q29x2f2_part_0064 q29x2f2_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0067 : Tree := (.leaf [o29x2557])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0068 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0069 : Tree := (.leaf [o29x2900,o29x3344])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0070 : Tree := (.leaf [o29x3344])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0071 : Tree := (.split
    [o29x2893,o29x2514,o29x2733,o29x2461,o29x2597,o29x2894] q29x2f2_part_0067 q29x2f2_part_0068
    q29x2f2_part_0069 q29x2f2_part_0070)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0073 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0075 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0076 : Tree := (.split
    [o29x2893,o29x3267,o29x3350,o29x2894,o29x2900,o29x3344,o29x2677] q29x2f2_part_0072
    q29x2f2_part_0073 q29x2f2_part_0074 q29x2f2_part_0075)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0077 : Tree := (.leaf [o29x2865,
   o29x2677])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0078 : Tree := (.leaf [o29x3222,o29x2677])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0079 : Tree := (.leaf [o29x2894,o29x2677])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0080 : Tree := (.leaf [o29x2865,o29x3222])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0081 : Tree := (.split [o29x2514, o29x3128, o29x2864,
    o29x3307, o29x3344, o29x3477, o29x3150] q29x2f2_part_0077 q29x2f2_part_0078 q29x2f2_part_0079
    q29x2f2_part_0080)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0082 : Tree := (.split [o29x2546, o29x2513, o29x2880,
    o29x2904, o29x2855, o29x2881, o29x3326, o29x2826,
   o29x2906, o29x3316, o29x3295, o29x2657, o29x2907, o29x2532, o29x2866, o29x2891, o29x2587,
   o29x2606, o29x3130, o29x2828, o29x3474, o29x2858, o29x2476, o29x2627, o29x3475, o29x2661,
   o29x2611, o29x2608, o29x2675, o29x2860, o29x2580, o29x2495, o29x2902, o29x2886, o29x2787,
   o29x2846, o29x2641, o29x2887, o29x2583, o29x2622, o29x2789, o29x2917, o29x2712, o29x2914,
   o29x2791, o29x2875, o29x2915, o29x2916, o29x2730] q29x2f2_part_0066 q29x2f2_part_0071
    q29x2f2_part_0076 q29x2f2_part_0081)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0083 : Tree := (.leaf [o29x2514, o29x2865, o29x2998])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0084 : Tree := (.leaf [o29x2514,o29x3292,o29x2894,o29x2677])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0085 : Tree := (.leaf [o29x3267,o29x3292,o29x2894,o29x2790])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0086 : Tree := (.leaf [o29x2865,o29x2998,o29x2900])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0087 : Tree := (.split [o29x3128,
   o29x2521, o29x2532, o29x3080, o29x2828, o29x2627, o29x2661, o29x2787, o29x2789, o29x2712,
   o29x2730] q29x2f2_part_0083 q29x2f2_part_0084 q29x2f2_part_0085 q29x2f2_part_0086)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0088 : Tree := (.leaf [o29x2521])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0089 : Tree := (.leaf [o29x2476])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0090 : Tree := (.leaf [o29x2521])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0091 : Tree := (.leaf [o29x2521])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0092 : Tree := (.split [o29x3049, o29x3267, o29x3292,
    o29x3157, o29x2532, o29x2894, o29x2828, o29x2900,
   o29x2627, o29x2677, o29x2712] q29x2f2_part_0088 q29x2f2_part_0089 q29x2f2_part_0090
    q29x2f2_part_0091)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0093 : Tree := (.leaf [o29x2627, o29x2712])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0094 : Tree := (.leaf [o29x2768])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0095 : Tree := (.leaf [o29x3189])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0096 : Tree := (.leaf [o29x3189])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0097 : Tree := (.split [o29x3049, o29x3267, o29x2521,
    o29x3157, o29x2532, o29x2800, o29x2828, o29x3058,
   o29x2900, o29x3478, o29x2790] q29x2f2_part_0093 q29x2f2_part_0094 q29x2f2_part_0095
    q29x2f2_part_0096)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0098 : Tree := (.leaf [o29x2532, o29x2712, o29x2730])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0099 : Tree := (.leaf [o29x2532,o29x2712,o29x2730])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0100 : Tree := (.leaf [o29x2532,o29x2800])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0101 : Tree := (.leaf [o29x2800,o29x2712])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0102 : Tree := (.split [o29x3128, o29x3049, o29x2521,
    o29x3157, o29x2998, o29x2900, o29x2627, o29x3479,
   o29x2787, o29x3342, o29x2790] q29x2f2_part_0098 q29x2f2_part_0099 q29x2f2_part_0100
    q29x2f2_part_0101)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0103 : Tree := (.split [o29x2546, o29x2893, o29x2880,
    o29x2904, o29x2881, o29x3326, o29x3350, o29x3446,
   o29x2906, o29x3316, o29x3295, o29x2920, o29x2866, o29x3078, o29x2995, o29x2891, o29x2606,
   o29x3130, o29x3057, o29x3474, o29x2858, o29x2744, o29x3475, o29x3344, o29x3222, o29x2885,
   o29x2886, o29x2641, o29x2887, o29x2622, o29x2914, o29x2791, o29x3150] q29x2f2_part_0087
    q29x2f2_part_0092 q29x2f2_part_0097 q29x2f2_part_0102)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0104 : Tree := (.leaf [o29x2453, o29x2557, o29x3481,
    o29x2930, o29x2532, o29x2997, o29x3482])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0105 : Tree := (.leaf
    [o29x2453,o29x3481,o29x2930,o29x2532,o29x2622])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0106 : Tree := (.leaf [o29x3481,o29x2532,o29x3237])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0107 : Tree := (.leaf [o29x3178,o29x3237])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0108 : Tree := (.split [o29x2513, o29x2880, o29x2454,
    o29x2515, o29x2983, o29x2459,
   o29x3157, o29x2931, o29x2471, o29x3474, o29x2661, o29x2611, o29x2860, o29x2583] q29x2f2_part_0104
    q29x2f2_part_0105 q29x2f2_part_0106 q29x2f2_part_0107)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0109 : Tree := (.leaf [o29x2513, o29x3483, o29x2632])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0110 : Tree := (.leaf [o29x2513,o29x3295,o29x3222,o29x2886])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0111 : Tree := (.leaf
    [o29x3295,o29x3484,o29x3222,o29x2886,o29x2832])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0112 : Tree := (.leaf [o29x2513,o29x2983,o29x3483,o29x3237])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0113 : Tree := (.split [o29x2880, o29x2881, o29x3316,
    o29x3481, o29x2532, o29x2891, o29x2606, o29x2931,
   o29x2471, o29x3474, o29x2661, o29x2611, o29x2860, o29x2620, o29x2583, o29x2622, o29x2789,
   o29x2791, o29x2747, o29x2915, o29x3150] q29x2f2_part_0109 q29x2f2_part_0110 q29x2f2_part_0111
    q29x2f2_part_0112)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0114 : Tree := (.leaf [o29x2513, o29x3487])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0115 : Tree := (.leaf
    [o29x2893,o29x2891,o29x2886,o29x2622,o29x3488])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0116 : Tree := (.leaf
    [o29x2893,o29x2891,o29x3084,o29x2882,o29x2885,o29x2886,o29x2622])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0117 : Tree := (.leaf
    [o29x2733,o29x3185,o29x3084,o29x2882,o29x3146,o29x3025,o29x3489])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0118 : Tree := (.split [o29x2880, o29x2983, o29x3049,
    o29x2881, o29x3157, o29x3448, o29x3078, o29x2606,
   o29x3474, o29x2858, o29x2611, o29x3222, o29x3483, o29x3485, o29x2620, o29x3486, o29x3237,
   o29x3342, o29x2915, o29x3442, o29x3150] q29x2f2_part_0114 q29x2f2_part_0115 q29x2f2_part_0116
    q29x2f2_part_0117)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0119 : Tree := (.leaf [o29x3071, o29x3178, o29x3487,
    o29x2747])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0120 : Tree := (.leaf
    [o29x2880,o29x2454,o29x2459,o29x3474,o29x3485,o29x3487,o29x3150])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0121 : Tree := (.leaf
    [o29x3490,o29x3185,o29x2866,o29x3222,o29x3485,o29x3150,o29x3491])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0122 : Tree := (.leaf [o29x3044,o29x3071,o29x3185,o29x3444])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0123 : Tree := (.split [o29x2513, o29x2515, o29x2983,
    o29x3049, o29x3157, o29x3448, o29x3084, o29x2613,
   o29x3088, o29x3483, o29x3021, o29x3431, o29x3362, o29x3237, o29x2583, o29x3442, o29x3035]
    q29x2f2_part_0119 q29x2f2_part_0120 q29x2f2_part_0121 q29x2f2_part_0122)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0124 : Tree := (.split [o29x2546, o29x3128, o29x2904,
    o29x2864, o29x3480, o29x2855, o29x3326, o29x3446,
   o29x2521, o29x2906, o29x3307, o29x2865, o29x2907, o29x2531, o29x2995, o29x3080, o29x2998,
   o29x3127, o29x2535, o29x2627, o29x3475, o29x3449, o29x2639, o29x2787, o29x2641, o29x2712,
   o29x2869, o29x2730] q29x2f2_part_0108 q29x2f2_part_0113 q29x2f2_part_0118 q29x2f2_part_0123)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0125 : Tree := (.split [o29x2545, o29x3322, o29x2868,
    o29x2634, o29x2560, o29x2519, o29x3437, o29x3421,
   o29x2522, o29x2586, o29x2619, o29x2761, o29x3462, o29x2922, o29x2743, o29x2867, o29x2470,
   o29x2856, o29x2701, o29x2549, o29x2533, o29x2472, o29x2857, o29x2609, o29x2908, o29x3463,
   o29x3464, o29x2871, o29x2490, o29x2878, o29x3465, o29x3466, o29x2493, o29x3467, o29x2681,
   o29x2709, o29x3468, o29x3069, o29x3469, o29x2861, o29x3470, o29x2684, o29x2862, o29x3471,
   o29x3472, o29x2970, o29x3294, o29x3327, o29x3101, o29x2892, o29x3473, o29x3445] q29x2f2_part_0061
    q29x2f2_part_0082 q29x2f2_part_0103 q29x2f2_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0126 : Tree := (.leaf [o29x3044, o29x3045, o29x2513,
    o29x2522, o29x2619, o29x2627])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0127 : Tree := (.leaf
    [o29x2513,o29x2733,o29x2522,o29x2619,o29x3288,o29x2627,o29x3146,o29x3485,o29x3502])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0128 : Tree := (.leaf
    [o29x3045,o29x3503,o29x2733,o29x3146,o29x3485,o29x3488])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0129 : Tree := (.leaf
    [o29x3044,o29x3045,o29x2513,o29x2733,o29x2640])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0130 : Tree := (.split [o29x3071, o29x2855, o29x3437,
    o29x3447, o29x2470,
   o29x2549, o29x3144, o29x3222, o29x3500, o29x3224, o29x2684, o29x3501, o29x3035] q29x2f2_part_0126
    q29x2f2_part_0127 q29x2f2_part_0128 q29x2f2_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0131 : Tree := (.leaf [o29x2880, o29x2522, o29x2712])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0132 : Tree := (.leaf [o29x2893,o29x2880,o29x2522,o29x2886])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0133 : Tree := (.leaf [o29x2893,o29x3045,o29x3184])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0134 : Tree := (.leaf [o29x2893,o29x3045,o29x3184])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0135 : Tree := (.split [o29x2733, o29x2855, o29x3437,
    o29x2619, o29x3288, o29x3078, o29x2470, o29x2549,
   o29x2882, o29x2611, o29x2490, o29x3146, o29x3485, o29x3029, o29x2684, o29x3488, o29x3504,
   o29x2970, o29x2892, o29x3502, o29x3491] q29x2f2_part_0131 q29x2f2_part_0132 q29x2f2_part_0133
    q29x2f2_part_0134)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0136 : Tree := (.leaf [o29x3485, o29x3062])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0137 : Tree := (.leaf [o29x2619])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0138 : Tree := (.leaf [o29x2898])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0139 : Tree := (.leaf [o29x3320,o29x3062,o29x3505])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0140 : Tree := (.split [o29x2893, o29x3045, o29x2733,
    o29x2987, o29x3184, o29x3078, o29x3144, o29x3290,
   o29x3488] q29x2f2_part_0136 q29x2f2_part_0137 q29x2f2_part_0138 q29x2f2_part_0139)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0141 : Tree := (.leaf [o29x3044, o29x2640, o29x3505])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0142 : Tree := (.leaf [o29x3044,o29x3184,o29x3488])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0143 : Tree := (.leaf [o29x3044,o29x3073,o29x3505])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0144 : Tree := (.leaf [o29x3044,o29x3073,o29x3022,o29x3505])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0145 : Tree := (.split [o29x3045, o29x3503, o29x2733,
    o29x3447, o29x3144, o29x3146, o29x3500, o29x3224,
   o29x3290, o29x3062, o29x3501, o29x3371] q29x2f2_part_0141 q29x2f2_part_0142 q29x2f2_part_0143
    q29x2f2_part_0144)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0146 : Tree := (.split [o29x2868, o29x2634, o29x2515,
    o29x2560, o29x2983, o29x3480,
   o29x3446, o29x3490, o29x3325, o29x3185, o29x2761, o29x2865, o29x2531, o29x2993, o29x2996,
   o29x3084, o29x2701, o29x2998, o29x2535, o29x2609, o29x2872, o29x3475, o29x3088, o29x3193,
   o29x3464, o29x3498, o29x3483, o29x3499, o29x3025, o29x3362, o29x2501, o29x2861, o29x3237,
   o29x2581, o29x3366, o29x3445] q29x2f2_part_0130 q29x2f2_part_0135 q29x2f2_part_0140
    q29x2f2_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0147 : Tree := (.leaf [o29x2983, o29x3480, o29x3184,
    o29x2522, o29x2996, o29x3366])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0148 : Tree := (.leaf [o29x2522])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0149 : Tree := (.leaf
    [o29x3184,o29x3490,o29x3084,o29x3290,o29x3366])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0150 : Tree := (.leaf
    [o29x2515,o29x2983,o29x3184,o29x3490,o29x3084,o29x3366])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0151 : Tree := (.split [o29x2880, o29x2560, o29x2855,
    o29x3189, o29x2998, o29x2535, o29x3088, o29x2819,
   o29x3397, o29x3025] q29x2f2_part_0147 q29x2f2_part_0148 q29x2f2_part_0149 q29x2f2_part_0150)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0152 : Tree := (.leaf [o29x2522, o29x2998, o29x2828,
    o29x2819])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0153 : Tree := (.leaf [o29x3267,o29x2522])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0154 : Tree := (.leaf
    [o29x2996,o29x2828,o29x3478,o29x2819,o29x3290])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0155 : Tree := (.leaf [o29x3490,o29x2998,o29x2819,o29x3290])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0156 : Tree := (.split [o29x2880, o29x2560, o29x2606,
    o29x3189, o29x3191, o29x3506, o29x2861, o29x3507,
   o29x2790] q29x2f2_part_0152 q29x2f2_part_0153 q29x2f2_part_0154 q29x2f2_part_0155)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0157 : Tree := (.leaf [o29x2560, o29x3490, o29x2861,
    o29x3366])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0158 : Tree := (.leaf [o29x3490,o29x2606,o29x2861])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0159 : Tree := (.leaf [o29x3045,o29x3346,o29x2879])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0160 : Tree := (.leaf [o29x3045,o29x2983,o29x3490])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0161 : Tree := (.split [o29x2880, o29x3184, o29x2597,
    o29x2996, o29x3084, o29x2998, o29x2819, o29x3290,
   o29x3341, o29x3507] q29x2f2_part_0157 q29x2f2_part_0158 q29x2f2_part_0159 q29x2f2_part_0160)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0162 : Tree := (.leaf [o29x2560])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0163 : Tree := (.leaf [o29x2560])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0164 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0165 : Tree := (.leaf [o29x2560])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0166 : Tree := (.split
    [o29x3045,o29x2983,o29x3184,o29x3490,o29x2996,o29x3084,o29x3290] q29x2f2_part_0162
    q29x2f2_part_0163 q29x2f2_part_0164 q29x2f2_part_0165)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0167 : Tree := (.split [o29x2893, o29x2868, o29x2634,
    o29x2733, o29x2881, o29x3437, o29x3446, o29x2586,
   o29x2898, o29x3325, o29x3288, o29x2761, o29x3078, o29x2891, o29x2800, o29x2701, o29x2549,
   o29x2609, o29x2900, o29x2872, o29x2744, o29x3463, o29x3425, o29x2882, o29x3344, o29x3146,
   o29x2885, o29x2886, o29x3504, o29x3472, o29x3294, o29x2892, o29x3445, o29x3502, o29x3491]
    q29x2f2_part_0151 q29x2f2_part_0156 q29x2f2_part_0161 q29x2f2_part_0166)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0168 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0169 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0170 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0171 : Tree := (.leaf [o29x3098])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0172 : Tree := (.split [o29x2515, o29x3490, o29x2701]
    q29x2f2_part_0168 q29x2f2_part_0169 q29x2f2_part_0170 q29x2f2_part_0171)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0173 : Tree := (.leaf [o29x3490])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0174 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0175 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0176 : Tree := (.leaf [o29x3490])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0177 : Tree := (.split [o29x2597,o29x2549] q29x2f2_part_0173
    q29x2f2_part_0174 q29x2f2_part_0175 q29x2f2_part_0176)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0178 : Tree := (.leaf [o29x3490])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0180 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0181 : Tree := (.leaf [o29x3490,o29x3098])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0182 : Tree := (.split [o29x3182,o29x2701] q29x2f2_part_0178
    q29x2f2_part_0179 q29x2f2_part_0180 q29x2f2_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0183 : Tree := (.leaf [o29x3315,o29x2515,o29x3131,o29x3098])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0184 : Tree := (.split [o29x2893, o29x3045, o29x2868,
    o29x2733, o29x3073, o29x2987, o29x3333, o29x2898,
   o29x3325, o29x3288, o29x3078, o29x2808, o29x2996, o29x2800, o29x3084, o29x3144, o29x2609,
   o29x2900, o29x3508, o29x3344, o29x3146, o29x3290, o29x3321, o29x2885, o29x3341, o29x3366,
   o29x3062] q29x2f2_part_0172 q29x2f2_part_0177 q29x2f2_part_0182 q29x2f2_part_0183)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0185 : Tree := (.leaf [o29x3046, o29x2701])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0186 : Tree := (.leaf [o29x2893,o29x2701])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0187 : Tree := (.leaf [o29x2893])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0188 : Tree := (.leaf [o29x2893])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0189 : Tree := (.split [o29x3044, o29x2560,
   o29x3446, o29x3113, o29x3505, o29x3510] q29x2f2_part_0185 q29x2f2_part_0186 q29x2f2_part_0187
    q29x2f2_part_0188)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0190 : Tree := (.leaf [o29x2560, o29x3505])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0191 : Tree := (.leaf [o29x2560,o29x3488])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0192 : Tree := (.leaf [o29x2808,o29x3505])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0193 : Tree := (.leaf [o29x3505])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0194 : Tree := (.split [o29x2893, o29x2868, o29x2733,
    o29x3446, o29x2701, o29x3320, o29x2885, o29x3314] q29x2f2_part_0190 q29x2f2_part_0191
    q29x2f2_part_0192 q29x2f2_part_0193)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0195 : Tree := (.leaf [o29x2885])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0196 : Tree := (.leaf [o29x2808,o29x2885])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0197 : Tree := (.leaf [o29x2808,o29x2885])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0198 : Tree := (.leaf [o29x3086])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0199 : Tree := (.split
    [o29x2893,o29x2868,o29x2733,o29x3320,o29x3321,o29x3314,o29x3505] q29x2f2_part_0195
    q29x2f2_part_0196 q29x2f2_part_0197 q29x2f2_part_0198)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0200 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0201 : Tree := (.leaf [o29x3446])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0202 : Tree := (.leaf [o29x3321])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0203 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0204 : Tree := (.split
    [o29x2893,o29x3044,o29x3129,o29x3505,o29x3434] q29x2f2_part_0200 q29x2f2_part_0201
    q29x2f2_part_0202 q29x2f2_part_0203)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0205 : Tree := (.split [o29x3045, o29x3503, o29x3315,
    o29x2634, o29x2515, o29x2983, o29x3073, o29x3180,
   o29x2987, o29x2988, o29x3509, o29x3076, o29x3325, o29x3185, o29x3288, o29x2992, o29x3447,
   o29x2993, o29x2996, o29x3084, o29x3144, o29x2609, o29x2874, o29x3146, o29x3112, o29x3022,
   o29x3131, o29x3098, o29x3062, o29x3035, o29x3154, o29x3152] q29x2f2_part_0189 q29x2f2_part_0194
    q29x2f2_part_0199 q29x2f2_part_0204)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0206 : Tree := (.split [o29x2545, o29x2592, o29x3128,
    o29x2904, o29x2864, o29x3049, o29x3326, o29x3319,
   o29x3421, o29x2521, o29x2889, o29x2906, o29x3157, o29x2907, o29x3448, o29x3422, o29x3484,
   o29x2567, o29x2995, o29x3081, o29x3317, o29x3335, o29x2857, o29x2858, o29x2871, o29x3492,
   o29x3466, o29x3449, o29x3493, o29x3023, o29x3340, o29x3494, o29x3486, o29x3030, o29x2633,
   o29x3342, o29x3495, o29x2849, o29x2915, o29x3442, o29x3391, o29x3496, o29x3327, o29x3037,
   o29x3150, o29x3497] q29x2f2_part_0146 q29x2f2_part_0167 q29x2f2_part_0184 q29x2f2_part_0205)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0207 : Tree := (.leaf [o29x2512, o29x2513, o29x3047,
    o29x2982, o29x3375, o29x2856])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0209 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0210 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0211 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0212 : Tree := (.split
    [o29x3453,o29x2513,o29x2868,o29x2761,o29x2856] q29x2f2_part_0208 q29x2f2_part_0209
    q29x2f2_part_0210 q29x2f2_part_0211)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0213 : Tree := (.leaf [o29x2513, o29x3047])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0214 : Tree := (.leaf [o29x2513,o29x2868])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0215 : Tree := (.leaf [o29x2868])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0216 : Tree := (.leaf [o29x3047,o29x3174])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0217 : Tree := (.split [o29x2545, o29x3128, o29x2982,
    o29x2564, o29x2990, o29x2999, o29x2874, o29x3152] q29x2f2_part_0213 q29x2f2_part_0214
    q29x2f2_part_0215 q29x2f2_part_0216)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0218 : Tree := (.leaf [o29x2512])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0219 : Tree := (.leaf [o29x3453])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0220 : Tree := (.leaf [o29x2564])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0221 : Tree := (.leaf [o29x3056])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0222 : Tree := (.split
    [o29x2545,o29x3047,o29x2982,o29x2990,o29x3174,o29x3440,o29x2999] q29x2f2_part_0218
    q29x2f2_part_0219 q29x2f2_part_0220 q29x2f2_part_0221)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0223 : Tree := (.split [o29x2546, o29x3046, o29x2515,
    o29x2637, o29x2983, o29x3374, o29x2987,
   o29x3052, o29x2988, o29x2459, o29x3316, o29x3157, o29x3378, o29x3423, o29x2943, o29x3054,
   o29x2535, o29x2474, o29x3515, o29x3516, o29x3004, o29x3347, o29x3427, o29x3517, o29x2632,
   o29x3021, o29x3430, o29x2501, o29x3062, o29x3518, o29x3519, o29x3435, o29x3460] q29x2f2_part_0207
    q29x2f2_part_0212 q29x2f2_part_0217 q29x2f2_part_0222)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0224 : Tree := (.leaf [o29x3046, o29x2516])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0225 : Tree := (.leaf [o29x3046])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0226 : Tree := (.leaf [o29x3046,o29x3515])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0227 : Tree := (.leaf [o29x3046,o29x3515])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0228 : Tree := (.split [o29x2513, o29x2564, o29x2459,
    o29x2906,
   o29x2761, o29x2997, o29x3440, o29x3435] q29x2f2_part_0224 q29x2f2_part_0225 q29x2f2_part_0226
    q29x2f2_part_0227)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0229 : Tree := (.leaf [o29x3437, o29x2997])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0230 : Tree := (.leaf [o29x3437,o29x2549])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0231 : Tree := (.leaf [o29x3046,o29x2988])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0232 : Tree := (.leaf [o29x3046,o29x2997])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0233 : Tree := (.split [o29x2513, o29x2855, o29x2564,
    o29x3421, o29x2906, o29x2761, o29x3449, o29x3451] q29x2f2_part_0229 q29x2f2_part_0230
    q29x2f2_part_0231 q29x2f2_part_0232)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0234 : Tree := (.leaf [o29x2564,o29x3451])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0235 : Tree := (.leaf [o29x2701,o29x3495])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0236 : Tree := (.leaf [o29x2701,o29x3022,o29x3495])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0237 : Tree := (.leaf [o29x3022])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0238 : Tree := (.split
    [o29x3046,o29x2513,o29x2988,o29x2906,o29x3107] q29x2f2_part_0234 q29x2f2_part_0235
    q29x2f2_part_0236 q29x2f2_part_0237)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0239 : Tree := (.leaf [o29x2513, o29x2564, o29x2459,
    o29x3440])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0240 : Tree := (.leaf [o29x2513,o29x2564,o29x2459,o29x3440])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0241 : Tree := (.leaf [o29x2513,o29x3521,o29x3107])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0242 : Tree := (.leaf [o29x3048,o29x2564,o29x3518])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0243 : Tree := (.split [o29x3046, o29x3377, o29x3378,
    o29x2943, o29x2997, o29x3515, o29x3430, o29x3037,
   o29x3435] q29x2f2_part_0239 q29x2f2_part_0240 q29x2f2_part_0241 q29x2f2_part_0242)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0244 : Tree := (.split [o29x2545, o29x2546, o29x2868,
    o29x3128, o29x2637, o29x2983, o29x2521, o29x3157,
   o29x3185, o29x2907, o29x3423, o29x2993, o29x2567, o29x3054, o29x2998, o29x2535, o29x2874,
   o29x3416, o29x3021, o29x3520, o29x2501] q29x2f2_part_0228 q29x2f2_part_0233 q29x2f2_part_0238
    q29x2f2_part_0243)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0245 : Tree := (.leaf [o29x3048, o29x3435])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0246 : Tree := (.leaf [o29x3435])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0247 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0248 : Tree := (.leaf [o29x3048,o29x3435])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0249 : Tree := (.split [o29x3052, o29x3423, o29x2535,
    o29x3148, o29x3064] q29x2f2_part_0245 q29x2f2_part_0246 q29x2f2_part_0247 q29x2f2_part_0248)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0250 : Tree := (.leaf [o29x2535,o29x3148])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0251 : Tree := (.leaf [o29x2868,o29x2535,o29x3495])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0252 : Tree := (.leaf [o29x2987,o29x3095])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0253 : Tree := (.leaf [o29x3148])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0254 : Tree := (.split [o29x3503,o29x2907,o29x3497]
    q29x2f2_part_0250 q29x2f2_part_0251 q29x2f2_part_0252 q29x2f2_part_0253)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0255 : Tree := (.leaf [o29x3148])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0256 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0257 : Tree := (.leaf [o29x3148])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0258 : Tree := (.leaf [o29x3148])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0259 : Tree := (.split
    [o29x3503,o29x3073,o29x2987,o29x3095,o29x3497] q29x2f2_part_0255 q29x2f2_part_0256
    q29x2f2_part_0257 q29x2f2_part_0258)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0260 : Tree := (.leaf [o29x3048])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0261 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0262 : Tree := (.leaf [o29x2980])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0263 : Tree := (.leaf [o29x2980,o29x3048])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0264 : Tree := (.split
    [o29x2987,o29x3423,o29x3148,o29x3168,o29x3064] q29x2f2_part_0260 q29x2f2_part_0261
    q29x2f2_part_0262 q29x2f2_part_0263)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0265 : Tree := (.split [o29x2545, o29x2592, o29x3046,
    o29x2515, o29x3128, o29x2983, o29x3049, o29x3319,
   o29x2988, o29x2990, o29x3509, o29x3129, o29x3157, o29x3185, o29x3378, o29x2999, o29x2874,
   o29x3290, o29x3107, o29x3022, o29x3023, o29x3355, o29x3505, o29x3370, o29x3522, o29x3037,
   o29x3523, o29x3040, o29x3152] q29x2f2_part_0249 q29x2f2_part_0254 q29x2f2_part_0259
    q29x2f2_part_0264)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0266 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0267 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0268 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0269 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0270 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0271 : Tree := (.leaf [o29x2592])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0272 : Tree := (.leaf [o29x2510,o29x2983])
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0273 : Tree := (.split
    [o29x3050,o29x2975,o29x3014,o29x3026,o29x3524] q29x2f2_part_0269 q29x2f2_part_0270
    q29x2f2_part_0271 q29x2f2_part_0272)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0274 : Tree := (.split [o29x2545, o29x3046, o29x3047,
    o29x3048, o29x2515, o29x2982, o29x2637, o29x3049,
   o29x2987, o29x3052, o29x2988, o29x2989, o29x2990, o29x3378, o29x3423, o29x2943, o29x3054,
   o29x3055, o29x3058, o29x2999, o29x3059, o29x2874, o29x3013, o29x3015, o29x3020, o29x3148,
   o29x3416, o29x3023, o29x3355, o29x3062, o29x3168, o29x3300, o29x3034, o29x3037, o29x3435]
    q29x2f2_part_0266 q29x2f2_part_0267 q29x2f2_part_0268 q29x2f2_part_0273)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0275 : Tree := (.split [o29x3044, o29x3045, o29x3338,
    o29x3315, o29x2634, o29x2985, o29x3329, o29x3454,
   o29x3333, o29x3351, o29x2640, o29x3116, o29x2890, o29x3307, o29x3113, o29x2865, o29x3444,
   o29x3424, o29x3447, o29x3484, o29x2531, o29x3084, o29x3130, o29x3127, o29x3144, o29x3057,
   o29x2908, o29x2613, o29x3511, o29x3512, o29x3455, o29x3513, o29x2878, o29x3389, o29x3151,
   o29x3261, o29x3061, o29x3099, o29x3122, o29x3345, o29x2915, o29x3442, o29x3510, o29x3514,
   o29x2863] q29x2f2_part_0223 q29x2f2_part_0244 q29x2f2_part_0265 q29x2f2_part_0274)
/-- Generated certificate helper. -/
noncomputable def q29x2f2_part_0276 : Tree := (.split [] q29x2f2_part_0040 q29x2f2_part_0125
    q29x2f2_part_0206 q29x2f2_part_0275)

/-- Generated certificate tree. -/
noncomputable def q29x2f2 : Tree := q29x2f2_part_0276
theorem okq29x2f2 : (covered 29 dirs29 (1, 0, 3) (0, 1, 0) (1, 0, 1) q29x2f2 |||
  (sunMask% [
      "8z868/18z1272/1z506/8z139/1000000008z34/8z24/200008082z41/1z32/1z30/4014z41/22",
      "8z35/104z13/a000082080008000000001z20/80200000000801802008800000001z12/300044z",
      "22/40000000015z98/50200c000e2z32/20001100014z51/114z550/8080004808z22/202z16/8",
      "00008z28/2z29/8008z24/2z49/8z132/486z41/90400086z13/3z18/2z30/4400000004z18/8z",
      "233/az25/1z180/204z34/2040000000008z801/60202z42/1010101z24/1z239/4000c2z17/8z",
      "56/2108004z551/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
