/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMasks29
public import LeanPool.SunFourSquareCubic.A273568TripleMoves29
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq29x9 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q29x9f0` for the tripleq29x9face0 case. -/
noncomputable def q29x9f0Part0000 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0001 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0002 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0003 : Tree := (.leaf [o29x8982])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0004 : Tree := (.split [o29x8978, o29x2510, o29x2511,
    o29x2557, o29x2513, o29x2514, o29x3173, o29x2517, o29x2855,
    o29x8979, o29x3421, o29x8980, o29x2532, o29x3547, o29x8981, o29x3425, o29x2542, o29x2543]
    q29x9f0Part0000 q29x9f0Part0001 q29x9f0Part0002 q29x9f0Part0003)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0005 : Tree := (.leaf [o29x8978, o29x2513, o29x8996,
    o29x3061])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0006 : Tree := (.leaf [o29x2519, o29x8998, o29x8999,
   o29x2611])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0007 : Tree := (.leaf [o29x9000,o29x2659,o29x2779,o29x2607])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0008 : Tree := (.leaf [o29x8998,o29x2659,o29x2607,o29x2612])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0009 : Tree := (.leaf
    [o29x2519,o29x2607,o29x9001,o29x2612,o29x2689])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0010 : Tree := (.split [o29x2513, o29x2653, o29x8997,
    o29x2665, o29x3695] q29x9f0Part0006 q29x9f0Part0007 q29x9f0Part0008 q29x9f0Part0009)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0011 : Tree := (.leaf [o29x8978])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0012 : Tree := (.leaf [o29x2653,o29x2659])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0013 : Tree := (.leaf [o29x8978])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0014 : Tree := (.leaf [o29x2653])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0015 : Tree := (.split
    [o29x2513,o29x2519,o29x8998,o29x8999,o29x2611,o29x9002,o29x3695] q29x9f0Part0011
    q29x9f0Part0012 q29x9f0Part0013 q29x9f0Part0014)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0016 : Tree := (.leaf [o29x3061])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0017 : Tree := (.leaf [o29x2710,o29x3695])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0018 : Tree := (.leaf [o29x2513,o29x3695])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0019 : Tree := (.leaf [o29x9003,o29x9004])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0020 : Tree := (.split [o29x2636, o29x2517, o29x2653,
    o29x2585, o29x8996, o29x2519, o29x2528, o29x8999,
   o29x2665, o29x9001] q29x9f0Part0016 q29x9f0Part0017 q29x9f0Part0018 q29x9f0Part0019)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0021 : Tree := (.split [o29x2510, o29x8983, o29x8984,
    o29x8982, o29x2557, o29x2514, o29x8985, o29x2560,
   o29x8986, o29x8987, o29x8980, o29x8988, o29x3650, o29x2566, o29x8989, o29x8990, o29x2532,
   o29x8991, o29x2926, o29x8992, o29x3547, o29x8993, o29x2574, o29x2550, o29x8994, o29x8995,
   o29x2544] q29x9f0Part0005 q29x9f0Part0010 q29x9f0Part0015 q29x9f0Part0020)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0022 : Tree := (.leaf [o29x2543])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0023 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0024 : Tree := (.leaf [o29x8982])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0026 : Tree := (.leaf [o29x8982])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0027 : Tree := (.split [] q29x9f0Part0023 q29x9f0Part0024
    q29x9f0Part0025 q29x9f0Part0026)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0032 : Tree := (.split [] q29x9f0Part0028 q29x9f0Part0029
    q29x9f0Part0030 q29x9f0Part0031)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0033 : Tree := (.leaf [o29x2543])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0034 : Tree := (.split [o29x8978, o29x2510, o29x2557,
    o29x2513, o29x2514, o29x8985, o29x9005, o29x2517,
   o29x2625, o29x3421, o29x2586, o29x2619, o29x9006, o29x2532, o29x9007, o29x8999, o29x9008,
   o29x9009, o29x3547, o29x2630, o29x3459, o29x9002, o29x3432, o29x9010] q29x9f0Part0022
    q29x9f0Part0027 q29x9f0Part0032 q29x9f0Part0033)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0035 : Tree := (.leaf [o29x8978, o29x3173, o29x3421,
    o29x8981])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0036 : Tree := (.leaf [o29x8978,
   o29x3173])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0037 : Tree := (.leaf [o29x8994,o29x9014])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0038 : Tree := (.leaf [o29x3173,o29x3061])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0039 : Tree := (.leaf [o29x3173,o29x2643])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0040 : Tree := (.split [o29x2530, o29x8990, o29x2532,
    o29x9013, o29x8995, o29x9003, o29x9004] q29x9f0Part0036 q29x9f0Part0037 q29x9f0Part0038
    q29x9f0Part0039)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0041 : Tree := (.leaf [o29x8978,o29x3173,o29x3421,o29x8981])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0042 : Tree := (.leaf [o29x8978])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0043 : Tree := (.leaf [o29x8995])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0044 : Tree := (.leaf [o29x8978])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0045 : Tree := (.leaf [o29x8978])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0046 : Tree := (.split [o29x3173, o29x2643, o29x9015,
    o29x2530, o29x8990, o29x8981, o29x9016, o29x9013,
   o29x2645, o29x9003] q29x9f0Part0042 q29x9f0Part0043 q29x9f0Part0044 q29x9f0Part0045)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0047 : Tree := (.split [o29x2510, o29x8983, o29x8984,
    o29x8982, o29x2557, o29x2514, o29x8985, o29x2636,
   o29x2554, o29x9005, o29x2517, o29x2653, o29x2585, o29x8996, o29x8987, o29x8979, o29x8980,
   o29x2619, o29x2566, o29x8989, o29x2528, o29x8999, o29x2548, o29x2535, o29x2969, o29x8993,
   o29x9001, o29x9011, o29x9012, o29x2544] q29x9f0Part0035 q29x9f0Part0040 q29x9f0Part0041
    q29x9f0Part0046)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0048 : Tree := (.split [o29x8939, o29x8940, o29x8941,
    o29x8942, o29x2456, o29x2457, o29x8943,
    o29x2458, o29x8944, o29x2749, o29x2459, o29x2460, o29x8945, o29x2774, o29x8946, o29x2466,
    o29x2467, o29x2468, o29x3423, o29x8947, o29x8948, o29x8949, o29x8950, o29x2471, o29x2475,
    o29x8951, o29x8952, o29x2477, o29x2478, o29x8953, o29x2482, o29x2483, o29x8954, o29x8955,
    o29x2484, o29x8956, o29x2486, o29x8957, o29x8958, o29x2489, o29x8959, o29x2495, o29x8960,
    o29x2496, o29x2497, o29x2498, o29x8961, o29x8962, o29x8963, o29x8964, o29x8965, o29x8966,
    o29x8967, o29x8968, o29x8969, o29x2502, o29x2938, o29x8970, o29x2751, o29x8971, o29x2970,
    o29x8972, o29x2508, o29x8973, o29x2509, o29x8974, o29x8975, o29x8976, o29x8977]
    q29x9f0Part0004 q29x9f0Part0021 q29x9f0Part0034 q29x9f0Part0047)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0049 : Tree := (.leaf [o29x2513, o29x8941,
   o29x8943, o29x8944, o29x9064, o29x9065, o29x3487, o29x2970, o29x2508, o29x9066, o29x8973,
   o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0050 : Tree := (.leaf
    [o29x2732,o29x2733,o29x9067,o29x9065,o29x2737])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0051 : Tree := (.leaf
    [o29x2732,o29x2513,o29x2733,o29x9064,o29x2567,o29x9065])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0052 : Tree := (.leaf
    [o29x2732,o29x8944,o29x9064,o29x9067,o29x2737,o29x9068])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0053 : Tree := (.split [o29x2514, o29x2636, o29x2560,
    o29x8942, o29x2457, o29x8980, o29x2774, o29x3650, o29x3423,
   o29x9060, o29x8989, o29x2597, o29x8948, o29x8997, o29x2482, o29x2841, o29x2842, o29x9061,
   o29x8966, o29x2925, o29x8969, o29x9062, o29x3695, o29x9063] q29x9f0Part0049 q29x9f0Part0050
    q29x9f0Part0051 q29x9f0Part0052)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0054 : Tree := (.leaf [o29x2514,
   o29x2733, o29x9075, o29x2749, o29x2761, o29x9076])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0055 : Tree := (.leaf [o29x3604, o29x9077, o29x2733,
    o29x2749, o29x9078, o29x2755, o29x2959, o29x9079,
   o29x9080, o29x3302, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0056 : Tree := (.leaf [o29x3604, o29x2514, o29x2733,
    o29x2749, o29x9078, o29x2761, o29x9082, o29x3296,
   o29x9080, o29x3302, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0057 : Tree := (.leaf
    [o29x2514,o29x2733,o29x9075,o29x8980,o29x9076,o29x2755,o29x2959,o29x9080,o29x3302])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0058 : Tree := (.split [o29x2732, o29x9069, o29x9070,
    o29x9071, o29x2774, o29x9060, o29x9067, o29x9065,
   o29x2597, o29x8997, o29x9072, o29x2737, o29x9073, o29x9074, o29x2746] q29x9f0Part0054
    q29x9f0Part0055 q29x9f0Part0056 q29x9f0Part0057)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0059 : Tree := (.leaf [o29x2457,
   o29x8948])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0060 : Tree := (.leaf [o29x9083,o29x9080,o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0061 : Tree := (.leaf [o29x9083,o29x2813,o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0062 : Tree := (.leaf [o29x8948])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0063 : Tree := (.split [o29x2732, o29x2513, o29x2514,
    o29x2733, o29x9069, o29x2560, o29x8942, o29x2761,
   o29x9082, o29x9065, o29x2597, o29x2737, o29x2925, o29x2746, o29x3296] q29x9f0Part0059
    q29x9f0Part0060 q29x9f0Part0061 q29x9f0Part0062)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0064 : Tree := (.leaf [o29x8942, o29x2457, o29x8944,
    o29x2597, o29x9068])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0065 : Tree := (.leaf
    [o29x9070,o29x2597,o29x9074,o29x2959,o29x9068])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0066 : Tree := (.leaf [o29x8942,o29x2457,o29x9065,o29x2597])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0067 : Tree := (.leaf
    [o29x8942,o29x9070,o29x2457,o29x8944,o29x2959,o29x9068])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0068 : Tree := (.split [o29x2732, o29x2514, o29x2636,
    o29x9075, o29x8979, o29x9071, o29x8980, o29x2774,
   o29x3650, o29x9060, o29x8989, o29x9076, o29x9067, o29x8997, o29x9072, o29x2737, o29x9073,
   o29x8969] q29x9f0Part0064 q29x9f0Part0065 q29x9f0Part0066 q29x9f0Part0067)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0069 : Tree := (.split [o29x2511,
   o29x8982, o29x8939, o29x8985, o29x8986, o29x8940, o29x2594, o29x8987, o29x2695, o29x8988,
   o29x9046, o29x9047, o29x2468, o29x2565, o29x2699, o29x9048, o29x8990, o29x9049, o29x8991,
   o29x2703, o29x8952, o29x2933, o29x9050, o29x8993, o29x9051, o29x2607, o29x9052, o29x2550,
   o29x2551, o29x9053, o29x2709, o29x3641, o29x9054, o29x9055, o29x9056, o29x9057, o29x2938,
   o29x2966, o29x2713, o29x3680, o29x9058, o29x9059, o29x2509, o29x2720, o29x8977] q29x9f0Part0053
    q29x9f0Part0058 q29x9f0Part0063 q29x9f0Part0068)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0070 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0071 : Tree := (.leaf [o29x2807])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0072 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0073 : Tree := (.leaf [o29x2807])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0074 : Tree := (.split [o29x8982,
   o29x2798, o29x9077, o29x2733, o29x9069, o29x8986, o29x2749, o29x8988, o29x9093, o29x8952,
   o29x2959, o29x9058, o29x9094, o29x9081] q29x9f0Part0070 q29x9f0Part0071 q29x9f0Part0072
    q29x9f0Part0073)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0075 : Tree := (.leaf [o29x8986, o29x8952, o29x3259,
    o29x9058, o29x9094])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0076 : Tree := (.leaf [o29x8986,o29x2814,o29x9095])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0077 : Tree := (.leaf [o29x8986,o29x9058,o29x9094])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0078 : Tree := (.leaf [o29x9095,o29x3259])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0079 : Tree := (.split [o29x2805, o29x8982, o29x2798,
    o29x9077, o29x9069, o29x8996, o29x8988, o29x3295,
   o29x9093, o29x2807, o29x9081] q29x9f0Part0075 q29x9f0Part0076 q29x9f0Part0077
    q29x9f0Part0078)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0080 : Tree := (.leaf [o29x8982,
   o29x8988, o29x2841, o29x9097])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0081 : Tree := (.leaf [o29x3268,o29x2532,o29x2807])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0082 : Tree := (.leaf
    [o29x3268,o29x9098,o29x2532,o29x9099,o29x2759])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0083 : Tree := (.leaf
    [o29x8982,o29x8988,o29x8952,o29x2807,o29x2959])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0084 : Tree := (.split [o29x2805, o29x2798, o29x9077,
    o29x2733, o29x9069, o29x8986, o29x9096, o29x2749,
   o29x9082, o29x2743, o29x9093, o29x9058, o29x3598, o29x9094, o29x9081] q29x9f0Part0080
    q29x9f0Part0081 q29x9f0Part0082 q29x9f0Part0083)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0085 : Tree := (.leaf [o29x9093, o29x9058, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0086 : Tree := (.leaf [o29x9093,o29x9100,o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0087 : Tree := (.leaf
    [o29x8986,o29x2749,o29x9093,o29x9058,o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0088 : Tree := (.leaf [o29x2836,o29x9100,o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0089 : Tree := (.split [o29x8982, o29x2798, o29x9077,
    o29x2636, o29x8996, o29x8988, o29x8997, o29x8952,
   o29x2807, o29x9095, o29x3259] q29x9f0Part0085 q29x9f0Part0086 q29x9f0Part0087
    q29x9f0Part0088)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0090 : Tree := (.split [o29x2732, o29x8983, o29x3604,
    o29x8939, o29x8985, o29x9084, o29x8940, o29x2758,
   o29x9070, o29x9085, o29x8987, o29x9086, o29x9071, o29x2774, o29x9078, o29x2775, o29x3580,
   o29x9047, o29x2468, o29x9087, o29x9067, o29x2778, o29x2737, o29x3569, o29x9088, o29x2607,
   o29x2784, o29x2578, o29x2745, o29x2494, o29x9089, o29x2966, o29x2791, o29x3680, o29x9090,
   o29x9091, o29x9079, o29x9080, o29x2720, o29x9092, o29x8977, o29x3302] q29x9f0Part0074
    q29x9f0Part0079 q29x9f0Part0084 q29x9f0Part0089)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0091 : Tree := (.leaf [o29x8982, o29x8942, o29x2808,
    o29x8952])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0092 : Tree := (.leaf
    [o29x2798,o29x2758,o29x9070,o29x3268,o29x9098,o29x2532,o29x2808,o29x9079])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0093 : Tree := (.leaf
    [o29x2546,o29x2770,o29x9107,o29x9108,o29x2532,o29x2808])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0094 : Tree := (.leaf [o29x8982,o29x9077,o29x2778,o29x8952])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0095 : Tree := (.split [o29x2805, o29x2514,
   o29x2560, o29x8987, o29x2761, o29x9106, o29x2607, o29x2580, o29x2759, o29x2751] q29x9f0Part0091
    q29x9f0Part0092 q29x9f0Part0093 q29x9f0Part0094)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0096 : Tree := (.leaf [o29x2514, o29x2580, o29x2751])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0097 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0098 : Tree := (.leaf [o29x9107,o29x2580,o29x2751])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0099 : Tree := (.leaf [o29x2580])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0100 : Tree := (.split [o29x2805, o29x2798, o29x2820,
    o29x2758, o29x9096, o29x9070, o29x3268, o29x3580,
   o29x9098, o29x2532, o29x2808, o29x3569, o29x2607, o29x2759, o29x9079, o29x3206] q29x9f0Part0096
    q29x9f0Part0097 q29x9f0Part0098 q29x9f0Part0099)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0101 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0102 : Tree := (.leaf [o29x2546,o29x3569,o29x9079])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0103 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0104 : Tree := (.leaf [o29x8987,o29x2607,o29x9079])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0105 : Tree := (.split [o29x2805, o29x2798, o29x2514,
    o29x2758, o29x2770, o29x9107, o29x2519, o29x9108,
   o29x3268, o29x3580, o29x9098, o29x2532, o29x2808, o29x2580, o29x2759, o29x2751] q29x9f0Part0101
    q29x9f0Part0102 q29x9f0Part0103 q29x9f0Part0104)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0106 : Tree := (.leaf [o29x2514, o29x2761])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0107 : Tree := (.leaf [o29x2798,o29x2820])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0108 : Tree := (.leaf [o29x2798,o29x2514,o29x9098])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0109 : Tree := (.leaf [o29x2761])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0110 : Tree := (.split [o29x3604, o29x8982, o29x9077,
    o29x9070, o29x8987, o29x8988, o29x2565, o29x9067,
   o29x8991, o29x2778, o29x2607, o29x9079, o29x3302, o29x9109] q29x9f0Part0106 q29x9f0Part0107
    q29x9f0Part0108 q29x9f0Part0109)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0111 : Tree := (.split [o29x2732, o29x8983, o29x8939,
    o29x8985, o29x2733, o29x9069, o29x8986, o29x2742,
   o29x9101, o29x2695, o29x2749, o29x9071, o29x9078, o29x9046, o29x9047, o29x9082, o29x2468,
   o29x9087, o29x2699, o29x9048, o29x8990, o29x9102, o29x9065, o29x2743, o29x9093, o29x9103,
   o29x9072, o29x2737, o29x2841, o29x9083, o29x2551, o29x2745, o29x2494, o29x9053, o29x9054,
   o29x9074, o29x2966, o29x2713, o29x9097, o29x3296, o29x3680, o29x9058, o29x9104, o29x9090,
   o29x9080, o29x9105, o29x2813, o29x8977, o29x9094, o29x9081] q29x9f0Part0095 q29x9f0Part0100
    q29x9f0Part0105 q29x9f0Part0110)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0112 : Tree := (.leaf [o29x2695, o29x8944, o29x2696,
    o29x3525, o29x2948, o29x9050, o29x9117, o29x9053, o29x9003,
   o29x9118])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0113 : Tree := (.leaf [o29x9084, o29x3284, o29x2695,
    o29x2696, o29x3525, o29x2948, o29x9050, o29x9117,
   o29x3302, o29x3280])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0114 : Tree := (.leaf
    [o29x2695,o29x2696,o29x9050,o29x9053,o29x9074,o29x3302])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0115 : Tree := (.leaf
    [o29x9084,o29x3284,o29x8944,o29x3525,o29x2948,o29x9117,o29x9118,o29x3302,o29x3280])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0116 : Tree := (.split [o29x8939, o29x8986, o29x9075,
   o29x8979, o29x3418, o29x9076, o29x9116, o29x9052, o29x9068, o29x9058, o29x8977] q29x9f0Part0112
    q29x9f0Part0113 q29x9f0Part0114 q29x9f0Part0115)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0117 : Tree := (.leaf [o29x3604, o29x8939, o29x8986,
    o29x2695,
   o29x3525])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0118 : Tree := (.leaf
    [o29x3604,o29x8939,o29x2695,o29x3245,o29x9100])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0119 : Tree := (.leaf
    [o29x3604,o29x8939,o29x2695,o29x3245,o29x9092,o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0120 : Tree := (.leaf
    [o29x2837,o29x9123,o29x3284,o29x3525,o29x2930,o29x9100,o29x2823])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0121 : Tree := (.split [o29x9084, o29x2758, o29x8996,
    o29x8979, o29x9086, o29x9078, o29x9119, o29x9048,
   o29x8990, o29x2807, o29x2948, o29x9120, o29x9117, o29x3622, o29x9121, o29x3680, o29x9122,
   o29x3701, o29x3598, o29x8977, o29x3302] q29x9f0Part0117 q29x9f0Part0118 q29x9f0Part0119
    q29x9f0Part0120)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0122 : Tree := (.leaf [o29x3604, o29x8986, o29x9075,
    o29x8979,
   o29x9065, o29x2597])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0123 : Tree := (.leaf
    [o29x3604,o29x9077,o29x8986,o29x2597,o29x2778,o29x2807,o29x9092])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0124 : Tree := (.leaf
    [o29x3604,o29x9077,o29x8986,o29x2597,o29x2778,o29x9079,o29x9092])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0125 : Tree := (.leaf
    [o29x3604,o29x8986,o29x8979,o29x9086,o29x9117,o29x9068,o29x3280])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0126 : Tree := (.split [o29x8939, o29x9084, o29x9078,
    o29x2696, o29x9087, o29x9050, o29x3680, o29x9058,
   o29x3598, o29x2720, o29x3302, o29x9081] q29x9f0Part0122 q29x9f0Part0123 q29x9f0Part0124
    q29x9f0Part0125)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0127 : Tree := (.leaf [o29x2643, o29x8944, o29x9124,
    o29x8990,
   o29x9125])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0128 : Tree := (.leaf
    [o29x2837,o29x9086,o29x9100,o29x9125,o29x3598])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0129 : Tree := (.leaf [o29x8939,o29x2791,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0130 : Tree := (.leaf
    [o29x2837,o29x2643,o29x8944,o29x9124,o29x8990,o29x9125])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0131 : Tree := (.split [o29x9123, o29x9084, o29x8986,
    o29x3284, o29x2758, o29x9075, o29x8979, o29x9078,
   o29x3525, o29x9119, o29x3418, o29x9048, o29x9116, o29x2948, o29x9117, o29x9121, o29x9118,
   o29x9122, o29x3701, o29x3302, o29x3280] q29x9f0Part0127 q29x9f0Part0128 q29x9f0Part0129
    q29x9f0Part0130)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0132 : Tree := (.split [o29x2732, o29x8983, o29x8982,
    o29x2798, o29x8985, o29x2636, o29x8940, o29x2742,
   o29x9070, o29x8987, o29x9071, o29x8980, o29x8988, o29x2774, o29x2565, o29x9060, o29x2699,
   o29x9067, o29x9049, o29x8991, o29x2703, o29x8997, o29x9072, o29x8952, o29x2737, o29x9110,
   o29x9073, o29x9111, o29x9112, o29x2755, o29x2607, o29x9061, o29x9054, o29x9055, o29x2959,
   o29x9113, o29x9114, o29x2748, o29x2718, o29x9115] q29x9f0Part0116 q29x9f0Part0121
    q29x9f0Part0126 q29x9f0Part0131)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0133 : Tree := (.split [o29x9017, o29x2557, o29x9018,
    o29x2652, o29x2653, o29x2456, o29x9000, o29x9019,
   o29x9020, o29x2656, o29x9021, o29x9022, o29x8945, o29x2547, o29x2658, o29x9023, o29x2659,
   o29x2467, o29x9024, o29x9025, o29x8947, o29x9026, o29x8950, o29x2606, o29x9027, o29x8992,
   o29x9028, o29x2661, o29x2664, o29x9029, o29x2667, o29x9030, o29x2601, o29x2602, o29x2673,
   o29x9031, o29x2590, o29x2675, o29x9032, o29x2677, o29x2605, o29x2678, o29x9033, o29x9034,
   o29x9035, o29x8968, o29x9036, o29x9037, o29x9038, o29x9039, o29x2612, o29x2685, o29x9040,
   o29x8970, o29x9041, o29x3599, o29x9042, o29x9043, o29x9044, o29x9045] q29x9f0Part0069
    q29x9f0Part0090 q29x9f0Part0111 q29x9f0Part0132)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0134 : Tree := (.leaf [o29x9158, o29x9159])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0135 : Tree := (.leaf [o29x8986,o29x2652])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0136 : Tree := (.leaf [o29x8986,o29x9158])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0137 : Tree := (.leaf [o29x8986,o29x9160])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0138 : Tree := (.split [o29x8978, o29x3689, o29x9156,
   o29x9077, o29x2864, o29x8943, o29x2459, o29x8945, o29x2761, o29x2866, o29x8999, o29x8951,
   o29x9157, o29x8952, o29x3459, o29x3438, o29x3472, o29x8972] q29x9f0Part0134 q29x9f0Part0135
    q29x9f0Part0136 q29x9f0Part0137)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0139 : Tree := (.leaf [o29x8978, o29x3689,
   o29x9156, o29x8999, o29x8951, o29x3438, o29x3472, o29x2813])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0140 : Tree := (.leaf [o29x3689, o29x2761, o29x2890,
    o29x9167, o29x2659, o29x2698, o29x9168, o29x9169,
   o29x2873, o29x2887, o29x2685, o29x9170, o29x9171, o29x9172, o29x2876, o29x2813])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0141 : Tree := (.leaf
    [o29x8978,o29x3689,o29x2890,o29x9167,o29x9173,o29x3472,o29x2813])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0142 : Tree := (.leaf [o29x9156, o29x8943, o29x9167,
    o29x2659, o29x2698, o29x9168, o29x9169, o29x8951,
   o29x8952, o29x2685, o29x9170, o29x9172, o29x2876])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0143 : Tree := (.split [o29x9077, o29x2733, o29x2864,
    o29x8986, o29x2652, o29x2826, o29x8946, o29x2866,
   o29x2928, o29x9161, o29x9106, o29x9162, o29x9163, o29x9164, o29x9165, o29x2551, o29x2745,
   o29x2966, o29x2746, o29x9058, o29x9059, o29x2509, o29x9166] q29x9f0Part0139 q29x9f0Part0140
    q29x9f0Part0141 q29x9f0Part0142)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0144 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0145 : Tree := (.leaf [o29x2890])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0146 : Tree := (.leaf [o29x2890])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0147 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0148 : Tree := (.split [o29x8978, o29x3689, o29x9156,
    o29x9077, o29x2864, o29x8986, o29x9158, o29x2761,
   o29x8999, o29x9169, o29x3475, o29x9173, o29x9157, o29x2745, o29x3438, o29x3472, o29x9058]
    q29x9f0Part0144 q29x9f0Part0145 q29x9f0Part0146 q29x9f0Part0147)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0149 : Tree := (.leaf [o29x9077, o29x9173, o29x3472])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0150 : Tree := (.leaf [o29x2659,o29x3296,o29x2876])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0151 : Tree := (.leaf [o29x3689,o29x9077,o29x3472])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0152 : Tree := (.leaf [o29x8945,o29x2876])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0153 : Tree := (.split [o29x8978, o29x9156, o29x2864,
    o29x8986, o29x8943, o29x9160, o29x8946, o29x8999,
   o29x8951, o29x8952, o29x3459, o29x8966, o29x3438, o29x9174, o29x8971, o29x8972, o29x9058]
    q29x9f0Part0149 q29x9f0Part0150 q29x9f0Part0151 q29x9f0Part0152)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0154 : Tree := (.split [o29x8939, o29x2634, o29x9069,
    o29x8940, o29x8941,
   o29x8942, o29x2457, o29x2519, o29x9143, o29x3437, o29x9108, o29x2619, o29x2774, o29x8998,
   o29x3332, o29x9144, o29x9064, o29x2467, o29x2468, o29x3423, o29x2532, o29x8948, o29x8950,
   o29x9008, o29x9145, o29x8992, o29x2471, o29x3474, o29x9146, o29x2857, o29x9147, o29x2858,
   o29x9009, o29x9148, o29x2661, o29x2477, o29x2665, o29x2483, o29x2484, o29x2617, o29x8993,
   o29x2486, o29x9149, o29x9030, o29x9150, o29x2911, o29x2611, o29x8963, o29x3151, o29x2925,
   o29x9151, o29x9010, o29x2970, o29x9152, o29x9153, o29x2508, o29x8973, o29x8974, o29x8975,
   o29x3473, o29x9154, o29x3445, o29x9155, o29x9081] q29x9f0Part0138 q29x9f0Part0143
    q29x9f0Part0148 q29x9f0Part0153)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0155 : Tree := (.leaf [o29x2634, o29x9184, o29x9167,
    o29x9185, o29x2698, o29x9146, o29x9148, o29x2477, o29x9186,
   o29x9187, o29x2911, o29x2970, o29x9171])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0156 : Tree := (.leaf [o29x2546, o29x9184, o29x9101,
    o29x9021, o29x9167, o29x2808, o29x9187, o29x9188,
   o29x9189, o29x2790, o29x9097, o29x9171, o29x9044, o29x9090])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0157 : Tree := (.leaf [o29x2546, o29x2634, o29x9184,
    o29x9101, o29x3437, o29x9167, o29x9185, o29x9148,
   o29x9186, o29x9187, o29x9188, o29x2911, o29x9190, o29x2790])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0158 : Tree := (.leaf [o29x9017, o29x9000, o29x9101,
    o29x8987, o29x9167, o29x2698, o29x9188, o29x2612,
   o29x9191, o29x9192, o29x9097, o29x9171, o29x9044])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0159 : Tree := (.split [o29x8940,
   o29x8942, o29x8945, o29x2619, o29x8998, o29x2890, o29x9064, o29x9181, o29x2567, o29x2866,
   o29x2471, o29x9168, o29x9169, o29x2661, o29x9106, o29x9182, o29x3643, o29x9164, o29x9183,
   o29x3320, o29x3151, o29x2902, o29x2925, o29x2901, o29x9152, o29x8974, o29x3445] q29x9f0Part0155
    q29x9f0Part0156 q29x9f0Part0157 q29x9f0Part0158)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0160 : Tree := (.leaf [o29x8942, o29x2890, o29x9167,
   o29x9168, o29x9169, o29x2486, o29x3151, o29x2901, o29x9171, o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0161 : Tree := (.leaf
    [o29x2732,o29x8983,o29x9096,o29x2770,o29x2890,o29x3580,o29x9026,o29x2899,o29x9190])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0162 : Tree := (.leaf [o29x3253, o29x8942, o29x9096,
    o29x2770, o29x2890, o29x9167, o29x3580, o29x2866,
   o29x9169, o29x9190, o29x2678, o29x9196])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0163 : Tree := (.leaf
    [o29x2732,o29x8983,o29x8942,o29x2770,o29x9026,o29x2661])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0164 : Tree := (.split [o29x2546, o29x2805, o29x9193,
    o29x2456, o29x9000, o29x9101, o29x9107, o29x9071,
   o29x8945, o29x9078, o29x2808, o29x9194, o29x9188, o29x3466, o29x2896, o29x9195, o29x9189,
   o29x3472, o29x9097, o29x9043, o29x9044, o29x9090] q29x9f0Part0160 q29x9f0Part0161
    q29x9f0Part0162 q29x9f0Part0163)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0165 : Tree := (.leaf [o29x2634,
   o29x2619, o29x3520])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0166 : Tree := (.leaf
    [o29x2904,o29x2456,o29x9107,o29x2896,o29x9044])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0167 : Tree := (.leaf
    [o29x9197,o29x2634,o29x2904,o29x9107,o29x2619])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0168 : Tree := (.leaf [o29x2456,o29x9107,o29x9097,o29x9044])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0169 : Tree := (.split [o29x2546, o29x2805, o29x8942,
    o29x9184, o29x9101, o29x2890, o29x9167, o29x2866,
   o29x2808, o29x2471, o29x9168, o29x9169, o29x9187, o29x9182, o29x9188, o29x9190, o29x3151,
   o29x9151, o29x9195, o29x9189, o29x9010, o29x2790, o29x9090, o29x8974] q29x9f0Part0165
    q29x9f0Part0166 q29x9f0Part0167 q29x9f0Part0168)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0170 : Tree := (.leaf [o29x8987, o29x9169, o29x2661,
    o29x2486, o29x9199, o29x9164, o29x3151,
   o29x2925, o29x9191, o29x9200, o29x9152, o29x8975, o29x3445])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0171 : Tree := (.leaf [o29x2546, o29x2805, o29x2732,
    o29x9018, o29x9107, o29x9071, o29x9026, o29x2808,
   o29x9201, o29x2661, o29x2678])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0172 : Tree := (.leaf [o29x2546, o29x2805, o29x9184,
    o29x9107, o29x2890, o29x2808, o29x9169, o29x2661,
   o29x3151, o29x9189, o29x2790, o29x9090, o29x8975])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0173 : Tree := (.leaf [o29x2732, o29x9018, o29x8987,
    o29x9024, o29x9026, o29x2808, o29x9201, o29x2661,
   o29x2486, o29x2673, o29x2607, o29x2678, o29x3151, o29x2925, o29x9191, o29x3445])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0174 : Tree := (.split [o29x9017, o29x8942, o29x9000,
    o29x9101, o29x9021, o29x8945, o29x9047, o29x2698,
   o29x9181, o29x2567, o29x2471, o29x9028, o29x9106, o29x9194, o29x9188, o29x3320, o29x3681,
   o29x8963, o29x2902, o29x9195, o29x2612, o29x9198, o29x2901, o29x9097, o29x9043, o29x9171,
   o29x9044] q29x9f0Part0170 q29x9f0Part0171 q29x9f0Part0172 q29x9f0Part0173)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0175 : Tree := (.split [o29x8939, o29x2733, o29x9069,
    o29x8986, o29x2652, o29x2519, o29x2826, o29x9108,
   o29x9022, o29x9175, o29x2761, o29x2659, o29x8946, o29x2467, o29x9082, o29x2468, o29x9098,
   o29x2699, o29x9048, o29x8990, o29x9102, o29x2532, o29x9065, o29x2606, o29x8992, o29x2828,
   o29x9176, o29x9147, o29x2858, o29x2664, o29x9177, o29x2665, o29x2617, o29x2883, o29x9162,
   o29x9178, o29x9030, o29x2488, o29x9083, o29x2611, o29x2873, o29x2551, o29x2675, o29x2745,
   o29x2605, o29x9179, o29x2887, o29x9057, o29x2685, o29x9180, o29x2966, o29x2713, o29x2746,
   o29x3328, o29x9058, o29x9059, o29x9172, o29x9105, o29x2813, o29x9081] q29x9f0Part0159
    q29x9f0Part0164 q29x9f0Part0169 q29x9f0Part0174)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0176 : Tree := (.leaf [o29x9197, o29x9156])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0177 : Tree := (.leaf [o29x9197,o29x2713])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0178 : Tree := (.leaf [o29x9197,o29x2864])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0179 : Tree := (.leaf [o29x9197,o29x2864])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0180 : Tree := (.split [o29x2545, o29x3421, o29x2867,
    o29x9173, o29x9202, o29x3320,
   o29x3472] q29x9f0Part0176 q29x9f0Part0177 q29x9f0Part0178 q29x9f0Part0179)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0181 : Tree := (.leaf [o29x9173])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0182 : Tree := (.leaf [o29x9187])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0183 : Tree := (.leaf [o29x9101,o29x9173])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0184 : Tree := (.leaf [o29x9187])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0185 : Tree := (.split [o29x9197, o29x8939, o29x2904,
    o29x9203, o29x9184, o29x9204, o29x2790, o29x2966,
   o29x2713, o29x3472, o29x9090] q29x9f0Part0181 q29x9f0Part0182 q29x9f0Part0183
    q29x9f0Part0184)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0186 : Tree := (.leaf [o29x2545])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0187 : Tree := (.leaf [o29x9090,o29x9206])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0188 : Tree := (.leaf [o29x9206])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0189 : Tree := (.leaf [o29x2713])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0190 : Tree := (.split [o29x9197, o29x8939, o29x2904,
    o29x9203, o29x9184, o29x3130, o29x2857, o29x9173,
   o29x9205, o29x3472] q29x9f0Part0186 q29x9f0Part0187 q29x9f0Part0188 q29x9f0Part0189)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0191 : Tree := (.leaf [o29x3437, o29x3421, o29x9173,
    o29x9202,
   o29x3472])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0192 : Tree := (.leaf [o29x3437,o29x9190,o29x3472,o29x9090])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0193 : Tree := (.leaf [o29x9197,o29x9173,o29x3472])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0194 : Tree := (.leaf [o29x2509])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0195 : Tree := (.split [o29x8939, o29x9184, o29x9048,
    o29x8990, o29x2867, o29x9148, o29x9106, o29x3320,
   o29x9057, o29x2685, o29x2966, o29x2713] q29x9f0Part0191 q29x9f0Part0192 q29x9f0Part0193
    q29x9f0Part0194)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0196 : Tree := (.split [o29x2546, o29x9077, o29x2634,
    o29x2733, o29x9069, o29x8986, o29x8940, o29x8941,
   o29x8942, o29x9158, o29x2519, o29x2826, o29x9108, o29x2619, o29x8998, o29x2761, o29x2890,
   o29x9167, o29x2532, o29x2866, o29x2606, o29x8992, o29x2471, o29x9168, o29x9176, o29x9147,
   o29x2908, o29x2858, o29x9169, o29x2661, o29x9161, o29x2617, o29x9162, o29x9178, o29x9030,
   o29x2911, o29x9164, o29x2611, o29x2873, o29x2551, o29x2675, o29x2745, o29x3520, o29x3151,
   o29x2887, o29x9010, o29x2746, o29x2915, o29x9059, o29x9172, o29x8974, o29x3445, o29x9105,
   o29x2813, o29x9081] q29x9f0Part0180 q29x9f0Part0185 q29x9f0Part0190 q29x9f0Part0195)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0197 : Tree := (.leaf [o29x9156, o29x2634, o29x9005,
    o29x8941, o29x2826,
   o29x2459, o29x8980, o29x9201, o29x2568, o29x2858, o29x9211, o29x3459])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0198 : Tree := (.leaf [o29x2456, o29x9143, o29x8987,
    o29x2826, o29x2928, o29x2828, o29x9201, o29x2568,
   o29x2858, o29x9057])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0199 : Tree := (.leaf [o29x2634, o29x9143, o29x2826,
    o29x2928, o29x2828, o29x2857, o29x2858, o29x9211,
   o29x9164, o29x3296, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0200 : Tree := (.leaf [o29x2558, o29x2634, o29x9005,
    o29x2456, o29x8987, o29x8980, o29x9201, o29x2568,
   o29x8958, o29x8976])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0201 : Tree := (.split [o29x8982,
   o29x2733, o29x9069, o29x2517, o29x2457, o29x9208, o29x2519, o29x8943, o29x9108, o29x2619,
   o29x8988, o29x2774, o29x8998, o29x9185, o29x8948, o29x9146, o29x9009, o29x2703, o29x8952,
   o29x9149, o29x9182, o29x9209, o29x2911, o29x8962, o29x8966, o29x2970, o29x8972, o29x9210,
   o29x2508, o29x8973, o29x8974] q29x9f0Part0197 q29x9f0Part0198 q29x9f0Part0199
    q29x9f0Part0200)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0202 : Tree := (.leaf [o29x9018, o29x2457, o29x2519,
    o29x9108, o29x2619,
   o29x8998, o29x3423, o29x8948, o29x2568, o29x2703, o29x8966, o29x2970, o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0203 : Tree := (.leaf [o29x2511, o29x9017, o29x9108,
    o29x9082, o29x2703, o29x3570, o29x2607, o29x9043,
   o29x2813, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0204 : Tree := (.leaf [o29x9017, o29x9108, o29x8998,
    o29x9082, o29x2828, o29x9176, o29x9147, o29x3570,
   o29x9188, o29x8974, o29x2813, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0205 : Tree := (.leaf [o29x2511, o29x9017, o29x9049,
    o29x8948, o29x2703, o29x2933, o29x3570, o29x2607,
   o29x8966, o29x8974])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0206 : Tree := (.split [o29x8982, o29x2733, o29x9069,
    o29x9000, o29x8987, o29x2826, o29x2761, o29x9047,
   o29x8991, o29x9027, o29x9201, o29x8952, o29x9162, o29x9178, o29x2873, o29x2675, o29x8962,
   o29x2612, o29x9057, o29x2685, o29x9191, o29x9212, o29x9200, o29x9192, o29x2746, o29x3296,
   o29x9210, o29x9044, o29x9172] q29x9f0Part0202 q29x9f0Part0203 q29x9f0Part0204
    q29x9f0Part0205)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0207 : Tree := (.leaf [o29x8982, o29x2634, o29x8943,
    o29x3437, o29x2774, o29x9167,
   o29x3423, o29x2866, o29x9146, o29x2857, o29x8951, o29x9148, o29x8952, o29x2911, o29x9164,
   o29x8966, o29x9210, o29x2508, o29x8973, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0208 : Tree := (.leaf [o29x9000, o29x8987, o29x2761,
    o29x2890, o29x9082, o29x2866, o29x9168, o29x9176,
   o29x9169, o29x9148, o29x8952, o29x9183, o29x8966, o29x2612, o29x2887, o29x9191, o29x9192,
   o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0209 : Tree := (.leaf [o29x2634, o29x2761, o29x2890,
    o29x9167, o29x2866, o29x9168, o29x2908, o29x9169,
   o29x9148, o29x2911, o29x9164, o29x9183, o29x9165, o29x2887, o29x9081])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0210 : Tree := (.leaf [o29x8982, o29x2456, o29x9000,
    o29x8943, o29x8987, o29x3423, o29x8991, o29x9146,
   o29x2703, o29x9148, o29x8952, o29x9164, o29x8966, o29x9210, o29x2508, o29x8973])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0211 : Tree := (.split [o29x2733, o29x9069, o29x2519,
    o29x2826, o29x9108, o29x2619, o29x8998, o29x9185,
   o29x8948, o29x2928, o29x2828, o29x2858, o29x9009, o29x2617, o29x9149, o29x9162, o29x9182,
   o29x9178, o29x2873, o29x2675, o29x9057, o29x2685, o29x2746, o29x2970, o29x3296, o29x9172,
   o29x8974, o29x2813] q29x9f0Part0207 q29x9f0Part0208 q29x9f0Part0209 q29x9f0Part0210)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0212 : Tree := (.leaf [o29x2733, o29x8941, o29x9208,
    o29x8943, o29x8944,
   o29x2619, o29x2774, o29x8998, o29x3547, o29x2589, o29x8958, o29x8971, o29x8972, o29x8976])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0213 : Tree := (.leaf [o29x2511, o29x9017, o29x2733,
    o29x9069, o29x9000, o29x8943, o29x8980, o29x2774,
   o29x9060, o29x9044])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0214 : Tree := (.leaf [o29x2733, o29x9069, o29x9000,
    o29x9208, o29x8943, o29x2826, o29x2619, o29x8998,
   o29x9185, o29x2928])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0215 : Tree := (.leaf [o29x8983, o29x8941, o29x9000,
    o29x8943, o29x8944, o29x2774, o29x9047, o29x9024,
   o29x9060, o29x8997, o29x3547, o29x2589, o29x8958, o29x8964, o29x8972, o29x9044, o29x8976])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0216 : Tree := (.split [o29x8982, o29x9018, o29x2594,
    o29x2456, o29x2457, o29x8987, o29x9213, o29x8988,
   o29x3650, o29x3423, o29x9049, o29x8948, o29x8991, o29x9201, o29x2568, o29x2703, o29x8952,
   o29x2607, o29x2675, o29x8962, o29x8966, o29x9214, o29x2612, o29x9057, o29x9191, o29x2970,
   o29x9210, o29x8973, o29x8974] q29x9f0Part0212 q29x9f0Part0213 q29x9f0Part0214
    q29x9f0Part0215)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0217 : Tree := (.split [o29x8939, o29x8986, o29x8940,
    o29x8942, o29x2652, o29x2653, o29x9022, o29x8945,
   o29x2659, o29x8946, o29x9064, o29x2698, o29x2467, o29x2468, o29x9181, o29x2699, o29x9048,
   o29x8990, o29x2567, o29x2532, o29x9065, o29x9008, o29x9145, o29x8992, o29x2471, o29x2661,
   o29x2477, o29x2665, o29x2486, o29x9106, o29x9030, o29x3643, o29x2601, o29x2611, o29x2551,
   o29x2745, o29x3500, o29x2498, o29x9207, o29x9033, o29x8963, o29x3151, o29x2902, o29x2925,
   o29x2502, o29x2938, o29x9170, o29x2901, o29x2966, o29x2713, o29x9058, o29x9152, o29x9171,
   o29x9045, o29x9059, o29x2509, o29x8975, o29x2876, o29x3445, o29x2720] q29x9f0Part0201
    q29x9f0Part0206 q29x9f0Part0211 q29x9f0Part0216)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0218 : Tree := (.split [o29x2557, o29x2513, o29x2514,
    o29x8985, o29x2560, o29x9019, o29x2656, o29x2749,
   o29x9126, o29x9046, o29x9006, o29x8989, o29x9127, o29x2743, o29x2597, o29x9103, o29x9128,
   o29x2609, o29x2610, o29x9129, o29x9130, o29x2779, o29x2840, o29x2841, o29x2842, o29x9051,
   o29x2843, o29x2635, o29x2602, o29x2603, o29x9131, o29x9132, o29x2707, o29x2550, o29x2580,
   o29x2759, o29x9133, o29x2844, o29x9134, o29x9135, o29x9053, o29x9034, o29x2845, o29x9035,
   o29x3641, o29x2846, o29x9136, o29x9137, o29x2583, o29x3695, o29x9138, o29x2847, o29x2848,
   o29x9139, o29x2751, o29x3680, o29x3696, o29x9140, o29x9141, o29x2850, o29x9042, o29x9142,
   o29x2795, o29x8977, o29x2853] q29x9f0Part0154 q29x9f0Part0175 q29x9f0Part0196
    q29x9f0Part0217)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0219 : Tree := (.leaf [o29x8940, o29x2946, o29x9228,
    o29x3429, o29x2645,
   o29x3560])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0220 : Tree := (.leaf [o29x8940,o29x3560])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0221 : Tree := (.leaf [o29x8940,o29x9048,o29x3560])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0222 : Tree := (.leaf [o29x2947,o29x2946,o29x3056,o29x3560])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0223 : Tree := (.split [o29x8984, o29x3173, o29x9005,
    o29x9015, o29x2460, o29x8948, o29x9227, o29x2535,
   o29x2537, o29x3639, o29x2496] q29x9f0Part0219 q29x9f0Part0220 q29x9f0Part0221
    q29x9f0Part0222)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0224 : Tree := (.leaf [o29x8984, o29x2947, o29x2585,
    o29x9227,
   o29x2535, o29x9229])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0225 : Tree := (.leaf
    [o29x9017,o29x8984,o29x2973,o29x2947,o29x9021,o29x9067,o29x3546])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0226 : Tree := (.leaf [o29x8984,o29x9230,o29x9048])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0227 : Tree := (.leaf
    [o29x8984,o29x2973,o29x2947,o29x9230,o29x3546,o29x9227,o29x9229])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0228 : Tree := (.split [o29x8940, o29x2656, o29x2460,
    o29x2698, o29x9024, o29x9025, o29x2661, o29x2778,
   o29x2950, o29x2948, o29x3639, o29x2496] q29x9f0Part0224 q29x9f0Part0225 q29x9f0Part0226
    q29x9f0Part0227)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0229 : Tree := (.leaf [o29x8985, o29x3173, o29x9005,
    o29x9015, o29x2532, o29x3639])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0230 : Tree := (.leaf [o29x9024,o29x9025,o29x2532,o29x3639])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0231 : Tree := (.leaf
    [o29x8985,o29x9005,o29x2736,o29x2530,o29x2532,o29x9013])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0232 : Tree := (.leaf
    [o29x9015,o29x2736,o29x9025,o29x9227,o29x3639])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0233 : Tree := (.split [o29x8984, o29x8940, o29x2585,
    o29x2460, o29x2467, o29x9048, o29x8948, o29x2535,
   o29x2576, o29x2496] q29x9f0Part0229 q29x9f0Part0230 q29x9f0Part0231 q29x9f0Part0232)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0234 : Tree := (.leaf [o29x2973, o29x3173, o29x2467,
    o29x3056, o29x2535, o29x3359, o29x2496])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0235 : Tree := (.leaf
    [o29x2973,o29x8940,o29x9230,o29x3546,o29x2950,o29x3359,o29x2496])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0236 : Tree := (.leaf
    [o29x2973,o29x3173,o29x8940,o29x2460,o29x2467,o29x2535,o29x3359,o29x2496])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0237 : Tree := (.leaf
    [o29x2973,o29x3173,o29x9231,o29x2806,o29x3546,o29x2535,o29x3359])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0238 : Tree := (.split [o29x8984, o29x2947, o29x9015,
    o29x2656, o29x2951, o29x9227, o29x9229, o29x3639,
   o29x3560] q29x9f0Part0234 q29x9f0Part0235 q29x9f0Part0236 q29x9f0Part0237)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0239 : Tree := (.split [o29x2510,
   o29x2514, o29x9123, o29x2554, o29x2643, o29x8941, o29x2455, o29x2742, o29x2457, o29x9223,
   o29x2459, o29x8988, o29x3461, o29x2468, o29x3423, o29x2971, o29x8989, o29x9102, o29x9103,
   o29x2977, o29x2471, o29x9173, o29x3381, o29x3176, o29x2477, o29x8954, o29x2484, o29x2969,
   o29x9149, o29x8957, o29x9224, o29x9001, o29x8958, o29x2590, o29x2495, o29x8960, o29x9225,
   o29x8964, o29x8965, o29x9011, o29x9226, o29x9003, o29x2544, o29x3640, o29x9118, o29x9004]
    q29x9f0Part0223 q29x9f0Part0228 q29x9f0Part0233 q29x9f0Part0238)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0240 : Tree := (.leaf [o29x2514, o29x2973, o29x2457,
    o29x9223, o29x9086,
   o29x8989, o29x3546, o29x8954, o29x2484, o29x3640])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0241 : Tree := (.leaf [o29x2732,o29x9070,o29x9086])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0242 : Tree := (.leaf [o29x2732,o29x2514,o29x8989,o29x2484])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0243 : Tree := (.leaf
    [o29x2973,o29x9223,o29x9086,o29x3530,o29x3546,o29x2484,o29x3640])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0244 : Tree := (.split [o29x2972, o29x3452, o29x2455,
    o29x3284, o29x2459, o29x9022, o29x3461, o29x9234,
   o29x2975, o29x2606, o29x2977, o29x2471, o29x9229, o29x9235, o29x9125, o29x2551, o29x8960,
   o29x9236, o29x2684, o29x2508] q29x9f0Part0240 q29x9f0Part0241 q29x9f0Part0242
    q29x9f0Part0243)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0245 : Tree := (.leaf [o29x2551, o29x2508])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0246 : Tree := (.leaf [o29x2837,o29x9119,o29x9048,o29x3701])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0247 : Tree := (.leaf [o29x2758,o29x3701])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0248 : Tree := (.leaf [o29x2837,o29x2758,o29x2589,o29x3701])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0249 : Tree := (.split [o29x2732, o29x3284, o29x9070,
    o29x9071, o29x9022, o29x2467, o29x3530, o29x2606,
   o29x2778, o29x9125, o29x9117, o29x9112, o29x9121, o29x3280] q29x9f0Part0245 q29x9f0Part0246
    q29x9f0Part0247 q29x9f0Part0248)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0250 : Tree := (.leaf [o29x2972, o29x8939, o29x2514,
    o29x2455, o29x8989,
   o29x9235])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0251 : Tree := (.leaf [o29x9048,o29x9117,o29x9112])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0252 : Tree := (.leaf
    [o29x8939,o29x2514,o29x2696,o29x9050,o29x9117,o29x9112])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0253 : Tree := (.leaf
    [o29x2972,o29x9235,o29x9117,o29x9112,o29x9121,o29x2508])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0254 : Tree := (.split [o29x2732, o29x3284, o29x9070,
    o29x9071, o29x9022, o29x2467, o29x3530, o29x2606,
   o29x9125, o29x2755, o29x2551] q29x9f0Part0250 q29x9f0Part0251 q29x9f0Part0252
    q29x9f0Part0253)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0255 : Tree := (.leaf [o29x2974, o29x9070, o29x2606,
   o29x2977, o29x2551])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0256 : Tree := (.leaf [o29x2732,o29x9070,o29x2606])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0257 : Tree := (.leaf [o29x2732,o29x9070,o29x9022])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0258 : Tree := (.leaf
    [o29x2974,o29x9070,o29x2977,o29x9237,o29x2949])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0259 : Tree := (.split [o29x2972, o29x3452, o29x2973,
    o29x2517, o29x9086, o29x9234, o29x2975, o29x3530,
   o29x3637, o29x3546, o29x3271, o29x2471, o29x3638, o29x9229, o29x9235, o29x9125, o29x9112,
   o29x8960, o29x9236, o29x3640, o29x2508, o29x9091] q29x9f0Part0255 q29x9f0Part0256
    q29x9f0Part0257 q29x9f0Part0258)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0260 : Tree := (.split [o29x9017, o29x2798, o29x9123,
    o29x2643, o29x8940, o29x2652, o29x2742, o29x9230,
   o29x2656, o29x9021, o29x8945, o29x8988, o29x3525, o29x9124, o29x2658, o29x9023, o29x3527,
   o29x2698, o29x9024, o29x9025, o29x9060, o29x2699, o29x9067, o29x3420, o29x2661, o29x9072,
   o29x2737, o29x2779, o29x9110, o29x2948, o29x2909, o29x2955, o29x9224, o29x2607, o29x2590,
   o29x9232, o29x3639, o29x2496, o29x9233, o29x9034, o29x9054, o29x9037, o29x9055, o29x2612,
   o29x9003, o29x2957, o29x2958, o29x9118, o29x2959, o29x9113, o29x9122, o29x9114, o29x2961]
    q29x9f0Part0244 q29x9f0Part0249 q29x9f0Part0254 q29x9f0Part0259)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0261 : Tree := (.leaf [o29x2560, o29x2585, o29x2528,
    o29x2535,
   o29x9004])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0262 : Tree := (.leaf
    [o29x9000,o29x9060,o29x9110,o29x9004,o29x2689])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0263 : Tree := (.leaf [o29x2560,o29x2585,o29x2710,o29x2689])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0264 : Tree := (.leaf [o29x2643,o29x2585,o29x2535,o29x2959])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0265 : Tree := (.split [o29x2510, o29x8984, o29x8985,
    o29x8943, o29x2749,
   o29x2459, o29x2468, o29x2532, o29x8948, o29x2471, o29x9238, o29x2665, o29x2969, o29x9014,
   o29x9226, o29x9003, o29x2544, o29x2970] q29x9f0Part0261 q29x9f0Part0262 q29x9f0Part0263
    q29x9f0Part0264)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0266 : Tree := (.leaf [o29x9123, o29x2975,
   o29x9064, o29x9173, o29x2955, o29x2589, o29x9053])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0267 : Tree := (.leaf
    [o29x2798,o29x9070,o29x3525,o29x2955,o29x2675,o29x9053,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0268 : Tree := (.leaf
    [o29x2975,o29x9064,o29x2597,o29x2675,o29x9053,o29x8977])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0269 : Tree := (.leaf
    [o29x2798,o29x3525,o29x2975,o29x3527,o29x2955,o29x2589,o29x2675,o29x9121])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0270 : Tree := (.split [o29x2732, o29x9017, o29x2825,
    o29x9239, o29x9021, o29x3418, o29x2659, o29x2467,
   o29x2468, o29x9060, o29x9067, o29x2606, o29x9072, o29x9029, o29x2607, o29x8964, o29x9034,
   o29x9054, o29x9036, o29x9056, o29x9003, o29x2959, o29x9044] q29x9f0Part0266 q29x9f0Part0267
    q29x9f0Part0268 q29x9f0Part0269)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0271 : Tree := (.leaf [o29x2510, o29x8984, o29x2842,
   o29x3695])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0272 : Tree := (.leaf [o29x2732,o29x9017,o29x2675,o29x9054])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0273 : Tree := (.leaf
    [o29x2842,o29x9054,o29x2544,o29x3695,o29x8971,o29x2720])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0274 : Tree := (.leaf [o29x9017, o29x9123, o29x9021,
    o29x3461, o29x9173, o29x3381, o29x9224, o29x9003,
   o29x2544, o29x9118])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0275 : Tree := (.split [o29x8985, o29x2560, o29x9000,
    o29x8943, o29x2459, o29x2975, o29x2659, o29x9064,
   o29x2467, o29x2468, o29x9060, o29x2532, o29x2597, o29x8948, o29x2606, o29x9029, o29x2665,
   o29x2607, o29x2589, o29x8964, o29x9053, o29x9034, o29x2710, o29x9056, o29x3487, o29x2970,
   o29x3680, o29x8972, o29x8973, o29x8974, o29x8977] q29x9f0Part0271 q29x9f0Part0272
    q29x9f0Part0273 q29x9f0Part0274)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0276 : Tree := (.leaf [o29x2510, o29x8984, o29x2468,
    o29x2544, o29x3640])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0277 : Tree := (.leaf
    [o29x2732,o29x9017,o29x2798,o29x2972,o29x3525,o29x9173,o29x9235,o29x2779])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0278 : Tree := (.leaf
    [o29x2732,o29x9017,o29x2468,o29x9067,o29x9173,o29x9029])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0279 : Tree := (.leaf
    [o29x2732,o29x9017,o29x2798,o29x2972,o29x3452])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0280 : Tree := (.split [o29x9123, o29x2643, o29x9230,
    o29x9223, o29x9021, o29x2459, o29x3461, o29x9124,
   o29x2975, o29x9064, o29x3527, o29x9060, o29x2606, o29x2471, o29x3381, o29x9072, o29x9125,
   o29x2955, o29x9224, o29x8964, o29x9121, o29x9003, o29x9118, o29x2959, o29x2689] q29x9f0Part0276
    q29x9f0Part0277 q29x9f0Part0278 q29x9f0Part0279)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0281 : Tree := (.split [o29x2557, o29x8939, o29x2514,
    o29x8940, o29x8941, o29x2455, o29x9158, o29x2653,
   o29x2457, o29x2460, o29x8945, o29x8988, o29x2658, o29x8946, o29x2698, o29x9024, o29x9025,
   o29x8989, o29x9048, o29x8992, o29x8997, o29x2661, o29x2477, o29x2950, o29x2840, o29x2667,
   o29x2576, o29x8958, o29x2551, o29x8969, o29x2766, o29x2612, o29x9136, o29x2684, o29x2508,
   o29x9059, o29x2509, o29x8976] q29x9f0Part0265 q29x9f0Part0270 q29x9f0Part0275
    q29x9f0Part0280)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0282 : Tree := (.leaf [o29x8984, o29x9231, o29x2749,
   o29x3234, o29x2951])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0283 : Tree := (.leaf
    [o29x9017,o29x9084,o29x9021,o29x3234,o29x2779,o29x9244])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0284 : Tree := (.leaf [o29x8984,o29x9021,o29x2749,o29x2496])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0285 : Tree := (.leaf
    [o29x9017,o29x9084,o29x9021,o29x3234,o29x2779,o29x9244])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0286 : Tree := (.split [o29x2510, o29x2514, o29x2455,
    o29x2457, o29x9223, o29x8988, o29x2468, o29x8989, o29x9102,
   o29x9227, o29x3630, o29x3359, o29x8958, o29x8964] q29x9f0Part0282 q29x9f0Part0283
    q29x9f0Part0284 q29x9f0Part0285)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0287 : Tree := (.leaf [o29x9223, o29x3630, o29x2537])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0288 : Tree := (.leaf [o29x3271,o29x9037])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0289 : Tree := (.leaf [o29x9223,o29x2496,o29x9037])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0290 : Tree := (.leaf [o29x9223,o29x3630,o29x2537])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0291 : Tree := (.split [o29x9017, o29x2798, o29x9084,
    o29x8940, o29x9021, o29x8988, o29x3530, o29x9067,
   o29x2779, o29x2949, o29x2958, o29x9091] q29x9f0Part0287 q29x9f0Part0288 q29x9f0Part0289
    q29x9f0Part0290)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0292 : Tree := (.leaf [o29x2510, o29x2468,
   o29x3423, o29x3359])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0293 : Tree := (.leaf [o29x2798,o29x3530,o29x2949])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0294 : Tree := (.leaf [o29x2460,o29x2468,o29x2779])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0295 : Tree := (.leaf
    [o29x9084,o29x2468,o29x2779,o29x2537,o29x3359])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0296 : Tree := (.split [o29x9017, o29x2514, o29x8940,
    o29x2455, o29x2457, o29x9223, o29x9021, o29x8988,
   o29x8989, o29x9227, o29x8954, o29x2496, o29x8964, o29x9244] q29x9f0Part0292 q29x9f0Part0293
    q29x9f0Part0294 q29x9f0Part0295)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0297 : Tree := (.leaf [o29x2510, o29x2514, o29x9102])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0298 : Tree := (.leaf [o29x8940,o29x9091])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0299 : Tree := (.leaf [o29x8940,o29x8964])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0300 : Tree := (.leaf [o29x3056])
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0301 : Tree := (.split [o29x9017, o29x9084, o29x2455,
    o29x9223, o29x9021, o29x8988, o29x3234, o29x2468,
   o29x3530, o29x9227, o29x2779, o29x3630, o29x2949, o29x2953, o29x2537, o29x9244, o29x2958]
    q29x9f0Part0297 q29x9f0Part0298 q29x9f0Part0299 q29x9f0Part0300)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0302 : Tree := (.split [o29x2972, o29x3452, o29x9123,
    o29x2973, o29x2643, o29x2517, o29x2652, o29x2947,
   o29x2742, o29x2974, o29x9230, o29x2656, o29x9086, o29x9234, o29x3525, o29x9124, o29x2658,
   o29x2975, o29x9023, o29x3527, o29x2806, o29x2736, o29x9025, o29x9060, o29x2699, o29x3637,
   o29x3546, o29x2977, o29x3420, o29x2471, o29x3638, o29x9229, o29x9235, o29x2778, o29x9125,
   o29x2737, o29x9240, o29x2840, o29x2948, o29x2484, o29x2955, o29x9112, o29x2589, o29x9241,
   o29x2590, o29x8960, o29x3639, o29x9233, o29x8965, o29x9236, o29x9242, o29x9243, o29x9003,
   o29x3640, o29x9118, o29x2959, o29x9122, o29x9114, o29x2508, o29x2961, o29x9080] q29x9f0Part0286
    q29x9f0Part0291 q29x9f0Part0296 q29x9f0Part0301)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0303 : Tree := (.split [o29x8983, o29x8982, o29x2636,
    o29x8986, o29x2456, o29x9075, o29x2596, o29x8987,
   o29x8979, o29x8944, o29x8980, o29x2774, o29x9215, o29x3650, o29x2565, o29x2566, o29x8990,
   o29x9076, o29x9116, o29x9049, o29x9026, o29x8991, o29x2548, o29x2931, o29x9216, o29x2703,
   o29x2839, o29x8952, o29x2664, o29x2599, o29x2482, o29x2933, o29x8955, o29x8993, o29x9217,
   o29x9218, o29x2709, o29x8968, o29x2936, o29x2583, o29x9219, o29x2646, o29x2938, o29x8970,
   o29x9068, o29x9220, o29x9210, o29x2718, o29x9221, o29x2941, o29x9222] q29x9f0Part0239
    q29x9f0Part0260 q29x9f0Part0281 q29x9f0Part0302)
/-- Generated certificate helper. -/
noncomputable def q29x9f0Part0304 : Tree := (.split [] q29x9f0Part0048 q29x9f0Part0133
    q29x9f0Part0218 q29x9f0Part0303)

/-- Generated certificate tree. -/
noncomputable def q29x9f0 : Tree := q29x9f0Part0304
theorem okq29x9f0 : (covered 29 dirs29 (4, 1, 2) (1, 0, 0) (0, 1, 1) q29x9f0 |||
  (sunMask% [
      "10252z29/29z16/2z17/8000000012000004z77/14z22/2z30/2022008z32/4401z32/401z11/4",
      "z19/404z36/8z69/9012z27/4841002124z12/124z18/24000000004z101/2004000008z60/101",
      "z14/5z26/8z11/1z13/1z102/30000100120010004z22/210000440000000012z15/4z11/20000",
      "04z184/4z104/8f8441d088z12/3420408004004408z10/8z129/2z99/282z34/1040000000002",
      "z63/1z104/208002z15/1z25/1080021z23/4002z27/801944z16/211z29/22z18/1208144z139",
      "/4z18/108z50/44002z39/81z45/4z30/4z24/14z50/2z22/14z15/8z116/801z75/8z34/8008z",
      "12/4000001424z28/1z23/1080000120000000002z36/48z40/8z29/4z18/2104z10/28e08z24/",
      "382z11/10800000000204002002004z46/1z17/8z53/1z34/408z47/1z56/4z218/428z43/a800",
      "00000008z29/5808z16/60200000000040400001z91/4z106/8294z14/14az26/940000002z86/",
      "2008z11/1z15/4z77/2214z14/85z11/140000000004z116/c4z69/110002z43/4102z10/23682",
      "4z27/1f412z12/1000a0100012090120000400000002z29/800248z25/12z42/24004084060008",
      "0040012cad00000000059fb44z12/cad00000002de810a800000011800fb443080d226802d1122",
      "0000404z37/8012z51/1z21/1z15/40180200000001036c4z13/192z29/2d88262000031020000",
      "4404z37/2z161/2009z10/2z93/2z36/44z54/2z16/8z144/80000021z38/11004z20/11008z10",
      "/2z161/202z20/8z19/8z133/220001z33/110008z15/4z35/2z267/1z18/a08z22/c100480080",
      "000002z236/4z161/1801z19/1z109/a004000008z163/2z15/4z60/483080098e1z25/43a0000",
      "00001800090410000031c2000040008e1070800000000024z179/405z19/5z18/1z115/938008z",
      "39/6001z11/3z12/60024004001z188/4200404008z19/8z26/5z75/5202288000100480001000",
      "0008z278/2z13/8z11/8z163/11000020008z30/2z14/44z29/8z199/1z23/400c4z10/188z50/",
      "44002z83/1z107/220200808z14/2z139/4z20/202z11/4z95/20484z28/100000008z17/10000",
      "02z43/60808z32/4100008z20/a40000000004z18/2104z10/20e48z24/3002z21/10001000000",
      "400008z38/1004z36/8z23/230000006000008z31/4088z46/11z59/1z76/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
