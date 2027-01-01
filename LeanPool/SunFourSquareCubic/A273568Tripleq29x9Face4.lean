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


/-- Subdivision tree `q29x9f4` for the tripleq29x9face4 case. -/
noncomputable def q29x9f4_part_0000 : Tree := (.leaf [o29x2455])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0001 : Tree := (.leaf [o29x3398])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0002 : Tree := (.leaf [o29x3398])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0003 : Tree := (.leaf [o29x3398])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0004 : Tree := (.split [o29x2546, o29x2855, o29x9049]
    q29x9f4_part_0000 q29x9f4_part_0001 q29x9f4_part_0002 q29x9f4_part_0003)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0005 : Tree := (.leaf [o29x3398,o29x9123,o29x9462])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0006 : Tree := (.leaf [o29x2546,o29x3398])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0007 : Tree := (.leaf [o29x9462])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0008 : Tree := (.leaf [o29x9462])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0009 : Tree := (.leaf [o29x9462])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0010 : Tree := (.leaf [o29x9462])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0011 : Tree := (.split [o29x3398,o29x9123] q29x9f4_part_0007
    q29x9f4_part_0008 q29x9f4_part_0009 q29x9f4_part_0010)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0012 : Tree := (.split [o29x2510, o29x2557, o29x2513,
    o29x9297, o29x9308, o29x2554, o29x9005, o29x2517,
    o29x8941, o29x9223, o29x8943, o29x2458, o29x3421, o29x8980, o29x2619, o29x2774, o29x9332,
    o29x8946, o29x2468, o29x9098, o29x8948, o29x9103, o29x8951, o29x3547, o29x3425, o29x2902]
    q29x9f4_part_0004 q29x9f4_part_0005 q29x9f4_part_0006 q29x9f4_part_0011)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0013 : Tree := (.leaf [o29x3398, o29x2457, o29x2458,
    o29x2530, o29x3425, o29x8959])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0014 : Tree := (.leaf [o29x2530,o29x8959])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0015 : Tree := (.leaf [o29x2566])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0016 : Tree := (.leaf [o29x2530])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0017 : Tree := (.leaf [o29x2652])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0018 : Tree := (.split
    [o29x8982,o29x2457,o29x2458,o29x2839,o29x9477] q29x9f4_part_0014 q29x9f4_part_0015
    q29x9f4_part_0016 q29x9f4_part_0017)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0019 : Tree := (.leaf [o29x2457])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0020 : Tree := (.leaf [o29x2457])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0022 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0023 : Tree := (.split
    [o29x3398,o29x2458,o29x2489,o29x2541,o29x3028] q29x9f4_part_0019 q29x9f4_part_0020
    q29x9f4_part_0021 q29x9f4_part_0022)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0024 : Tree := (.leaf [o29x2457,o29x2541])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0025 : Tree := (.leaf [o29x2652,o29x2457])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0026 : Tree := (.leaf [o29x2541])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0027 : Tree := (.leaf [o29x2652])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0028 : Tree := (.split [o29x3398,o29x9231,o29x2489]
    q29x9f4_part_0024 q29x9f4_part_0025 q29x9f4_part_0026 q29x9f4_part_0027)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0029 : Tree := (.split [o29x2510, o29x2557, o29x9123,
    o29x9308, o29x2636, o29x2554, o29x2643, o29x9005,
   o29x2517, o29x8941, o29x2455, o29x9223, o29x9276, o29x8944, o29x8980, o29x2619, o29x2774,
   o29x2468, o29x9049, o29x9103, o29x3176, o29x8958, o29x2590, o29x2492, o29x2902, o29x8965,
   o29x9462, o29x9003] q29x9f4_part_0013 q29x9f4_part_0018 q29x9f4_part_0023 q29x9f4_part_0028)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0030 : Tree := (.leaf [o29x2546, o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0031 : Tree := (.leaf [o29x2513])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0033 : Tree := (.leaf [o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0034 : Tree := (.leaf [o29x9569])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0035 : Tree := (.split
    [o29x2510,o29x2636,o29x9231,o29x8946,o29x9361,o29x3641] q29x9f4_part_0031 q29x9f4_part_0032
    q29x9f4_part_0033 q29x9f4_part_0034)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0036 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0037 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0038 : Tree := (.leaf [o29x2546])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0039 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0040 : Tree := (.split [o29x9340] q29x9f4_part_0036
    q29x9f4_part_0037 q29x9f4_part_0038 q29x9f4_part_0039)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0041 : Tree := (.leaf [o29x9340,o29x8946])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0042 : Tree := (.leaf [o29x8946])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0043 : Tree := (.leaf [o29x3046])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0044 : Tree := (.leaf [o29x3046])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0045 : Tree := (.split
    [o29x3047,o29x2636,o29x9231,o29x3052,o29x9580] q29x9f4_part_0041 q29x9f4_part_0042
    q29x9f4_part_0043 q29x9f4_part_0044)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0046 : Tree := (.split [o29x3177, o29x2557, o29x2972,
    o29x9308, o29x9302, o29x2455, o29x9223, o29x9516,
   o29x9143, o29x2458, o29x3421, o29x2988, o29x2459, o29x3461, o29x9332, o29x9181, o29x9579,
   o29x3379, o29x8951, o29x9388, o29x9130, o29x8959, o29x9263, o29x2902, o29x9462, o29x3028,
   o29x3368, o29x9363, o29x3435] q29x9f4_part_0030 q29x9f4_part_0035 q29x9f4_part_0040
    q29x9f4_part_0045)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0047 : Tree := (.leaf [o29x2458])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0048 : Tree := (.leaf [o29x2489])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0049 : Tree := (.leaf [o29x2983])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0050 : Tree := (.leaf [o29x3560])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0051 : Tree := (.split [o29x2557, o29x9123, o29x8941,
    o29x9332, o29x8951, o29x9580, o29x9035] q29x9f4_part_0047 q29x9f4_part_0048 q29x9f4_part_0049
    q29x9f4_part_0050)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0052 : Tree := (.leaf [o29x8941])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0053 : Tree := (.leaf [o29x8941])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0054 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0056 : Tree := (.split [o29x2557, o29x9123, o29x9569,
    o29x2565, o29x3176, o29x8958, o29x2590, o29x3560] q29x9f4_part_0052 q29x9f4_part_0053
    q29x9f4_part_0054 q29x9f4_part_0055)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0057 : Tree := (.leaf [o29x9181,o29x9130])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0058 : Tree := (.leaf [o29x2565])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0059 : Tree := (.leaf [o29x9181,o29x9130])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0060 : Tree := (.leaf [o29x9181])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0061 : Tree := (.split
    [o29x3047,o29x9123,o29x9569,o29x9332,o29x8951,o29x9580] q29x9f4_part_0057 q29x9f4_part_0058
    q29x9f4_part_0059 q29x9f4_part_0060)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0062 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0063 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0064 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0065 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0066 : Tree := (.split
    [o29x3047,o29x9123,o29x3050,o29x3052,o29x9332,o29x2565,o29x9580,o29x3560] q29x9f4_part_0062
    q29x9f4_part_0063 q29x9f4_part_0064 q29x9f4_part_0065)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0067 : Tree := (.split [o29x2510, o29x3177, o29x9308,
    o29x2636, o29x2554, o29x3072, o29x2517, o29x2455,
   o29x9223, o29x9516, o29x9231, o29x9276, o29x3379, o29x3056, o29x9377, o29x3142, o29x9581,
   o29x3244, o29x9475, o29x2902, o29x9236, o29x9462, o29x9214, o29x3641, o29x3368] q29x9f4_part_0051
    q29x9f4_part_0056 q29x9f4_part_0061 q29x9f4_part_0066)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0068 : Tree := (.split [o29x8978, o29x2511, o29x3452,
    o29x2514, o29x3173, o29x8979, o29x9277,
    o29x2975, o29x3443, o29x9573, o29x8989, o29x2528, o29x9410, o29x9076, o29x2531, o29x8991,
    o29x2856, o29x2535, o29x3120, o29x3638, o29x8981, o29x3616, o29x8952, o29x2707, o29x9001,
    o29x9407, o29x9574, o29x9575, o29x9576, o29x9392, o29x3390, o29x2645, o29x2925, o29x9012,
    o29x2766, o29x9397, o29x9577, o29x9118, o29x9498, o29x3482, o29x9578, o29x9395, o29x8975]
    q29x9f4_part_0012 q29x9f4_part_0029 q29x9f4_part_0046 q29x9f4_part_0067)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0069 : Tree := (.leaf [o29x8982, o29x2557, o29x2460])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0070 : Tree := (.leaf [o29x8982,o29x9231,o29x2496])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0071 : Tree := (.leaf [o29x8978,o29x8982,o29x2557,o29x9231])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0072 : Tree := (.leaf [o29x2973,o29x9231,o29x9484])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0073 : Tree := (.split [o29x9005, o29x2457,
   o29x2749, o29x8980, o29x2619, o29x8949, o29x9228, o29x2599, o29x3429, o29x2489, o29x2579,
   o29x2495, o29x2645] q29x9f4_part_0069 q29x9f4_part_0070 q29x9f4_part_0071 q29x9f4_part_0072)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0074 : Tree := (.leaf [o29x8982, o29x3429, o29x2495,
    o29x2645, o29x8968, o29x9226])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0075 : Tree := (.leaf [o29x3234,o29x3546,o29x8968])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0076 : Tree := (.leaf [o29x3177,o29x3612,o29x2645,o29x8968])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0077 : Tree := (.leaf [o29x3177,o29x3234,o29x2645])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0078 : Tree := (.split [o29x2973, o29x2457, o29x9231,
    o29x2749, o29x8980, o29x8988, o29x9215, o29x2599,
   o29x3359, o29x9217] q29x9f4_part_0074 q29x9f4_part_0075 q29x9f4_part_0076 q29x9f4_part_0077)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0079 : Tree := (.leaf [o29x8978, o29x2557])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0080 : Tree := (.leaf [o29x2973,o29x9005,o29x2749,o29x2599])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0081 : Tree := (.leaf [o29x8978,o29x2557])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0082 : Tree := (.leaf [o29x2973,o29x2749,o29x2599,o29x3359])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0083 : Tree := (.split [o29x3177, o29x3072, o29x2457,
    o29x9231, o29x9410, o29x9228, o29x3429, o29x2645,
   o29x9035] q29x9f4_part_0079 q29x9f4_part_0080 q29x9f4_part_0081 q29x9f4_part_0082)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0084 : Tree := (.leaf [o29x2749])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0085 : Tree := (.leaf [o29x2736])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0086 : Tree := (.leaf [o29x3072])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0087 : Tree := (.leaf [o29x3072,o29x9522])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0088 : Tree := (.split [o29x3177, o29x2973, o29x2457,
    o29x9231, o29x3234, o29x3429, o29x3359, o29x9241,
   o29x2645] q29x9f4_part_0084 q29x9f4_part_0085 q29x9f4_part_0086 q29x9f4_part_0087)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0089 : Tree := (.split [o29x8983, o29x8984, o29x2514,
    o29x9123, o29x3173, o29x2455, o29x2652,
   o29x2947, o29x9015, o29x2742, o29x2456, o29x9019, o29x9223, o29x3159, o29x2458, o29x8944,
   o29x2459, o29x2774, o29x9234, o29x2468, o29x8989, o29x8990, o29x2531, o29x2951, o29x9049,
   o29x8999, o29x9103, o29x2471, o29x2535, o29x2839, o29x8955, o29x2969, o29x2949, o29x8957,
   o29x9001, o29x8958, o29x2590, o29x2492, o29x9574, o29x2494, o29x8964, o29x8965, o29x3097,
   o29x9477, o29x9462, o29x9003, o29x9219, o29x2938, o29x2803] q29x9f4_part_0073 q29x9f4_part_0078
    q29x9f4_part_0083 q29x9f4_part_0088)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0090 : Tree := (.leaf [o29x8982, o29x2749, o29x8958,
    o29x8968])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0091 : Tree := (.leaf
    [o29x3177,o29x9017,o29x9021,o29x2749,o29x9244])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0092 : Tree := (.leaf [o29x3177,o29x2749,o29x8958])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0093 : Tree := (.leaf [o29x3177,o29x9017,o29x9021,o29x9244])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0094 : Tree := (.split [o29x8984, o29x2514, o29x3173,
    o29x2455, o29x9015, o29x2456, o29x9230,
   o29x9223, o29x3159, o29x2774, o29x9215, o29x9025, o29x8989, o29x2951, o29x2580, o29x8964]
    q29x9f4_part_0090 q29x9f4_part_0091 q29x9f4_part_0092 q29x9f4_part_0093)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0095 : Tree := (.leaf [o29x3159, o29x2695, o29x9575])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0096 : Tree := (.leaf [o29x8952])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0097 : Tree := (.leaf [o29x3159,o29x2695])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0098 : Tree := (.leaf [o29x9100])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0099 : Tree := (.split [o29x3177, o29x9017, o29x9084,
    o29x2455, o29x2456, o29x9223, o29x9021, o29x2774,
   o29x9025, o29x2779, o29x9244, o29x2958] q29x9f4_part_0095 q29x9f4_part_0096 q29x9f4_part_0097
    q29x9f4_part_0098)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0100 : Tree := (.leaf [o29x2514, o29x2774, o29x8958,
   o29x2645])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0101 : Tree := (.leaf [o29x9017,o29x9021,o29x2774,o29x9244])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0102 : Tree := (.leaf [o29x2774,o29x9522,o29x2645])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0103 : Tree := (.leaf [o29x9017,o29x9021])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0104 : Tree := (.split [o29x3177, o29x8984, o29x3173,
    o29x9084, o29x2455, o29x9015, o29x9223, o29x3159,
   o29x2695, o29x3055, o29x9050, o29x9484, o29x8964] q29x9f4_part_0100 q29x9f4_part_0101
    q29x9f4_part_0102 q29x9f4_part_0103)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0105 : Tree := (.leaf [o29x9223, o29x3159, o29x2695,
    o29x2774])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0106 : Tree := (.leaf [o29x2455,o29x9223,o29x2774])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0107 : Tree := (.leaf [o29x9223,o29x3159,o29x3376,o29x2695])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0108 : Tree := (.leaf [o29x3376,o29x9522])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0109 : Tree := (.split [o29x3177, o29x9017, o29x3173,
    o29x9084, o29x9021, o29x2699, o29x3055, o29x2779,
   o29x9484, o29x9479, o29x9244] q29x9f4_part_0105 q29x9f4_part_0106 q29x9f4_part_0107
    q29x9f4_part_0108)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0110 : Tree := (.split [o29x8983, o29x9123, o29x2973,
    o29x8986, o29x2652, o29x2947, o29x2742, o29x9075,
   o29x9231, o29x8979, o29x9086, o29x3105, o29x8980, o29x9234, o29x3234, o29x2468, o29x2806,
   o29x2736, o29x8990, o29x3546, o29x9049, o29x2931, o29x2471, o29x9229, o29x2703, o29x2839,
   o29x9377, o29x3142, o29x2778, o29x2737, o29x9240, o29x2948, o29x8955, o29x2969, o29x2949,
   o29x2955, o29x2953, o29x9463, o29x3359, o29x9112, o29x2589, o29x9241, o29x2590, o29x9032,
   o29x2492, o29x2494, o29x3097, o29x9477, o29x9462, o29x3641, o29x2936, o29x9003, o29x9219,
   o29x9118] q29x9f4_part_0094 q29x9f4_part_0099 q29x9f4_part_0104 q29x9f4_part_0109)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0111 : Tree := (.leaf [o29x2557, o29x2902])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0112 : Tree := (.leaf [o29x2458,o29x8958])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0113 : Tree := (.leaf [o29x2557,o29x2902])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0114 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0115 : Tree := (.split [o29x8978, o29x2511, o29x2973,
   o29x9234, o29x9410, o29x2531, o29x9229, o29x9581, o29x2707, o29x8964, o29x9477, o29x2803]
    q29x9f4_part_0111 q29x9f4_part_0112 q29x9f4_part_0113 q29x9f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0116 : Tree := (.leaf [o29x8984, o29x2514, o29x8986,
    o29x9086, o29x2535, o29x9581])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0117 : Tree := (.leaf
    [o29x8984,o29x2514,o29x8986,o29x9086,o29x9522,o29x2535])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0118 : Tree := (.leaf
    [o29x2514,o29x3376,o29x9253,o29x9522,o29x8981,o29x9581,o29x9012])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0119 : Tree := (.leaf
    [o29x9299,o29x3376,o29x9253,o29x2535,o29x9588,o29x9581])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0120 : Tree := (.split [o29x2511, o29x2973, o29x2652,
    o29x2742, o29x2458, o29x9234, o29x3234, o29x9229,
   o29x2703, o29x2839, o29x8955, o29x2969, o29x9463, o29x9241, o29x8964, o29x9477, o29x2936,
   o29x9219] q29x9f4_part_0116 q29x9f4_part_0117 q29x9f4_part_0118 q29x9f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0121 : Tree := (.leaf [o29x3047, o29x2973, o29x2531,
    o29x9580])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0122 : Tree := (.leaf [o29x9299])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0123 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0124 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0125 : Tree := (.split [o29x8978, o29x2558, o29x3050,
    o29x3376, o29x9410, o29x9589, o29x9581, o29x2707,
   o29x8964, o29x9590] q29x9f4_part_0121 q29x9f4_part_0122 q29x9f4_part_0123 q29x9f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0126 : Tree := (.leaf [o29x2511, o29x2535, o29x8981,
    o29x2707])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0127 : Tree := (.leaf [o29x2511,o29x2458])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0128 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0129 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0130 : Tree := (.split [o29x9299, o29x2973, o29x2742,
    o29x3376, o29x9253, o29x9256, o29x9591, o29x3655,
   o29x9588, o29x3281, o29x9581, o29x9477] q29x9f4_part_0126 q29x9f4_part_0127 q29x9f4_part_0128
    q29x9f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0131 : Tree := (.split [o29x3177, o29x9123, o29x3173,
    o29x3072, o29x2455, o29x2947, o29x9015, o29x3263,
   o29x9223, o29x9231, o29x2695, o29x2468, o29x3447, o29x2471, o29x3120, o29x3567, o29x2568,
   o29x9377, o29x3142, o29x9584, o29x9585, o29x9586, o29x9112, o29x3386, o29x3612, o29x9001,
   o29x2590, o29x9484, o29x9301, o29x9134, o29x3097, o29x2645, o29x9462, o29x2925, o29x3641,
   o29x9461, o29x9191, o29x9473, o29x9587, o29x3368] q29x9f4_part_0115 q29x9f4_part_0120
    q29x9f4_part_0125 q29x9f4_part_0130)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0132 : Tree := (.leaf [o29x8984, o29x9084, o29x9015,
    o29x2931, o29x8964])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0133 : Tree := (.leaf [o29x9084,o29x9021,o29x2931,o29x9476])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0134 : Tree := (.leaf [o29x9299,o29x9015])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0135 : Tree := (.leaf [o29x9299])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0136 : Tree := (.split [o29x2511, o29x2455, o29x2652,
    o29x3159, o29x2458, o29x2695, o29x2468, o29x8990,
   o29x2471, o29x2839, o29x2778, o29x9050, o29x9585, o29x3386, o29x9001, o29x2645, o29x9462,
   o29x3641, o29x9118] q29x9f4_part_0132 q29x9f4_part_0133 q29x9f4_part_0134 q29x9f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0137 : Tree := (.leaf [o29x9299, o29x2511, o29x3159])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0138 : Tree := (.leaf [o29x2511,o29x2779])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0139 : Tree := (.leaf [o29x9299,o29x9594])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0140 : Tree := (.leaf [o29x9299,o29x9594])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0141 : Tree := (.split [o29x9017, o29x9246, o29x9286,
    o29x9084, o29x2652, o29x2458, o29x9021, o29x3210,
   o29x2547, o29x8990, o29x2471, o29x2475, o29x9509, o29x2839, o29x9466, o29x3441, o29x9118]
    q29x9f4_part_0137 q29x9f4_part_0138 q29x9f4_part_0139 q29x9f4_part_0140)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0142 : Tree := (.leaf [o29x9015, o29x2475, o29x9256,
    o29x9581,
   o29x9001])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0143 : Tree := (.leaf [o29x2736,o29x2475])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0144 : Tree := (.leaf
    [o29x9015,o29x9256,o29x3571,o29x9581,o29x9001])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0145 : Tree := (.leaf
    [o29x9284,o29x2475,o29x9256,o29x3571,o29x3416])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0146 : Tree := (.split [o29x9299, o29x3072, o29x2458,
    o29x9594] q29x9f4_part_0142 q29x9f4_part_0143 q29x9f4_part_0144 q29x9f4_part_0145)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0147 : Tree := (.leaf [o29x2458,o29x9466])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0148 : Tree := (.leaf [o29x2458,o29x9466])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0149 : Tree := (.leaf [o29x2458,o29x9256,o29x3571,o29x3416])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0150 : Tree := (.leaf
    [o29x2458,o29x9256,o29x3571,o29x9466,o29x3416])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0151 : Tree := (.split
    [o29x9299,o29x9284,o29x3072,o29x2475,o29x9594] q29x9f4_part_0147 q29x9f4_part_0148
    q29x9f4_part_0149 q29x9f4_part_0150)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0152 : Tree := (.split [o29x3177, o29x2973, o29x3173,
    o29x2947, o29x2742, o29x3263, o29x9075, o29x9231,
   o29x3376, o29x9086, o29x3105, o29x9234, o29x3234, o29x2806, o29x9216, o29x9522, o29x3055,
   o29x9229, o29x3059, o29x2703, o29x8997, o29x9377, o29x9591, o29x3142, o29x2737, o29x9584,
   o29x2948, o29x8955, o29x2969, o29x3655, o29x9463, o29x3010, o29x3643, o29x2673, o29x3281,
   o29x9112, o29x2589, o29x9241, o29x2590, o29x3660, o29x9484, o29x9592, o29x9301, o29x9520,
   o29x3536, o29x9477, o29x9479, o29x9219, o29x9593, o29x9473, o29x9511, o29x9040, o29x3562]
    q29x9f4_part_0136 q29x9f4_part_0141 q29x9f4_part_0146 q29x9f4_part_0151)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0153 : Tree := (.split [o29x2510, o29x2636, o29x2554,
    o29x2643, o29x2517, o29x2946, o29x8996, o29x8987,
   o29x3052, o29x2466, o29x2565, o29x9060, o29x3637, o29x9116, o29x9026, o29x9227, o29x2977,
   o29x3056, o29x3638, o29x3381, o29x3176, o29x3630, o29x2484, o29x9582, o29x2537, o29x2644,
   o29x3622, o29x9475, o29x3401, o29x8960, o29x3639, o29x9233, o29x9519, o29x8962, o29x8966,
   o29x9214, o29x3560, o29x8969, o29x9583, o29x3365, o29x9397, o29x2544, o29x3640, o29x9174,
   o29x2959] q29x9f4_part_0089 q29x9f4_part_0110 q29x9f4_part_0131 q29x9f4_part_0152)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0154 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0155 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0156 : Tree := (.leaf [o29x9340])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0157 : Tree := (.leaf [o29x2511])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0158 : Tree := (.split [o29x3045, o29x3173, o29x3350,
   o29x2459, o29x3316, o29x9376, o29x3021, o29x9010] q29x9f4_part_0154 q29x9f4_part_0155
    q29x9f4_part_0156 q29x9f4_part_0157)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0159 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0160 : Tree := (.leaf [o29x3142])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0161 : Tree := (.leaf [o29x3045])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0162 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0163 : Tree := (.split [o29x2558,o29x2707] q29x9f4_part_0159
    q29x9f4_part_0160 q29x9f4_part_0161 q29x9f4_part_0162)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0164 : Tree := (.leaf [o29x2459, o29x9010])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0165 : Tree := (.leaf [o29x2510])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0166 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0167 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0168 : Tree := (.split [o29x3045, o29x9275, o29x2643,
    o29x3049, o29x2989, o29x2990, o29x2908, o29x9376,
   o29x9135] q29x9f4_part_0164 q29x9f4_part_0165 q29x9f4_part_0166 q29x9f4_part_0167)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0169 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0170 : Tree := (.split [o29x3046, o29x2972, o29x3452,
    o29x9302, o29x3072, o29x9005, o29x2455,
   o29x2988, o29x3129, o29x9332, o29x9277, o29x3443, o29x9306, o29x9449, o29x3650, o29x3423,
   o29x9076, o29x2856, o29x2535, o29x9146, o29x9148, o29x9262, o29x9575, o29x2902, o29x9442,
   o29x9599, o29x9159, o29x9461, o29x9600, o29x9601] q29x9f4_part_0158 q29x9f4_part_0163
    q29x9f4_part_0168 q29x9f4_part_0169)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0171 : Tree := (.leaf [o29x3046])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0172 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0173 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0174 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0175 : Tree := (.split [o29x2558, o29x3173, o29x2531,
    o29x2707,
   o29x9391, o29x9601] q29x9f4_part_0171 q29x9f4_part_0172 q29x9f4_part_0173 q29x9f4_part_0174)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0176 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0177 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0178 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0179 : Tree := (.split [o29x2510, o29x3072, o29x2455,
    o29x3050, o29x3051, o29x8979, o29x2988, o29x2989,
   o29x9449, o29x3527, o29x3650, o29x9076, o29x9146, o29x9009, o29x3381, o29x3142, o29x3015,
   o29x9602, o29x9603, o29x9600, o29x3200] q29x9f4_part_0175 q29x9f4_part_0176 q29x9f4_part_0177
    q29x9f4_part_0178)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0180 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0181 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0182 : Tree := (.split [o29x8978, o29x3177, o29x3047,
    o29x2986, o29x9223, o29x9516, o29x8943, o29x9231,
   o29x9451, o29x3052, o29x9276, o29x3105, o29x2975, o29x9573, o29x2971, o29x9253, o29x2977,
   o29x3379, o29x9307, o29x3059, o29x9435, o29x9580, o29x9001, o29x9383, o29x9595, o29x9279,
   o29x8961, o29x3096, o29x9596, o29x3138, o29x9462, o29x3165, o29x3028, o29x9266, o29x9597,
   o29x9401, o29x9598, o29x3524, o29x3501, o29x9394, o29x3648, o29x9513, o29x9515, o29x9282,
   o29x3649] q29x9f4_part_0170 q29x9f4_part_0179 q29x9f4_part_0180 q29x9f4_part_0181)
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0183 : Tree := (.leaf [o29x9283])
/-- Generated certificate helper. -/
noncomputable def q29x9f4_part_0184 : Tree := (.split [] q29x9f4_part_0068 q29x9f4_part_0153
    q29x9f4_part_0182 q29x9f4_part_0183)

/-- Generated certificate tree. -/
noncomputable def q29x9f4 : Tree := q29x9f4_part_0184
theorem okq29x9f4 : (covered 29 dirs29 (4, 1, 2) (0, 0, 1) (1, 1, 0) q29x9f4 |||
  (sunMask% [
      "8z216/4002z13/4z91/az13/4z93/14008z10/801z12/2z193/8z96/1z10/18z99/800001z431/",
      "1008002z13/4z48/1z39/2001z13/2z105/2z184/1z100/1z87/62z15/88002z444/2z129/4z95",
      "/2z89/1z2203/3z13/20018z57/80002018z10/2z130/4z208/40001z14/8z47/4z27/2z128/80",
      "40cz28/206z39/18z16/2z116/2z17/44808011z18/2z51/2000012z3076/2z843/"]))
  =
  (sunMask% [
      "3g9787/"])
  := by
  rw [← fastCovered_eq masks29_checked]
  decide +kernel

end Sun273568.Triples
