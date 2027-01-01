/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves17
public import LeanPool.SunFourSquareCubic.A273568TripleMasks17
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq17x3 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q17x3f3` for the tripleq17x3face3 case. -/
noncomputable def q17x3f3Part0000 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0001 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0002 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0003 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0004 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0005 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0006 : Tree := (.leaf [o17x2883,o17x2911])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0007 : Tree := (.leaf [o17x2883,o17x2912,o17x2911])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0008 : Tree := (.split [o17x2419, o17x2910, o17x2459,
    o17x2522, o17x2350, o17x2351, o17x2390, o17x2502,
   o17x2650, o17x2392, o17x2504] q17x3f3Part0004 q17x3f3Part0005 q17x3f3Part0006
    q17x3f3Part0007)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0009 : Tree := (.leaf [o17x2912, o17x2459, o17x2707])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0010 : Tree := (.leaf [o17x2543])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0011 : Tree := (.leaf [o17x2543,o17x2707])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0012 : Tree := (.leaf [o17x2543,o17x2707])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0013 : Tree := (.split [o17x2883, o17x2662, o17x2680,
    o17x2701, o17x2702, o17x2910, o17x2350, o17x2390,
   o17x2911] q17x3f3Part0009 q17x3f3Part0010 q17x3f3Part0011 q17x3f3Part0012)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0014 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0015 : Tree := (.leaf [o17x2883,o17x2702,o17x2350,o17x2392])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0016 : Tree := (.leaf [o17x2661,o17x2680,o17x2702,o17x2740])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0017 : Tree := (.leaf [o17x2914])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0018 : Tree := (.split [o17x2662, o17x2701, o17x2912,
    o17x2910, o17x2459, o17x2390, o17x2707, o17x2913] q17x3f3Part0014 q17x3f3Part0015
    q17x3f3Part0016 q17x3f3Part0017)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0019 : Tree := (.split [o17x2468, o17x2625, o17x2627,
    o17x2629, o17x2420, o17x2904, o17x2704, o17x2905,
   o17x2906, o17x2907, o17x2908, o17x2909, o17x2478] q17x3f3Part0003 q17x3f3Part0008
    q17x3f3Part0013 q17x3f3Part0018)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0020 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0021 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0022 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0023 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0024 : Tree := (.split [o17x2914, o17x2728, o17x2627,
    o17x2418, o17x2662, o17x2403, o17x2912, o17x2915,
   o17x2916, o17x2909, o17x2590, o17x2917, o17x2918, o17x2433] q17x3f3Part0020 q17x3f3Part0021
    q17x3f3Part0022 q17x3f3Part0023)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0025 : Tree := (.split [o17x2679, o17x2434, o17x2700,
    o17x2718, o17x2458, o17x2414, o17x2734, o17x2636,
   o17x2460, o17x2894, o17x2440, o17x2461, o17x2426, o17x2895, o17x2896, o17x2364, o17x2897,
   o17x2898, o17x2899, o17x2431, o17x2467, o17x2900, o17x2901, o17x2902, o17x2903] q17x3f3Part0001
    q17x3f3Part0002 q17x3f3Part0019 q17x3f3Part0024)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0026 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0027 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0028 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0029 : Tree := (.leaf [o17x2625])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0030 : Tree := (.split [o17x2914, o17x2714, o17x2660,
    o17x2701, o17x2364, o17x2918, o17x2375,
   o17x2934] q17x3f3Part0026 q17x3f3Part0027 q17x3f3Part0028 q17x3f3Part0029)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0031 : Tree := (.leaf [o17x2914,o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0032 : Tree := (.leaf [o17x2936, o17x2633, o17x2667,
    o17x2655])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0033 : Tree := (.leaf [o17x2468,o17x2702,o17x2666])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0034 : Tree := (.leaf [o17x2702,o17x2633,o17x2666])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0035 : Tree := (.leaf [o17x2936,o17x2633,o17x2667,o17x2655])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0036 : Tree := (.split [o17x2625, o17x2699, o17x2660,
    o17x2628, o17x2680, o17x2629, o17x2701, o17x2935,
   o17x2635, o17x2460, o17x2706, o17x2897, o17x2555, o17x2675, o17x2562, o17x2653] q17x3f3Part0032
    q17x3f3Part0033 q17x3f3Part0034 q17x3f3Part0035)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0037 : Tree := (.leaf [o17x2764, o17x2412, o17x2938,
    o17x2918])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0038 : Tree := (.leaf
    [o17x2635,o17x2555,o17x2939,o17x2653,o17x2918])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0039 : Tree := (.leaf [o17x2635,o17x2653])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0040 : Tree := (.leaf
    [o17x2764,o17x2412,o17x2938,o17x2635,o17x2918])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0041 : Tree := (.split [o17x2625, o17x2936, o17x2714,
    o17x2660, o17x2628, o17x2701, o17x2935, o17x2633,
   o17x2403, o17x2460, o17x2667, o17x2743, o17x2672, o17x2675, o17x2655, o17x2937] q17x3f3Part0037
    q17x3f3Part0038 q17x3f3Part0039 q17x3f3Part0040)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0042 : Tree := (.split [o17x2728, o17x2661, o17x2926,
    o17x2734, o17x2599, o17x2732, o17x2927,
   o17x2928, o17x2740, o17x2440, o17x2352, o17x2426, o17x2929, o17x2930, o17x2704, o17x2909,
   o17x2895, o17x2896, o17x2673, o17x2899, o17x2432, o17x2590, o17x2931, o17x2932, o17x2902,
   o17x2933] q17x3f3Part0030 q17x3f3Part0031 q17x3f3Part0036 q17x3f3Part0041)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0043 : Tree := (.leaf [o17x2728,
   o17x2420, o17x2912])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0044 : Tree := (.leaf [o17x2543,o17x2420])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0045 : Tree := (.leaf [o17x2543,o17x2935,o17x2420])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0046 : Tree := (.leaf [o17x2628,o17x2935])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0047 : Tree := (.split [o17x2434, o17x2702] q17x3f3Part0043
    q17x3f3Part0044 q17x3f3Part0045 q17x3f3Part0046)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0048 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0049 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0050 : Tree := (.leaf [o17x2631])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0051 : Tree := (.leaf [o17x2935])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0052 : Tree := (.split
    [o17x2543,o17x2434,o17x2420,o17x2702,o17x2942] q17x3f3Part0048 q17x3f3Part0049
    q17x3f3Part0050 q17x3f3Part0051)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0053 : Tree := (.leaf [o17x2434])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0054 : Tree := (.leaf [o17x2434,o17x2484])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0055 : Tree := (.leaf [o17x2685])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0057 : Tree := (.split [o17x2628,o17x2631] q17x3f3Part0053
    q17x3f3Part0054 q17x3f3Part0055 q17x3f3Part0056)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0058 : Tree := (.leaf [o17x2728])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0059 : Tree := (.leaf [o17x2434])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0060 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0062 : Tree := (.split [o17x2628,o17x2935] q17x3f3Part0058
    q17x3f3Part0059 q17x3f3Part0060 q17x3f3Part0061)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0063 : Tree := (.split [o17x2468, o17x2625, o17x2661,
    o17x2680, o17x2629, o17x2701, o17x2636, o17x2666,
   o17x2740, o17x2352, o17x2940, o17x2929, o17x2390, o17x2704, o17x2733, o17x2909, o17x2897,
   o17x2555, o17x2941, o17x2913, o17x2478] q17x3f3Part0047 q17x3f3Part0052 q17x3f3Part0057
    q17x3f3Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0064 : Tree := (.leaf [o17x2675, o17x2902])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0065 : Tree := (.leaf [o17x2468,o17x2703])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0066 : Tree := (.leaf [o17x2724,o17x2703,o17x2713])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0067 : Tree := (.leaf [o17x2724,o17x2703])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0068 : Tree := (.split [o17x2633, o17x2875, o17x2555]
    q17x3f3Part0064 q17x3f3Part0065 q17x3f3Part0066 q17x3f3Part0067)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0069 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0070 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0071 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0072 : Tree := (.leaf [o17x2633])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0073 : Tree := (.split [o17x2543,o17x2533,o17x2685,o17x2713]
    q17x3f3Part0069 q17x3f3Part0070 q17x3f3Part0071 q17x3f3Part0072)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0074 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0075 : Tree := (.leaf [o17x2687])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0076 : Tree := (.leaf [o17x2687])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0077 : Tree := (.leaf [o17x2724,o17x2687])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0078 : Tree := (.split
    [o17x2543,o17x2533,o17x2633,o17x2685,o17x2713] q17x3f3Part0074 q17x3f3Part0075
    q17x3f3Part0076 q17x3f3Part0077)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0079 : Tree := (.leaf [o17x2714,o17x2630,o17x2682])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0080 : Tree := (.leaf [o17x2555])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0081 : Tree := (.leaf [o17x2630,o17x2677])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0082 : Tree := (.leaf [o17x2714,o17x2630,o17x2682])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0083 : Tree := (.split [o17x2632,o17x2633,o17x2724,o17x2703]
    q17x3f3Part0079 q17x3f3Part0080 q17x3f3Part0081 q17x3f3Part0082)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0084 : Tree := (.split [o17x2625, o17x2486, o17x2558,
    o17x2699, o17x2660, o17x2661, o17x2628, o17x2680,
   o17x2629, o17x2701, o17x2631, o17x2702, o17x2635, o17x2483, o17x2666, o17x2352, o17x2638,
   o17x2929, o17x2704, o17x2647, o17x2909, o17x2706, o17x2673, o17x2943, o17x2944, o17x2653,
   o17x2688] q17x3f3Part0068 q17x3f3Part0073 q17x3f3Part0078 q17x3f3Part0083)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0085 : Tree := (.leaf [o17x2764, o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0086 : Tree := (.leaf [o17x2704])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0087 : Tree := (.leaf [o17x2412,o17x2704])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0088 : Tree := (.leaf [o17x2764,o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0089 : Tree := (.split [o17x2936, o17x2699, o17x2714,
    o17x2682, o17x2734, o17x2403,
   o17x2667, o17x2929, o17x2672, o17x2432, o17x2932] q17x3f3Part0085 q17x3f3Part0086
    q17x3f3Part0087 q17x3f3Part0088)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0090 : Tree := (.leaf [o17x2667, o17x2672])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0091 : Tree := (.leaf [o17x2666,o17x2555,o17x2902])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0092 : Tree := (.leaf [o17x2558,o17x2666,o17x2703,o17x2555])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0093 : Tree := (.leaf [o17x2667,o17x2703,o17x2672])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0094 : Tree := (.split [o17x2486, o17x2699, o17x2714,
    o17x2682, o17x2702, o17x2734, o17x2929, o17x2704,
   o17x2562] q17x3f3Part0090 q17x3f3Part0091 q17x3f3Part0092 q17x3f3Part0093)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0095 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0096 : Tree := (.leaf [o17x2702])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0097 : Tree := (.leaf [o17x2702])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0098 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0099 : Tree := (.split [o17x2717, o17x2626, o17x2699,
    o17x2714, o17x2630, o17x2682, o17x2666, o17x2929,
   o17x2703, o17x2704, o17x2672] q17x3f3Part0095 q17x3f3Part0096 q17x3f3Part0097
    q17x3f3Part0098)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0100 : Tree := (.leaf
    [o17x2658,o17x2717,o17x2626,o17x2412,o17x2714,o17x2630,o17x2664,o17x2667,o17x2672])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0101 : Tree := (.split [o17x2728, o17x2625, o17x2660,
    o17x2661, o17x2628, o17x2629, o17x2701, o17x2935,
   o17x2632, o17x2633, o17x2635, o17x2599, o17x2460, o17x2720, o17x2668, o17x2650, o17x2705,
   o17x2706, o17x2945, o17x2673, o17x2675, o17x2716, o17x2946, o17x2590, o17x2931, o17x2653,
   o17x2655, o17x2934] q17x3f3Part0089 q17x3f3Part0094 q17x3f3Part0099 q17x3f3Part0100)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0102 : Tree := (.split [o17x2679, o17x2627, o17x2418,
    o17x2436, o17x2662, o17x2381, o17x2736, o17x2439,
   o17x2665, o17x2919, o17x2920, o17x2915, o17x2738, o17x2744, o17x2686, o17x2754, o17x2907,
   o17x2707, o17x2921, o17x2922, o17x2923, o17x2708, o17x2709, o17x2710, o17x2924, o17x2925,
   o17x2903] q17x3f3Part0042 q17x3f3Part0063 q17x3f3Part0084 q17x3f3Part0101)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0103 : Tree := (.leaf [o17x2396, o17x2914, o17x2342,
    o17x2453])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0104 : Tree := (.leaf [o17x2914,
   o17x2342, o17x2594])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0105 : Tree := (.leaf [o17x2914,o17x2453])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0106 : Tree := (.leaf
    [o17x2594,o17x2965,o17x2799,o17x2665,o17x2709])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0107 : Tree := (.leaf [o17x2914,o17x2342,o17x2594])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0108 : Tree := (.split [o17x2396, o17x2627, o17x2418,
    o17x2963, o17x2413, o17x2439, o17x2964] q17x3f3Part0104 q17x3f3Part0105 q17x3f3Part0106
    q17x3f3Part0107)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0109 : Tree := (.leaf [o17x2396,
   o17x2914])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0110 : Tree := (.leaf [o17x2396,o17x2418,o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0111 : Tree := (.leaf
    [o17x2456,o17x2418,o17x2730,o17x2634,o17x2969,o17x2929])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0112 : Tree := (.leaf [o17x2914,o17x2730,o17x2969])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0113 : Tree := (.split [o17x2594, o17x2627, o17x2965,
    o17x2439, o17x2665, o17x2919, o17x2668, o17x2966,
   o17x2967, o17x2606, o17x2612, o17x2968, o17x2590, o17x2708, o17x2709] q17x3f3Part0109
    q17x3f3Part0110 q17x3f3Part0111 q17x3f3Part0112)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0114 : Tree := (.leaf [o17x2396])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0115 : Tree := (.leaf [o17x2396])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0116 : Tree := (.leaf [o17x2396])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0117 : Tree := (.leaf [o17x2969])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0118 : Tree := (.split
    [o17x2914,o17x2342,o17x2343,o17x2594,o17x2730] q17x3f3Part0114 q17x3f3Part0115
    q17x3f3Part0116 q17x3f3Part0117)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0119 : Tree := (.split [o17x2766, o17x2580, o17x2582,
    o17x2938, o17x2772, o17x2421, o17x2753, o17x2403, o17x2454,
   o17x2808, o17x2585, o17x2950, o17x2601, o17x2778, o17x2732, o17x2667, o17x2440, o17x2951,
   o17x2952, o17x2953, o17x2954, o17x2955, o17x2956, o17x2809, o17x2957, o17x2776, o17x2958,
   o17x2959, o17x2896, o17x2465, o17x2960, o17x2961, o17x2756, o17x2394, o17x2962, o17x2655]
    q17x3f3Part0103 q17x3f3Part0108 q17x3f3Part0113 q17x3f3Part0118)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0120 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0121 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0122 : Tree := (.leaf [o17x2914])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0123 : Tree := (.leaf [o17x2965,o17x2919,o17x2709])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0124 : Tree := (.split [o17x2396, o17x2963, o17x2581,
    o17x2413, o17x2582,
   o17x2421, o17x2601, o17x2915, o17x2465, o17x2964] q17x3f3Part0120 q17x3f3Part0121
    q17x3f3Part0122 q17x3f3Part0123)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0125 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0126 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0127 : Tree := (.leaf [o17x2701,o17x2633])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0128 : Tree := (.leaf [o17x2396])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0129 : Tree := (.split [o17x2679,o17x2914,o17x2754,o17x2364]
    q17x3f3Part0125 q17x3f3Part0126 q17x3f3Part0127 q17x3f3Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0130 : Tree := (.leaf [o17x2582, o17x2606])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0131 : Tree := (.leaf [o17x2625,o17x2935])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0132 : Tree := (.leaf [o17x2625,o17x2935,o17x2606,o17x2972])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0133 : Tree := (.leaf [o17x2935,o17x2606,o17x2972])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0134 : Tree := (.split [o17x2679, o17x2660, o17x2661,
    o17x2633, o17x2720, o17x2915, o17x2612, o17x2922,
   o17x2709] q17x3f3Part0130 q17x3f3Part0131 q17x3f3Part0132 q17x3f3Part0133)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0135 : Tree := (.leaf [o17x2396, o17x2601, o17x2465])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0136 : Tree := (.leaf
    [o17x2601,o17x2915,o17x2954,o17x2364,o17x2465])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0137 : Tree := (.leaf [o17x2658,o17x2456,o17x2915,o17x2974])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0138 : Tree := (.leaf
    [o17x2658,o17x2456,o17x2730,o17x2601,o17x2465])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0139 : Tree := (.split [o17x2594, o17x2413, o17x2582,
    o17x2965, o17x2633, o17x2919, o17x2951, o17x2973,
   o17x2957, o17x2969, o17x2606, o17x2612, o17x2776, o17x2968, o17x2756, o17x2709] q17x3f3Part0135
    q17x3f3Part0136 q17x3f3Part0137 q17x3f3Part0138)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0140 : Tree := (.split [o17x2766, o17x2627, o17x2418,
    o17x2580, o17x2662, o17x2938, o17x2403, o17x2454,
   o17x2950, o17x2732, o17x2439, o17x2665, o17x2920, o17x2667, o17x2440, o17x2929, o17x2909,
   o17x2896, o17x2755, o17x2590, o17x2372, o17x2708, o17x2467, o17x2394, o17x2970, o17x2962,
   o17x2901, o17x2655, o17x2971] q17x3f3Part0124 q17x3f3Part0129 q17x3f3Part0134
    q17x3f3Part0139)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0141 : Tree := (.leaf [o17x2582, o17x2601, o17x2966])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0142 : Tree := (.leaf [o17x2935,o17x2920])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0143 : Tree := (.leaf [o17x2935,o17x2920])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0144 : Tree := (.leaf [o17x2935])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0145 : Tree := (.split [o17x2766, o17x2765,
   o17x2418, o17x2580, o17x2730, o17x2938, o17x2403, o17x2454, o17x2664, o17x2745] q17x3f3Part0141
    q17x3f3Part0142 q17x3f3Part0143 q17x3f3Part0144)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0146 : Tree := (.leaf [o17x2454])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0147 : Tree := (.leaf [o17x2679])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0148 : Tree := (.leaf [o17x2679])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0149 : Tree := (.leaf [o17x2635,o17x2454])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0150 : Tree := (.split
    [o17x2766,o17x2625,o17x2418,o17x2580,o17x2935,o17x2403,o17x2929] q17x3f3Part0146
    q17x3f3Part0147 q17x3f3Part0148 q17x3f3Part0149)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0151 : Tree := (.leaf [o17x2580])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0152 : Tree := (.leaf [o17x2679])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0153 : Tree := (.leaf [o17x2593,o17x2657])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0154 : Tree := (.leaf [o17x2593,o17x2735])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0155 : Tree := (.split [o17x2766, o17x2625, o17x2418,
    o17x2730, o17x2935, o17x2663, o17x2635, o17x2636,
   o17x2664, o17x2640] q17x3f3Part0151 q17x3f3Part0152 q17x3f3Part0153 q17x3f3Part0154)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0156 : Tree := (.leaf [o17x2766])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0157 : Tree := (.leaf [o17x2766])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0158 : Tree := (.leaf [o17x2418,o17x2635])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0159 : Tree := (.leaf [o17x2635,o17x2636,o17x2651])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0160 : Tree := (.split [o17x2593, o17x2735, o17x2580,
    o17x2730, o17x2701, o17x2935, o17x2403, o17x2454,
   o17x2664, o17x2745] q17x3f3Part0156 q17x3f3Part0157 q17x3f3Part0158 q17x3f3Part0159)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0161 : Tree := (.split [o17x2658, o17x2456, o17x2661,
    o17x2975, o17x2976, o17x2632, o17x2682, o17x2633,
   o17x2634, o17x2753, o17x2950, o17x2732, o17x2439, o17x2665, o17x2919, o17x2720, o17x2722,
   o17x2639, o17x2606, o17x2724, o17x2612, o17x2672, o17x2755, o17x2960, o17x2977, o17x2968,
   o17x2756, o17x2761, o17x2708, o17x2709, o17x2974, o17x2655] q17x3f3Part0145 q17x3f3Part0150
    q17x3f3Part0155 q17x3f3Part0160)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0162 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0163 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0164 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0165 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0166 : Tree := (.split [o17x2914, o17x2762, o17x2421,
    o17x2635, o17x2953] q17x3f3Part0162 q17x3f3Part0163 q17x3f3Part0164 q17x3f3Part0165)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0167 : Tree := (.leaf [o17x2762, o17x2980, o17x2953,
    o17x2954, o17x2465, o17x2962])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0168 : Tree := (.leaf
    [o17x2766,o17x2627,o17x2418,o17x2953,o17x2954])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0169 : Tree := (.leaf
    [o17x2593,o17x2766,o17x2735,o17x2976,o17x2737])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0170 : Tree := (.leaf [o17x2593,o17x2762,o17x2735,o17x2737])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0171 : Tree := (.split [o17x2456, o17x2965, o17x2720,
    o17x2955, o17x2639, o17x2960, o17x2977, o17x2901] q17x3f3Part0167 q17x3f3Part0168
    q17x3f3Part0169 q17x3f3Part0170)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0172 : Tree := (.leaf [o17x2762, o17x2901])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0173 : Tree := (.leaf [o17x2661,o17x2976,o17x2935])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0174 : Tree := (.leaf [o17x2661,o17x2976,o17x2636])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0175 : Tree := (.leaf [o17x2762,o17x2595,o17x2661])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0176 : Tree := (.split [o17x2593, o17x2735, o17x2456,
    o17x2682, o17x2965, o17x2635, o17x2720, o17x2737,
   o17x2981] q17x3f3Part0172 q17x3f3Part0173 q17x3f3Part0174 q17x3f3Part0175)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0177 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0178 : Tree := (.split [o17x2658, o17x2580, o17x2730,
    o17x2632, o17x2938, o17x2772, o17x2633, o17x2634,
   o17x2753, o17x2403, o17x2454, o17x2664, o17x2585, o17x2950, o17x2601, o17x2732, o17x2978,
   o17x2665, o17x2919, o17x2667, o17x2739, o17x2668, o17x2956, o17x2722, o17x2966, o17x2606,
   o17x2612, o17x2776, o17x2672, o17x2674, o17x2979, o17x2968, o17x2756, o17x2467, o17x2709,
   o17x2655] q17x3f3Part0166 q17x3f3Part0171 q17x3f3Part0176 q17x3f3Part0177)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0179 : Tree := (.split [o17x2728, o17x2764, o17x2936,
    o17x2412, o17x2714, o17x2436, o17x2628, o17x2759,
   o17x2734, o17x2689, o17x2774, o17x2599, o17x2460, o17x2894, o17x2928, o17x2461, o17x2721,
   o17x2429, o17x2641, o17x2947, o17x2904, o17x2743, o17x2775, o17x2644, o17x2686, o17x2747,
   o17x2706, o17x2948, o17x2945, o17x2673, o17x2432, o17x2949, o17x2937, o17x2925] q17x3f3Part0119
    q17x3f3Part0140 q17x3f3Part0161 q17x3f3Part0178)
/-- Generated certificate helper. -/
noncomputable def q17x3f3Part0180 : Tree := (.split [] q17x3f3Part0000 q17x3f3Part0025
    q17x3f3Part0102 q17x3f3Part0179)

/-- Generated certificate tree. -/
noncomputable def q17x3f3 : Tree := q17x3f3Part0180
theorem okq17x3f3 : (covered 17 dirs17 (1, 2, 4) (0, -1, 0) (1, 0, 1) q17x3f3 |||
  (sunMask% [
      "8z376/2z49/cz33/208000000002z32/220000000800000000c2000002z59/1z248/8z233/8z49",
      "5/2z69/400001101z13/2z14/81z20/1z93/2z25/10000000020008002z24/1z11/8z18/1z19/4",
      "022z15/4z12/2z12/8z72/1z31/40000000008z150/4z212/1z55/4z303/4z38/800004z57/4z7",
      "3/1001z11/204z40/2z18/4002z15/3z12/1z82/c1080200084z15/8z67/10800000002z82/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
