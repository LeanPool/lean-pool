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


/-- Subdivision tree `q17x3f5` for the tripleq17x3face5 case. -/
noncomputable def q17x3f5Part0000 : Tree := (.leaf [o17x2563, o17x2568, o17x2842,
    o17x3027])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0001 : Tree := (.leaf [o17x2842])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0002 : Tree := (.leaf [o17x2570])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0004 : Tree := (.leaf [o17x2570])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0005 : Tree := (.split [o17x2563,o17x2666] q17x3f5Part0001
    q17x3f5Part0002 q17x3f5Part0003 q17x3f5Part0004)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0006 : Tree := (.leaf [o17x2841,o17x2563,o17x2847])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0009 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0010 : Tree := (.leaf [o17x2760])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0011 : Tree := (.split [o17x2423,o17x2666] q17x3f5Part0007
    q17x3f5Part0008 q17x3f5Part0009 q17x3f5Part0010)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0012 : Tree := (.split [o17x2485, o17x2544, o17x2545,
    o17x2487, o17x2488, o17x2447,
    o17x2419, o17x2438, o17x2379, o17x2513, o17x2402, o17x2536, o17x2470, o17x2349, o17x2521,
    o17x2853, o17x2351, o17x2537, o17x2553, o17x2524, o17x2554, o17x2531, o17x2477, o17x2505,
    o17x2411, o17x2540, o17x2561] q17x3f5Part0000 q17x3f5Part0005 q17x3f5Part0006
    q17x3f5Part0011)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0013 : Tree := (.leaf [o17x2545, o17x2552, o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0014 : Tree := (.leaf [o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0016 : Tree := (.leaf [o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0017 : Tree := (.leaf [o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0018 : Tree := (.split [o17x2545,o17x2552] q17x3f5Part0014
    q17x3f5Part0015 q17x3f5Part0016 q17x3f5Part0017)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0019 : Tree := (.leaf [o17x2563,o17x2570])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0020 : Tree := (.leaf [o17x2552])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0021 : Tree := (.leaf [o17x2760])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0022 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0023 : Tree := (.split [o17x2545,o17x2411,o17x2561]
    q17x3f5Part0019 q17x3f5Part0020 q17x3f5Part0021 q17x3f5Part0022)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0024 : Tree := (.leaf [o17x2545])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0026 : Tree := (.leaf [o17x2457])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0027 : Tree := (.leaf [o17x2457])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0028 : Tree := (.split [o17x2715,o17x2350,o17x2561]
    q17x3f5Part0024 q17x3f5Part0025 q17x3f5Part0026 q17x3f5Part0027)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0029 : Tree := (.split [o17x2485, o17x2544, o17x2487,
    o17x2488, o17x2558, o17x2447, o17x2419, o17x2438,
   o17x2559, o17x2536, o17x2470, o17x2349, o17x2423, o17x2666, o17x2424, o17x2351, o17x2553,
   o17x2524, o17x2803, o17x2882, o17x2505, o17x2368, o17x2369, o17x2374, o17x2540] q17x3f5Part0013
    q17x3f5Part0018 q17x3f5Part0023 q17x3f5Part0028)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0034 : Tree := (.split [o17x2447] q17x3f5Part0030
    q17x3f5Part0031 q17x3f5Part0032 q17x3f5Part0033)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0037 : Tree := (.leaf [o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0038 : Tree := (.leaf [o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0039 : Tree := (.split [o17x2447] q17x3f5Part0035
    q17x3f5Part0036 q17x3f5Part0037 q17x3f5Part0038)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0041 : Tree := (.leaf [o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0043 : Tree := (.leaf [o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0044 : Tree := (.split [o17x2447] q17x3f5Part0040
    q17x3f5Part0041 q17x3f5Part0042 q17x3f5Part0043)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0045 : Tree := (.leaf [o17x2447])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0046 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0047 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0048 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0049 : Tree := (.split [o17x2474] q17x3f5Part0045
    q17x3f5Part0046 q17x3f5Part0047 q17x3f5Part0048)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0050 : Tree := (.split [o17x2512, o17x2485, o17x2488,
    o17x2419, o17x2438, o17x2457, o17x2681, o17x2536,
   o17x2349, o17x2852, o17x2521, o17x2853, o17x2351, o17x3028, o17x2524, o17x3029, o17x3027,
   o17x2882, o17x2531, o17x2477, o17x2880, o17x2939, o17x2411, o17x2561] q17x3f5Part0034
    q17x3f5Part0039 q17x3f5Part0044 q17x3f5Part0049)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0051 : Tree := (.leaf [o17x2485, o17x2487, o17x2488,
    o17x2447,
   o17x2438, o17x2536, o17x2470, o17x2349, o17x2666, o17x2424, o17x2853, o17x2882, o17x2369,
   o17x2540])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0052 : Tree := (.leaf [o17x2369])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0053 : Tree := (.leaf [o17x2629])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0054 : Tree := (.leaf [o17x2369])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0056 : Tree := (.split [o17x2468, o17x2485, o17x2487,
    o17x2434, o17x2438, o17x2536, o17x2470, o17x2349] q17x3f5Part0052 q17x3f5Part0053
    q17x3f5Part0054 q17x3f5Part0055)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0057 : Tree := (.leaf [o17x2679,o17x2512,o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0058 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0059 : Tree := (.leaf [o17x2349,o17x2483])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0060 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0061 : Tree := (.leaf [o17x2483,o17x3034,o17x2895])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0062 : Tree := (.split
    [o17x2679,o17x2468,o17x2625,o17x2458,o17x2350] q17x3f5Part0058 q17x3f5Part0059
    q17x3f5Part0060 q17x3f5Part0061)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0063 : Tree := (.split [o17x2544, o17x2558, o17x2419,
    o17x3030, o17x2559, o17x2457, o17x2715, o17x2474,
   o17x2560, o17x2351, o17x2637, o17x2481, o17x3031, o17x2477, o17x3032, o17x2505, o17x3033,
   o17x2760, o17x2869, o17x2939, o17x2561] q17x3f5Part0051 q17x3f5Part0056 q17x3f5Part0057
    q17x3f5Part0062)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0064 : Tree := (.split [o17x2543, o17x2486, o17x2699,
    o17x2479, o17x2533, o17x2345, o17x2484,
    o17x2535, o17x2347, o17x2680, o17x2569, o17x2476, o17x2516, o17x2684, o17x2517, o17x2571,
    o17x2854, o17x3021, o17x2565, o17x2494, o17x2566, o17x3022, o17x2480, o17x3023, o17x2865,
    o17x2441, o17x2862, o17x2482, o17x3024, o17x3025, o17x2733, o17x2473, o17x2366, o17x3026,
    o17x2452, o17x2478] q17x3f5Part0012 q17x3f5Part0029 q17x3f5Part0050 q17x3f5Part0063)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0067 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0068 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0069 : Tree := (.split [o17x2485, o17x2543, o17x2487,
    o17x2486, o17x2488, o17x2447, o17x2344, o17x2414, o17x2536,
   o17x2423, o17x2424, o17x2452] q17x3f5Part0065 q17x3f5Part0066 q17x3f5Part0067
    q17x3f5Part0068)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0070 : Tree := (.leaf [o17x2405,
   o17x2361, o17x2477])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0071 : Tree := (.leaf [o17x2361,o17x2477,o17x3038])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0072 : Tree := (.leaf [o17x2543,o17x2715])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0073 : Tree := (.leaf [o17x2543,o17x2715])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0074 : Tree := (.split [o17x2468, o17x2342, o17x2447,
    o17x2344, o17x2536, o17x2474, o17x2424] q17x3f5Part0070 q17x3f5Part0071 q17x3f5Part0072
    q17x3f5Part0073)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0075 : Tree := (.leaf
    [o17x2468,o17x2485,o17x2543,o17x2625,o17x2447,o17x2629,o17x2715,o17x2536,o17x2424])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0076 : Tree := (.leaf [o17x2424])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0077 : Tree := (.leaf [o17x2424])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0078 : Tree := (.leaf [o17x3031])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0080 : Tree := (.split
    [o17x2468,o17x2766,o17x2543,o17x2625,o17x2447,o17x2883,o17x2629] q17x3f5Part0076
    q17x3f5Part0077 q17x3f5Part0078 q17x3f5Part0079)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0081 : Tree := (.split [o17x2544, o17x2479, o17x2345,
    o17x2419, o17x2438,
   o17x2559, o17x2346, o17x2457, o17x2347, o17x2680, o17x2470, o17x2349, o17x2560, o17x2854,
   o17x2350, o17x2351, o17x2440, o17x2471, o17x2463, o17x2355, o17x2803, o17x3032, o17x2472,
   o17x2473, o17x2366, o17x2505, o17x2368, o17x2941, o17x2540, o17x2376, o17x3037] q17x3f5Part0069
    q17x3f5Part0074 q17x3f5Part0075 q17x3f5Part0080)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0082 : Tree := (.leaf [o17x2361, o17x2392])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0083 : Tree := (.leaf [o17x2753,o17x2361,o17x2392])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0084 : Tree := (.leaf [o17x2883,o17x2753,o17x2505])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0085 : Tree := (.leaf [o17x2753,o17x2392])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0086 : Tree := (.split [o17x2438, o17x2346, o17x2475,
    o17x2470, o17x2424,
   o17x2466] q17x3f5Part0082 q17x3f5Part0083 q17x3f5Part0084 q17x3f5Part0085)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0087 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0088 : Tree := (.leaf [o17x2543,o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0089 : Tree := (.leaf [o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0090 : Tree := (.leaf [o17x2543,o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0091 : Tree := (.leaf [o17x2543,o17x3040])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0092 : Tree := (.split [o17x2766,o17x2883,o17x2475,o17x2753]
    q17x3f5Part0088 q17x3f5Part0089 q17x3f5Part0090 q17x3f5Part0091)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0093 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0094 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0095 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0096 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0097 : Tree := (.split [o17x2679,o17x2976,o17x2718]
    q17x3f5Part0093 q17x3f5Part0094 q17x3f5Part0095 q17x3f5Part0096)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0098 : Tree := (.split [o17x2468, o17x2544, o17x2625,
    o17x2419, o17x3030, o17x2559, o17x2457, o17x2347,
   o17x2629, o17x2572, o17x2636, o17x2349, o17x2474, o17x2460, o17x2560, o17x2894, o17x2350,
   o17x2351, o17x2426, o17x2471, o17x2463, o17x2464, o17x3039, o17x2357, o17x2472, o17x2650,
   o17x2473, o17x2366, o17x2367] q17x3f5Part0086 q17x3f5Part0087 q17x3f5Part0092
    q17x3f5Part0097)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0099 : Tree := (.leaf [o17x2479, o17x2438, o17x2349,
   o17x2351, o17x2494, o17x2803])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0100 : Tree := (.leaf [o17x2479,o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0101 : Tree := (.leaf [o17x2479,o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0102 : Tree := (.leaf [o17x2479,o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0103 : Tree := (.leaf [o17x2636,o17x3040])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0104 : Tree := (.split [o17x2753,o17x2349,o17x3043,o17x2351]
    q17x3f5Part0100 q17x3f5Part0101 q17x3f5Part0102 q17x3f5Part0103)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0105 : Tree := (.leaf [o17x2679,o17x2351])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0106 : Tree := (.leaf [o17x2351])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0107 : Tree := (.leaf [o17x2351])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0108 : Tree := (.leaf [o17x2909])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0109 : Tree := (.leaf [o17x2909])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0110 : Tree := (.split [o17x2631,o17x2753,o17x3043,o17x3040]
    q17x3f5Part0106 q17x3f5Part0107 q17x3f5Part0108 q17x3f5Part0109)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0111 : Tree := (.split [o17x2468, o17x2766, o17x2543,
    o17x2544, o17x2625, o17x2883, o17x3030, o17x2457,
   o17x2680, o17x2475, o17x2629, o17x2572, o17x2474, o17x2483, o17x2560, o17x2350, o17x3031,
   o17x2477, o17x2472, o17x2473, o17x3041, o17x3042] q17x3f5Part0099 q17x3f5Part0104
    q17x3f5Part0105 q17x3f5Part0110)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0112 : Tree := (.leaf [o17x3031])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0114 : Tree := (.leaf [o17x3031])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0115 : Tree := (.leaf [o17x2718])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0116 : Tree := (.split [o17x2544, o17x2475, o17x2351,
    o17x2473] q17x3f5Part0112 q17x3f5Part0113 q17x3f5Part0114 q17x3f5Part0115)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0117 : Tree := (.leaf [o17x2544,o17x2475])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0118 : Tree := (.leaf [o17x2544,o17x2459])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0119 : Tree := (.leaf [o17x2544])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0121 : Tree := (.split
    [o17x2679,o17x2718,o17x2351,o17x2426,o17x2909] q17x3f5Part0117 q17x3f5Part0118
    q17x3f5Part0119 q17x3f5Part0120)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0122 : Tree := (.leaf
    [o17x2544,o17x3031,o17x2477,o17x2909,o17x2473])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0123 : Tree := (.leaf [o17x2544,o17x2477])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0125 : Tree := (.leaf [o17x2544,o17x2477])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0126 : Tree := (.leaf [o17x2477,o17x2707])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0127 : Tree := (.split
    [o17x2679,o17x2418,o17x2680,o17x2426,o17x2909] q17x3f5Part0123 q17x3f5Part0124
    q17x3f5Part0125 q17x3f5Part0126)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0128 : Tree := (.split [o17x2468, o17x2766, o17x2543,
    o17x2625, o17x2883, o17x3030, o17x2457, o17x2629,
   o17x2753, o17x2636, o17x2474, o17x2460, o17x3043, o17x2560, o17x2894, o17x2350, o17x3034,
   o17x2440, o17x3040, o17x2905, o17x2906, o17x2472, o17x2650, o17x2691, o17x2960, o17x2911]
    q17x3f5Part0116 q17x3f5Part0121 q17x3f5Part0122 q17x3f5Part0127)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0129 : Tree := (.split [o17x2456, o17x2469, o17x2558,
    o17x2434, o17x2435, o17x2436, o17x2484, o17x2458,
   o17x2547, o17x2573, o17x2551, o17x2522, o17x3035, o17x2427, o17x2537, o17x3022, o17x3036,
   o17x2390, o17x2499, o17x2502, o17x2908, o17x2733, o17x2478, o17x2442, o17x2408, o17x2556,
   o17x2374, o17x2900, o17x2933] q17x3f5Part0081 q17x3f5Part0098 q17x3f5Part0111
    q17x3f5Part0128)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0130 : Tree := (.leaf [o17x2512, o17x2543, o17x2479,
    o17x2345, o17x2484, o17x2419, o17x2841,
   o17x2457, o17x2347, o17x2680, o17x2569, o17x2681, o17x2852, o17x2480, o17x2825, o17x2609,
   o17x2862])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0131 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0132 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0133 : Tree := (.leaf [o17x2544,o17x2483])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0134 : Tree := (.leaf
    [o17x2483,o17x2638,o17x2825,o17x2889,o17x3051])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0135 : Tree := (.leaf [o17x2483,o17x2638,o17x3051])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0136 : Tree := (.split [o17x2700,o17x2458,o17x2560,o17x2502]
    q17x3f5Part0132 q17x3f5Part0133 q17x3f5Part0134 q17x3f5Part0135)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0137 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0138 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0139 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0140 : Tree := (.leaf [o17x2818,o17x2560,o17x2716])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0141 : Tree := (.split [o17x2810, o17x2600, o17x2638,
    o17x2825, o17x2941, o17x2393, o17x2848, o17x3051] q17x3f5Part0137 q17x3f5Part0138
    q17x3f5Part0139 q17x3f5Part0140)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0144 : Tree := (.leaf [o17x2629])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0145 : Tree := (.leaf [o17x2629])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0146 : Tree := (.split
    [o17x2700,o17x2976,o17x2458,o17x3052,o17x2483,o17x2638,o17x2716] q17x3f5Part0142
    q17x3f5Part0143 q17x3f5Part0144 q17x3f5Part0145)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0147 : Tree := (.split [o17x2679, o17x2543, o17x2345,
    o17x2419, o17x2680, o17x2569, o17x2420, o17x2474,
   o17x2571, o17x2609, o17x2477, o17x3032, o17x3050, o17x2895, o17x2452, o17x2407] q17x3f5Part0131
    q17x3f5Part0136 q17x3f5Part0141 q17x3f5Part0146)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0148 : Tree := (.leaf [o17x2512, o17x2692, o17x2479])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0149 : Tree := (.leaf [o17x2679,o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0150 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0151 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0152 : Tree := (.split [o17x2765, o17x2345, o17x2484,
    o17x2841, o17x2569, o17x2681, o17x2810, o17x2886,
   o17x2702, o17x2817, o17x3053, o17x2600, o17x2818, o17x2852, o17x2571, o17x2603, o17x2864,
   o17x2638, o17x3040, o17x2639, o17x2450, o17x3054, o17x2480, o17x2865, o17x2642, o17x2609,
   o17x2862, o17x2827, o17x2670, o17x3055, o17x2908, o17x2691, o17x2452, o17x2848, o17x3056,
   o17x3051] q17x3f5Part0148 q17x3f5Part0149 q17x3f5Part0150 q17x3f5Part0151)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0153 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0154 : Tree := (.leaf [o17x2543,o17x2818,o17x2716,o17x2617])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0155 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0156 : Tree := (.leaf [o17x2543,o17x2818,o17x2669,o17x2716])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0157 : Tree := (.split [o17x2569, o17x3057, o17x2600,
    o17x2571, o17x2862, o17x3055] q17x3f5Part0153 q17x3f5Part0154 q17x3f5Part0155
    q17x3f5Part0156)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0158 : Tree := (.leaf [o17x2700,o17x2458])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0159 : Tree := (.leaf [o17x2700,o17x2458])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0160 : Tree := (.leaf [o17x2700,o17x2862])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0161 : Tree := (.leaf [o17x2700,o17x2458])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0162 : Tree := (.split
    [o17x2543,o17x3057,o17x2560,o17x2669,o17x2716,o17x2617] q17x3f5Part0158 q17x3f5Part0159
    q17x3f5Part0160 q17x3f5Part0161)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0163 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0164 : Tree := (.leaf [o17x2600,o17x2950])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0165 : Tree := (.leaf [o17x2700,o17x2458])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0166 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0167 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0168 : Tree := (.split
    [o17x2543,o17x2560,o17x2667,o17x2669,o17x2716,o17x2617] q17x3f5Part0164 q17x3f5Part0165
    q17x3f5Part0166 q17x3f5Part0167)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0169 : Tree := (.split [o17x2679, o17x2765, o17x2345,
    o17x2680, o17x2681, o17x2629, o17x2810, o17x2702,
   o17x2474, o17x2666, o17x2603, o17x2638, o17x2529, o17x2648, o17x2705, o17x2941, o17x3051]
    q17x3f5Part0157 q17x3f5Part0162 q17x3f5Part0163 q17x3f5Part0168)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0170 : Tree := (.split [o17x2468, o17x2435, o17x2883,
    o17x2534, o17x2535, o17x2935, o17x2470, o17x2881,
   o17x2549, o17x2519, o17x2551, o17x2424, o17x2884, o17x3044, o17x3045, o17x3029, o17x2538,
   o17x2528, o17x3046, o17x2703, o17x3031, o17x3047, o17x3048, o17x3049, o17x2846, o17x2868,
   o17x2760] q17x3f5Part0130 q17x3f5Part0147 q17x3f5Part0152 q17x3f5Part0169)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0171 : Tree := (.leaf [o17x2544, o17x2629, o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0172 : Tree := (.leaf [o17x2544,o17x2629,o17x3052,o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0173 : Tree := (.leaf [o17x3052,o17x2424,o17x3051])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0174 : Tree := (.leaf [o17x2629,o17x3061,o17x3052,o17x2921])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0175 : Tree := (.split [o17x2625, o17x2434, o17x2527,
    o17x2502, o17x2442] q17x3f5Part0171 q17x3f5Part0172 q17x3f5Part0173 q17x3f5Part0174)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0176 : Tree := (.leaf [o17x2544])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0177 : Tree := (.leaf [o17x2544,o17x2909])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0178 : Tree := (.leaf [o17x3052])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0179 : Tree := (.leaf [o17x2909])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0180 : Tree := (.split [o17x2625, o17x2434, o17x2418,
    o17x2629, o17x3061, o17x2736, o17x2906, o17x2502,
   o17x2921] q17x3f5Part0176 q17x3f5Part0177 q17x3f5Part0178 q17x3f5Part0179)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0181 : Tree := (.leaf [o17x2569,
   o17x2502])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0182 : Tree := (.leaf [o17x2629,o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0183 : Tree := (.leaf [o17x2629,o17x2528])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0184 : Tree := (.leaf [o17x2629,o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0185 : Tree := (.split [o17x2765, o17x2681, o17x3052,
    o17x2470, o17x2424, o17x2638, o17x2868] q17x3f5Part0181 q17x3f5Part0182 q17x3f5Part0183
    q17x3f5Part0184)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0187 : Tree := (.leaf [o17x2909])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0190 : Tree := (.split
    [o17x2765,o17x2418,o17x2629,o17x2413,o17x3052,o17x2906,o17x2502,o17x2921] q17x3f5Part0186
    q17x3f5Part0187 q17x3f5Part0188 q17x3f5Part0189)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0191 : Tree := (.split [o17x2468, o17x2484, o17x2458,
    o17x2551, o17x2666, o17x3031,
   o17x2477, o17x2478] q17x3f5Part0175 q17x3f5Part0180 q17x3f5Part0185 q17x3f5Part0190)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0192 : Tree := (.leaf [o17x2544])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0193 : Tree := (.leaf [o17x2544])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0196 : Tree := (.split [o17x2502] q17x3f5Part0192
    q17x3f5Part0193 q17x3f5Part0194 q17x3f5Part0195)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0197 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0198 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0199 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0200 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0201 : Tree := (.split [o17x2502] q17x3f5Part0197
    q17x3f5Part0198 q17x3f5Part0199 q17x3f5Part0200)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0202 : Tree := (.leaf [o17x2502])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0203 : Tree := (.leaf [o17x2644])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0204 : Tree := (.leaf [o17x2644])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0205 : Tree := (.leaf [o17x2644])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0206 : Tree := (.split [] q17x3f5Part0202 q17x3f5Part0203
    q17x3f5Part0204 q17x3f5Part0205)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0210 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0211 : Tree := (.split [o17x2644] q17x3f5Part0207
    q17x3f5Part0208 q17x3f5Part0209 q17x3f5Part0210)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0212 : Tree := (.split [o17x2468, o17x2625, o17x2627,
    o17x2418, o17x2484, o17x2629, o17x2413, o17x2458,
   o17x2736, o17x2906, o17x2477, o17x2909, o17x2478, o17x2921] q17x3f5Part0196 q17x3f5Part0201
    q17x3f5Part0206 q17x3f5Part0211)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0213 : Tree := (.leaf [o17x2420])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0214 : Tree := (.leaf [o17x3057])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0215 : Tree := (.leaf [o17x3057])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0216 : Tree := (.leaf [o17x2906])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0217 : Tree := (.split [o17x2470, o17x2424, o17x2529,
    o17x2868] q17x3f5Part0213 q17x3f5Part0214 q17x3f5Part0215 q17x3f5Part0216)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0218 : Tree := (.leaf [o17x2413,o17x2424])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0219 : Tree := (.leaf [o17x2484,o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0220 : Tree := (.leaf [o17x2424,o17x2529])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0221 : Tree := (.leaf [o17x2413,o17x2675])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0222 : Tree := (.split [o17x2625,o17x2644,o17x2906]
    q17x3f5Part0218 q17x3f5Part0219 q17x3f5Part0220 q17x3f5Part0221)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0223 : Tree := (.leaf [o17x2667])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0225 : Tree := (.leaf [o17x2630,o17x2667])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0226 : Tree := (.leaf [o17x2630,o17x2667])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0227 : Tree := (.split [o17x2470,o17x2664,o17x2424]
    q17x3f5Part0223 q17x3f5Part0224 q17x3f5Part0225 q17x3f5Part0226)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0228 : Tree := (.leaf [o17x2906])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0229 : Tree := (.leaf [o17x2906,o17x2707])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0230 : Tree := (.leaf [o17x2630])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0231 : Tree := (.leaf [o17x2630,o17x2906])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0232 : Tree := (.split [o17x2470,o17x2664,o17x2675]
    q17x3f5Part0228 q17x3f5Part0229 q17x3f5Part0230 q17x3f5Part0231)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0233 : Tree := (.split [o17x2468, o17x2765, o17x2628,
    o17x2681, o17x2629, o17x2458, o17x2666, o17x2603,
   o17x2638, o17x3062] q17x3f5Part0217 q17x3f5Part0222 q17x3f5Part0227 q17x3f5Part0232)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0234 : Tree := (.leaf [o17x2484])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0235 : Tree := (.leaf [o17x2484])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0237 : Tree := (.leaf [o17x2484])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0238 : Tree := (.split [o17x2468, o17x2413, o17x2707]
    q17x3f5Part0234 q17x3f5Part0235 q17x3f5Part0236 q17x3f5Part0237)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0239 : Tree := (.leaf [o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0240 : Tree := (.leaf [o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0243 : Tree := (.split [o17x2468,o17x2484,o17x2909]
    q17x3f5Part0239 q17x3f5Part0240 q17x3f5Part0241 q17x3f5Part0242)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0244 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0245 : Tree := (.leaf [o17x2711])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0246 : Tree := (.leaf [o17x2468,o17x2664,o17x2675])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0247 : Tree := (.leaf [o17x2664,o17x2711])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0248 : Tree := (.split
    [o17x2660,o17x2633,o17x3053,o17x2707,o17x2652] q17x3f5Part0244 q17x3f5Part0245
    q17x3f5Part0246 q17x3f5Part0247)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0249 : Tree := (.leaf [o17x2439])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0250 : Tree := (.leaf [o17x2439])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0251 : Tree := (.leaf [o17x2674])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0252 : Tree := (.leaf [o17x2439])
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0253 : Tree := (.split
    [o17x2660,o17x2633,o17x2668,o17x2652,o17x2711] q17x3f5Part0249 q17x3f5Part0250
    q17x3f5Part0251 q17x3f5Part0252)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0254 : Tree := (.split [o17x2625, o17x2765, o17x2418,
    o17x2628, o17x2629, o17x2458, o17x2666, o17x2638,
   o17x2644, o17x2906, o17x2478, o17x2709, o17x2974, o17x2687, o17x2944, o17x2653] q17x3f5Part0238
    q17x3f5Part0243 q17x3f5Part0248 q17x3f5Part0253)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0255 : Tree := (.split [o17x2679, o17x2543, o17x2486,
    o17x2558, o17x2699, o17x2533, o17x2700, o17x2883,
   o17x2680, o17x2701, o17x2631, o17x2702, o17x2685, o17x2483, o17x2919, o17x2560, o17x3044,
   o17x2754, o17x3032, o17x3050, o17x2472, o17x2648, o17x2733, o17x3058, o17x2705, o17x2895,
   o17x2691, o17x2898, o17x2981, o17x3059, o17x2760, o17x2716, o17x2562, o17x2900, o17x2713,
   o17x3060, o17x2561] q17x3f5Part0191 q17x3f5Part0212 q17x3f5Part0233 q17x3f5Part0254)
/-- Generated certificate helper. -/
noncomputable def q17x3f5Part0256 : Tree := (.split [] q17x3f5Part0064 q17x3f5Part0129
    q17x3f5Part0170 q17x3f5Part0255)

/-- Generated certificate tree. -/
noncomputable def q17x3f5 : Tree := q17x3f5Part0256
theorem okq17x3f5 : (covered 17 dirs17 (1, 2, 4) (0, 0, -1) (1, 1, 0) q17x3f5 |||
  (sunMask% [
      "4z52/2z1076/401z14/1z76/8z14/5z33/3100000003000800204z76/3z19/ez21/8z60/d00000",
      "00004410000000800008z28/8000004000000008z108/8000021cz408/6000000008z729/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
