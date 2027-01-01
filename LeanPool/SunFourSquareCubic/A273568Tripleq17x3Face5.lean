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
noncomputable def q17x3f5_part_0000 : Tree := (.leaf [o17x2563, o17x2568, o17x2842,
    o17x3027])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0001 : Tree := (.leaf [o17x2842])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0002 : Tree := (.leaf [o17x2570])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0003 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0004 : Tree := (.leaf [o17x2570])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0005 : Tree := (.split [o17x2563,o17x2666] q17x3f5_part_0001
    q17x3f5_part_0002 q17x3f5_part_0003 q17x3f5_part_0004)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0006 : Tree := (.leaf [o17x2841,o17x2563,o17x2847])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0008 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0009 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0010 : Tree := (.leaf [o17x2760])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0011 : Tree := (.split [o17x2423,o17x2666] q17x3f5_part_0007
    q17x3f5_part_0008 q17x3f5_part_0009 q17x3f5_part_0010)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0012 : Tree := (.split [o17x2485, o17x2544, o17x2545,
    o17x2487, o17x2488, o17x2447,
    o17x2419, o17x2438, o17x2379, o17x2513, o17x2402, o17x2536, o17x2470, o17x2349, o17x2521,
    o17x2853, o17x2351, o17x2537, o17x2553, o17x2524, o17x2554, o17x2531, o17x2477, o17x2505,
    o17x2411, o17x2540, o17x2561] q17x3f5_part_0000 q17x3f5_part_0005 q17x3f5_part_0006
    q17x3f5_part_0011)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0013 : Tree := (.leaf [o17x2545, o17x2552, o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0014 : Tree := (.leaf [o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0015 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0016 : Tree := (.leaf [o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0017 : Tree := (.leaf [o17x2561])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0018 : Tree := (.split [o17x2545,o17x2552] q17x3f5_part_0014
    q17x3f5_part_0015 q17x3f5_part_0016 q17x3f5_part_0017)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0019 : Tree := (.leaf [o17x2563,o17x2570])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0020 : Tree := (.leaf [o17x2552])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0021 : Tree := (.leaf [o17x2760])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0022 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0023 : Tree := (.split [o17x2545,o17x2411,o17x2561]
    q17x3f5_part_0019 q17x3f5_part_0020 q17x3f5_part_0021 q17x3f5_part_0022)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0024 : Tree := (.leaf [o17x2545])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0025 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0026 : Tree := (.leaf [o17x2457])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0027 : Tree := (.leaf [o17x2457])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0028 : Tree := (.split [o17x2715,o17x2350,o17x2561]
    q17x3f5_part_0024 q17x3f5_part_0025 q17x3f5_part_0026 q17x3f5_part_0027)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0029 : Tree := (.split [o17x2485, o17x2544, o17x2487,
    o17x2488, o17x2558, o17x2447, o17x2419, o17x2438,
   o17x2559, o17x2536, o17x2470, o17x2349, o17x2423, o17x2666, o17x2424, o17x2351, o17x2553,
   o17x2524, o17x2803, o17x2882, o17x2505, o17x2368, o17x2369, o17x2374, o17x2540] q17x3f5_part_0013
    q17x3f5_part_0018 q17x3f5_part_0023 q17x3f5_part_0028)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0030 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0031 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0032 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0034 : Tree := (.split [o17x2447] q17x3f5_part_0030
    q17x3f5_part_0031 q17x3f5_part_0032 q17x3f5_part_0033)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0035 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0037 : Tree := (.leaf [o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0038 : Tree := (.leaf [o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0039 : Tree := (.split [o17x2447] q17x3f5_part_0035
    q17x3f5_part_0036 q17x3f5_part_0037 q17x3f5_part_0038)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0040 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0041 : Tree := (.leaf [o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0042 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0043 : Tree := (.leaf [o17x2474])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0044 : Tree := (.split [o17x2447] q17x3f5_part_0040
    q17x3f5_part_0041 q17x3f5_part_0042 q17x3f5_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0045 : Tree := (.leaf [o17x2447])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0046 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0047 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0048 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0049 : Tree := (.split [o17x2474] q17x3f5_part_0045
    q17x3f5_part_0046 q17x3f5_part_0047 q17x3f5_part_0048)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0050 : Tree := (.split [o17x2512, o17x2485, o17x2488,
    o17x2419, o17x2438, o17x2457, o17x2681, o17x2536,
   o17x2349, o17x2852, o17x2521, o17x2853, o17x2351, o17x3028, o17x2524, o17x3029, o17x3027,
   o17x2882, o17x2531, o17x2477, o17x2880, o17x2939, o17x2411, o17x2561] q17x3f5_part_0034
    q17x3f5_part_0039 q17x3f5_part_0044 q17x3f5_part_0049)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0051 : Tree := (.leaf [o17x2485, o17x2487, o17x2488,
    o17x2447,
   o17x2438, o17x2536, o17x2470, o17x2349, o17x2666, o17x2424, o17x2853, o17x2882, o17x2369,
   o17x2540])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0052 : Tree := (.leaf [o17x2369])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0053 : Tree := (.leaf [o17x2629])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0054 : Tree := (.leaf [o17x2369])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0055 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0056 : Tree := (.split [o17x2468, o17x2485, o17x2487,
    o17x2434, o17x2438, o17x2536, o17x2470, o17x2349] q17x3f5_part_0052 q17x3f5_part_0053
    q17x3f5_part_0054 q17x3f5_part_0055)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0057 : Tree := (.leaf [o17x2679,o17x2512,o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0058 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0059 : Tree := (.leaf [o17x2349,o17x2483])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0060 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0061 : Tree := (.leaf [o17x2483,o17x3034,o17x2895])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0062 : Tree := (.split
    [o17x2679,o17x2468,o17x2625,o17x2458,o17x2350] q17x3f5_part_0058 q17x3f5_part_0059
    q17x3f5_part_0060 q17x3f5_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0063 : Tree := (.split [o17x2544, o17x2558, o17x2419,
    o17x3030, o17x2559, o17x2457, o17x2715, o17x2474,
   o17x2560, o17x2351, o17x2637, o17x2481, o17x3031, o17x2477, o17x3032, o17x2505, o17x3033,
   o17x2760, o17x2869, o17x2939, o17x2561] q17x3f5_part_0051 q17x3f5_part_0056 q17x3f5_part_0057
    q17x3f5_part_0062)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0064 : Tree := (.split [o17x2543, o17x2486, o17x2699,
    o17x2479, o17x2533, o17x2345, o17x2484,
    o17x2535, o17x2347, o17x2680, o17x2569, o17x2476, o17x2516, o17x2684, o17x2517, o17x2571,
    o17x2854, o17x3021, o17x2565, o17x2494, o17x2566, o17x3022, o17x2480, o17x3023, o17x2865,
    o17x2441, o17x2862, o17x2482, o17x3024, o17x3025, o17x2733, o17x2473, o17x2366, o17x3026,
    o17x2452, o17x2478] q17x3f5_part_0012 q17x3f5_part_0029 q17x3f5_part_0050 q17x3f5_part_0063)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0065 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0066 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0067 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0068 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0069 : Tree := (.split [o17x2485, o17x2543, o17x2487,
    o17x2486, o17x2488, o17x2447, o17x2344, o17x2414, o17x2536,
   o17x2423, o17x2424, o17x2452] q17x3f5_part_0065 q17x3f5_part_0066 q17x3f5_part_0067
    q17x3f5_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0070 : Tree := (.leaf [o17x2405,
   o17x2361, o17x2477])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0071 : Tree := (.leaf [o17x2361,o17x2477,o17x3038])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0072 : Tree := (.leaf [o17x2543,o17x2715])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0073 : Tree := (.leaf [o17x2543,o17x2715])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0074 : Tree := (.split [o17x2468, o17x2342, o17x2447,
    o17x2344, o17x2536, o17x2474, o17x2424] q17x3f5_part_0070 q17x3f5_part_0071 q17x3f5_part_0072
    q17x3f5_part_0073)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0075 : Tree := (.leaf
    [o17x2468,o17x2485,o17x2543,o17x2625,o17x2447,o17x2629,o17x2715,o17x2536,o17x2424])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0076 : Tree := (.leaf [o17x2424])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0077 : Tree := (.leaf [o17x2424])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0078 : Tree := (.leaf [o17x3031])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0079 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0080 : Tree := (.split
    [o17x2468,o17x2766,o17x2543,o17x2625,o17x2447,o17x2883,o17x2629] q17x3f5_part_0076
    q17x3f5_part_0077 q17x3f5_part_0078 q17x3f5_part_0079)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0081 : Tree := (.split [o17x2544, o17x2479, o17x2345,
    o17x2419, o17x2438,
   o17x2559, o17x2346, o17x2457, o17x2347, o17x2680, o17x2470, o17x2349, o17x2560, o17x2854,
   o17x2350, o17x2351, o17x2440, o17x2471, o17x2463, o17x2355, o17x2803, o17x3032, o17x2472,
   o17x2473, o17x2366, o17x2505, o17x2368, o17x2941, o17x2540, o17x2376, o17x3037] q17x3f5_part_0069
    q17x3f5_part_0074 q17x3f5_part_0075 q17x3f5_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0082 : Tree := (.leaf [o17x2361, o17x2392])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0083 : Tree := (.leaf [o17x2753,o17x2361,o17x2392])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0084 : Tree := (.leaf [o17x2883,o17x2753,o17x2505])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0085 : Tree := (.leaf [o17x2753,o17x2392])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0086 : Tree := (.split [o17x2438, o17x2346, o17x2475,
    o17x2470, o17x2424,
   o17x2466] q17x3f5_part_0082 q17x3f5_part_0083 q17x3f5_part_0084 q17x3f5_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0087 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0088 : Tree := (.leaf [o17x2543,o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0089 : Tree := (.leaf [o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0090 : Tree := (.leaf [o17x2543,o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0091 : Tree := (.leaf [o17x2543,o17x3040])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0092 : Tree := (.split [o17x2766,o17x2883,o17x2475,o17x2753]
    q17x3f5_part_0088 q17x3f5_part_0089 q17x3f5_part_0090 q17x3f5_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0093 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0094 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0095 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0096 : Tree := (.leaf [o17x2341])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0097 : Tree := (.split [o17x2679,o17x2976,o17x2718]
    q17x3f5_part_0093 q17x3f5_part_0094 q17x3f5_part_0095 q17x3f5_part_0096)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0098 : Tree := (.split [o17x2468, o17x2544, o17x2625,
    o17x2419, o17x3030, o17x2559, o17x2457, o17x2347,
   o17x2629, o17x2572, o17x2636, o17x2349, o17x2474, o17x2460, o17x2560, o17x2894, o17x2350,
   o17x2351, o17x2426, o17x2471, o17x2463, o17x2464, o17x3039, o17x2357, o17x2472, o17x2650,
   o17x2473, o17x2366, o17x2367] q17x3f5_part_0086 q17x3f5_part_0087 q17x3f5_part_0092
    q17x3f5_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0099 : Tree := (.leaf [o17x2479, o17x2438, o17x2349,
   o17x2351, o17x2494, o17x2803])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0100 : Tree := (.leaf [o17x2479,o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0101 : Tree := (.leaf [o17x2479,o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0102 : Tree := (.leaf [o17x2479,o17x2438])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0103 : Tree := (.leaf [o17x2636,o17x3040])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0104 : Tree := (.split [o17x2753,o17x2349,o17x3043,o17x2351]
    q17x3f5_part_0100 q17x3f5_part_0101 q17x3f5_part_0102 q17x3f5_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0105 : Tree := (.leaf [o17x2679,o17x2351])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0106 : Tree := (.leaf [o17x2351])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0107 : Tree := (.leaf [o17x2351])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0108 : Tree := (.leaf [o17x2909])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0109 : Tree := (.leaf [o17x2909])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0110 : Tree := (.split [o17x2631,o17x2753,o17x3043,o17x3040]
    q17x3f5_part_0106 q17x3f5_part_0107 q17x3f5_part_0108 q17x3f5_part_0109)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0111 : Tree := (.split [o17x2468, o17x2766, o17x2543,
    o17x2544, o17x2625, o17x2883, o17x3030, o17x2457,
   o17x2680, o17x2475, o17x2629, o17x2572, o17x2474, o17x2483, o17x2560, o17x2350, o17x3031,
   o17x2477, o17x2472, o17x2473, o17x3041, o17x3042] q17x3f5_part_0099 q17x3f5_part_0104
    q17x3f5_part_0105 q17x3f5_part_0110)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0112 : Tree := (.leaf [o17x3031])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0113 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0114 : Tree := (.leaf [o17x3031])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0115 : Tree := (.leaf [o17x2718])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0116 : Tree := (.split [o17x2544, o17x2475, o17x2351,
    o17x2473] q17x3f5_part_0112 q17x3f5_part_0113 q17x3f5_part_0114 q17x3f5_part_0115)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0117 : Tree := (.leaf [o17x2544,o17x2475])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0118 : Tree := (.leaf [o17x2544,o17x2459])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0119 : Tree := (.leaf [o17x2544])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0120 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0121 : Tree := (.split
    [o17x2679,o17x2718,o17x2351,o17x2426,o17x2909] q17x3f5_part_0117 q17x3f5_part_0118
    q17x3f5_part_0119 q17x3f5_part_0120)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0122 : Tree := (.leaf
    [o17x2544,o17x3031,o17x2477,o17x2909,o17x2473])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0123 : Tree := (.leaf [o17x2544,o17x2477])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0124 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0125 : Tree := (.leaf [o17x2544,o17x2477])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0126 : Tree := (.leaf [o17x2477,o17x2707])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0127 : Tree := (.split
    [o17x2679,o17x2418,o17x2680,o17x2426,o17x2909] q17x3f5_part_0123 q17x3f5_part_0124
    q17x3f5_part_0125 q17x3f5_part_0126)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0128 : Tree := (.split [o17x2468, o17x2766, o17x2543,
    o17x2625, o17x2883, o17x3030, o17x2457, o17x2629,
   o17x2753, o17x2636, o17x2474, o17x2460, o17x3043, o17x2560, o17x2894, o17x2350, o17x3034,
   o17x2440, o17x3040, o17x2905, o17x2906, o17x2472, o17x2650, o17x2691, o17x2960, o17x2911]
    q17x3f5_part_0116 q17x3f5_part_0121 q17x3f5_part_0122 q17x3f5_part_0127)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0129 : Tree := (.split [o17x2456, o17x2469, o17x2558,
    o17x2434, o17x2435, o17x2436, o17x2484, o17x2458,
   o17x2547, o17x2573, o17x2551, o17x2522, o17x3035, o17x2427, o17x2537, o17x3022, o17x3036,
   o17x2390, o17x2499, o17x2502, o17x2908, o17x2733, o17x2478, o17x2442, o17x2408, o17x2556,
   o17x2374, o17x2900, o17x2933] q17x3f5_part_0081 q17x3f5_part_0098 q17x3f5_part_0111
    q17x3f5_part_0128)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0130 : Tree := (.leaf [o17x2512, o17x2543, o17x2479,
    o17x2345, o17x2484, o17x2419, o17x2841,
   o17x2457, o17x2347, o17x2680, o17x2569, o17x2681, o17x2852, o17x2480, o17x2825, o17x2609,
   o17x2862])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0131 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0132 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0133 : Tree := (.leaf [o17x2544,o17x2483])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0134 : Tree := (.leaf
    [o17x2483,o17x2638,o17x2825,o17x2889,o17x3051])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0135 : Tree := (.leaf [o17x2483,o17x2638,o17x3051])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0136 : Tree := (.split [o17x2700,o17x2458,o17x2560,o17x2502]
    q17x3f5_part_0132 q17x3f5_part_0133 q17x3f5_part_0134 q17x3f5_part_0135)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0137 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0138 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0139 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0140 : Tree := (.leaf [o17x2818,o17x2560,o17x2716])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0141 : Tree := (.split [o17x2810, o17x2600, o17x2638,
    o17x2825, o17x2941, o17x2393, o17x2848, o17x3051] q17x3f5_part_0137 q17x3f5_part_0138
    q17x3f5_part_0139 q17x3f5_part_0140)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0142 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0143 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0144 : Tree := (.leaf [o17x2629])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0145 : Tree := (.leaf [o17x2629])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0146 : Tree := (.split
    [o17x2700,o17x2976,o17x2458,o17x3052,o17x2483,o17x2638,o17x2716] q17x3f5_part_0142
    q17x3f5_part_0143 q17x3f5_part_0144 q17x3f5_part_0145)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0147 : Tree := (.split [o17x2679, o17x2543, o17x2345,
    o17x2419, o17x2680, o17x2569, o17x2420, o17x2474,
   o17x2571, o17x2609, o17x2477, o17x3032, o17x3050, o17x2895, o17x2452, o17x2407] q17x3f5_part_0131
    q17x3f5_part_0136 q17x3f5_part_0141 q17x3f5_part_0146)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0148 : Tree := (.leaf [o17x2512, o17x2692, o17x2479])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0149 : Tree := (.leaf [o17x2679,o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0150 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0151 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0152 : Tree := (.split [o17x2765, o17x2345, o17x2484,
    o17x2841, o17x2569, o17x2681, o17x2810, o17x2886,
   o17x2702, o17x2817, o17x3053, o17x2600, o17x2818, o17x2852, o17x2571, o17x2603, o17x2864,
   o17x2638, o17x3040, o17x2639, o17x2450, o17x3054, o17x2480, o17x2865, o17x2642, o17x2609,
   o17x2862, o17x2827, o17x2670, o17x3055, o17x2908, o17x2691, o17x2452, o17x2848, o17x3056,
   o17x3051] q17x3f5_part_0148 q17x3f5_part_0149 q17x3f5_part_0150 q17x3f5_part_0151)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0153 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0154 : Tree := (.leaf [o17x2543,o17x2818,o17x2716,o17x2617])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0155 : Tree := (.leaf [o17x2512])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0156 : Tree := (.leaf [o17x2543,o17x2818,o17x2669,o17x2716])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0157 : Tree := (.split [o17x2569, o17x3057, o17x2600,
    o17x2571, o17x2862, o17x3055] q17x3f5_part_0153 q17x3f5_part_0154 q17x3f5_part_0155
    q17x3f5_part_0156)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0158 : Tree := (.leaf [o17x2700,o17x2458])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0159 : Tree := (.leaf [o17x2700,o17x2458])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0160 : Tree := (.leaf [o17x2700,o17x2862])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0161 : Tree := (.leaf [o17x2700,o17x2458])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0162 : Tree := (.split
    [o17x2543,o17x3057,o17x2560,o17x2669,o17x2716,o17x2617] q17x3f5_part_0158 q17x3f5_part_0159
    q17x3f5_part_0160 q17x3f5_part_0161)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0163 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0164 : Tree := (.leaf [o17x2600,o17x2950])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0165 : Tree := (.leaf [o17x2700,o17x2458])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0166 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0167 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0168 : Tree := (.split
    [o17x2543,o17x2560,o17x2667,o17x2669,o17x2716,o17x2617] q17x3f5_part_0164 q17x3f5_part_0165
    q17x3f5_part_0166 q17x3f5_part_0167)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0169 : Tree := (.split [o17x2679, o17x2765, o17x2345,
    o17x2680, o17x2681, o17x2629, o17x2810, o17x2702,
   o17x2474, o17x2666, o17x2603, o17x2638, o17x2529, o17x2648, o17x2705, o17x2941, o17x3051]
    q17x3f5_part_0157 q17x3f5_part_0162 q17x3f5_part_0163 q17x3f5_part_0168)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0170 : Tree := (.split [o17x2468, o17x2435, o17x2883,
    o17x2534, o17x2535, o17x2935, o17x2470, o17x2881,
   o17x2549, o17x2519, o17x2551, o17x2424, o17x2884, o17x3044, o17x3045, o17x3029, o17x2538,
   o17x2528, o17x3046, o17x2703, o17x3031, o17x3047, o17x3048, o17x3049, o17x2846, o17x2868,
   o17x2760] q17x3f5_part_0130 q17x3f5_part_0147 q17x3f5_part_0152 q17x3f5_part_0169)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0171 : Tree := (.leaf [o17x2544, o17x2629, o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0172 : Tree := (.leaf [o17x2544,o17x2629,o17x3052,o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0173 : Tree := (.leaf [o17x3052,o17x2424,o17x3051])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0174 : Tree := (.leaf [o17x2629,o17x3061,o17x3052,o17x2921])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0175 : Tree := (.split [o17x2625, o17x2434, o17x2527,
    o17x2502, o17x2442] q17x3f5_part_0171 q17x3f5_part_0172 q17x3f5_part_0173 q17x3f5_part_0174)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0176 : Tree := (.leaf [o17x2544])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0177 : Tree := (.leaf [o17x2544,o17x2909])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0178 : Tree := (.leaf [o17x3052])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0179 : Tree := (.leaf [o17x2909])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0180 : Tree := (.split [o17x2625, o17x2434, o17x2418,
    o17x2629, o17x3061, o17x2736, o17x2906, o17x2502,
   o17x2921] q17x3f5_part_0176 q17x3f5_part_0177 q17x3f5_part_0178 q17x3f5_part_0179)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0181 : Tree := (.leaf [o17x2569,
   o17x2502])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0182 : Tree := (.leaf [o17x2629,o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0183 : Tree := (.leaf [o17x2629,o17x2528])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0184 : Tree := (.leaf [o17x2629,o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0185 : Tree := (.split [o17x2765, o17x2681, o17x3052,
    o17x2470, o17x2424, o17x2638, o17x2868] q17x3f5_part_0181 q17x3f5_part_0182 q17x3f5_part_0183
    q17x3f5_part_0184)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0186 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0187 : Tree := (.leaf [o17x2909])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0188 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0189 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0190 : Tree := (.split
    [o17x2765,o17x2418,o17x2629,o17x2413,o17x3052,o17x2906,o17x2502,o17x2921] q17x3f5_part_0186
    q17x3f5_part_0187 q17x3f5_part_0188 q17x3f5_part_0189)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0191 : Tree := (.split [o17x2468, o17x2484, o17x2458,
    o17x2551, o17x2666, o17x3031,
   o17x2477, o17x2478] q17x3f5_part_0175 q17x3f5_part_0180 q17x3f5_part_0185 q17x3f5_part_0190)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0192 : Tree := (.leaf [o17x2544])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0193 : Tree := (.leaf [o17x2544])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0194 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0195 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0196 : Tree := (.split [o17x2502] q17x3f5_part_0192
    q17x3f5_part_0193 q17x3f5_part_0194 q17x3f5_part_0195)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0197 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0198 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0199 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0200 : Tree := (.leaf [o17x2350])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0201 : Tree := (.split [o17x2502] q17x3f5_part_0197
    q17x3f5_part_0198 q17x3f5_part_0199 q17x3f5_part_0200)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0202 : Tree := (.leaf [o17x2502])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0203 : Tree := (.leaf [o17x2644])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0204 : Tree := (.leaf [o17x2644])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0205 : Tree := (.leaf [o17x2644])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0206 : Tree := (.split [] q17x3f5_part_0202 q17x3f5_part_0203
    q17x3f5_part_0204 q17x3f5_part_0205)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0207 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0208 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0209 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0210 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0211 : Tree := (.split [o17x2644] q17x3f5_part_0207
    q17x3f5_part_0208 q17x3f5_part_0209 q17x3f5_part_0210)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0212 : Tree := (.split [o17x2468, o17x2625, o17x2627,
    o17x2418, o17x2484, o17x2629, o17x2413, o17x2458,
   o17x2736, o17x2906, o17x2477, o17x2909, o17x2478, o17x2921] q17x3f5_part_0196 q17x3f5_part_0201
    q17x3f5_part_0206 q17x3f5_part_0211)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0213 : Tree := (.leaf [o17x2420])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0214 : Tree := (.leaf [o17x3057])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0215 : Tree := (.leaf [o17x3057])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0216 : Tree := (.leaf [o17x2906])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0217 : Tree := (.split [o17x2470, o17x2424, o17x2529,
    o17x2868] q17x3f5_part_0213 q17x3f5_part_0214 q17x3f5_part_0215 q17x3f5_part_0216)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0218 : Tree := (.leaf [o17x2413,o17x2424])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0219 : Tree := (.leaf [o17x2484,o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0220 : Tree := (.leaf [o17x2424,o17x2529])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0221 : Tree := (.leaf [o17x2413,o17x2675])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0222 : Tree := (.split [o17x2625,o17x2644,o17x2906]
    q17x3f5_part_0218 q17x3f5_part_0219 q17x3f5_part_0220 q17x3f5_part_0221)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0223 : Tree := (.leaf [o17x2667])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0224 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0225 : Tree := (.leaf [o17x2630,o17x2667])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0226 : Tree := (.leaf [o17x2630,o17x2667])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0227 : Tree := (.split [o17x2470,o17x2664,o17x2424]
    q17x3f5_part_0223 q17x3f5_part_0224 q17x3f5_part_0225 q17x3f5_part_0226)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0228 : Tree := (.leaf [o17x2906])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0229 : Tree := (.leaf [o17x2906,o17x2707])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0230 : Tree := (.leaf [o17x2630])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0231 : Tree := (.leaf [o17x2630,o17x2906])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0232 : Tree := (.split [o17x2470,o17x2664,o17x2675]
    q17x3f5_part_0228 q17x3f5_part_0229 q17x3f5_part_0230 q17x3f5_part_0231)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0233 : Tree := (.split [o17x2468, o17x2765, o17x2628,
    o17x2681, o17x2629, o17x2458, o17x2666, o17x2603,
   o17x2638, o17x3062] q17x3f5_part_0217 q17x3f5_part_0222 q17x3f5_part_0227 q17x3f5_part_0232)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0234 : Tree := (.leaf [o17x2484])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0235 : Tree := (.leaf [o17x2484])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0236 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0237 : Tree := (.leaf [o17x2484])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0238 : Tree := (.split [o17x2468, o17x2413, o17x2707]
    q17x3f5_part_0234 q17x3f5_part_0235 q17x3f5_part_0236 q17x3f5_part_0237)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0239 : Tree := (.leaf [o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0240 : Tree := (.leaf [o17x2413])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0241 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0242 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0243 : Tree := (.split [o17x2468,o17x2484,o17x2909]
    q17x3f5_part_0239 q17x3f5_part_0240 q17x3f5_part_0241 q17x3f5_part_0242)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0244 : Tree := (.leaf [o17x2468])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0245 : Tree := (.leaf [o17x2711])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0246 : Tree := (.leaf [o17x2468,o17x2664,o17x2675])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0247 : Tree := (.leaf [o17x2664,o17x2711])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0248 : Tree := (.split
    [o17x2660,o17x2633,o17x3053,o17x2707,o17x2652] q17x3f5_part_0244 q17x3f5_part_0245
    q17x3f5_part_0246 q17x3f5_part_0247)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0249 : Tree := (.leaf [o17x2439])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0250 : Tree := (.leaf [o17x2439])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0251 : Tree := (.leaf [o17x2674])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0252 : Tree := (.leaf [o17x2439])
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0253 : Tree := (.split
    [o17x2660,o17x2633,o17x2668,o17x2652,o17x2711] q17x3f5_part_0249 q17x3f5_part_0250
    q17x3f5_part_0251 q17x3f5_part_0252)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0254 : Tree := (.split [o17x2625, o17x2765, o17x2418,
    o17x2628, o17x2629, o17x2458, o17x2666, o17x2638,
   o17x2644, o17x2906, o17x2478, o17x2709, o17x2974, o17x2687, o17x2944, o17x2653] q17x3f5_part_0238
    q17x3f5_part_0243 q17x3f5_part_0248 q17x3f5_part_0253)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0255 : Tree := (.split [o17x2679, o17x2543, o17x2486,
    o17x2558, o17x2699, o17x2533, o17x2700, o17x2883,
   o17x2680, o17x2701, o17x2631, o17x2702, o17x2685, o17x2483, o17x2919, o17x2560, o17x3044,
   o17x2754, o17x3032, o17x3050, o17x2472, o17x2648, o17x2733, o17x3058, o17x2705, o17x2895,
   o17x2691, o17x2898, o17x2981, o17x3059, o17x2760, o17x2716, o17x2562, o17x2900, o17x2713,
   o17x3060, o17x2561] q17x3f5_part_0191 q17x3f5_part_0212 q17x3f5_part_0233 q17x3f5_part_0254)
/-- Generated certificate helper. -/
noncomputable def q17x3f5_part_0256 : Tree := (.split [] q17x3f5_part_0064 q17x3f5_part_0129
    q17x3f5_part_0170 q17x3f5_part_0255)

/-- Generated certificate tree. -/
noncomputable def q17x3f5 : Tree := q17x3f5_part_0256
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
