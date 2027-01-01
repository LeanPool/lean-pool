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


/-- Subdivision tree `q17x3f1` for the tripleq17x3face1 case. -/
noncomputable def q17x3f1_part_0000 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0001 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0002 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0003 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0004 : Tree := (.split [o17x2592, o17x2593, o17x2594,
    o17x2595, o17x2596, o17x2597, o17x2598,
    o17x2599, o17x2600, o17x2601, o17x2602, o17x2603, o17x2604, o17x2605, o17x2606, o17x2607,
    o17x2608, o17x2609, o17x2610, o17x2611, o17x2612, o17x2613, o17x2614, o17x2615, o17x2616,
    o17x2617, o17x2618, o17x2619, o17x2620, o17x2621, o17x2622, o17x2623] q17x3f1_part_0000
    q17x3f1_part_0001 q17x3f1_part_0002 q17x3f1_part_0003)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0005 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0006 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0007 : Tree := (.leaf [o17x2418])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0008 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0009 : Tree := (.leaf [o17x2418])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0010 : Tree := (.split [o17x2679, o17x2680, o17x2681,
    o17x2682, o17x2683, o17x2684, o17x2685, o17x2686,
   o17x2687, o17x2688] q17x3f1_part_0006 q17x3f1_part_0007 q17x3f1_part_0008 q17x3f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0011 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0012 : Tree := (.leaf [o17x2692,
   o17x2693, o17x2683, o17x2694, o17x2695])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0013 : Tree := (.leaf
    [o17x2680,o17x2681,o17x2683,o17x2685,o17x2696])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0014 : Tree := (.leaf [o17x2692,o17x2681,o17x2683,o17x2695])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0015 : Tree := (.leaf [o17x2693,o17x2697,o17x2698])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0016 : Tree := (.split [o17x2593, o17x2682, o17x2689,
    o17x2427, o17x2690, o17x2608, o17x2691] q17x3f1_part_0012 q17x3f1_part_0013 q17x3f1_part_0014
    q17x3f1_part_0015)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0017 : Tree := (.split [o17x2657,
   o17x2658, o17x2659, o17x2456, o17x2660, o17x2661, o17x2662, o17x2663, o17x2599, o17x2664,
   o17x2601, o17x2665, o17x2666, o17x2667, o17x2668, o17x2669, o17x2670, o17x2671, o17x2672,
   o17x2673, o17x2674, o17x2675, o17x2676, o17x2677, o17x2678] q17x3f1_part_0005 q17x3f1_part_0010
    q17x3f1_part_0011 q17x3f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0018 : Tree := (.leaf [o17x2713])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0019 : Tree := (.leaf [o17x2713])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0020 : Tree := (.leaf [o17x2672])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0021 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0022 : Tree := (.split [o17x2664, o17x2674, o17x2687]
    q17x3f1_part_0018 q17x3f1_part_0019 q17x3f1_part_0020 q17x3f1_part_0021)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0023 : Tree := (.leaf [o17x2664])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0025 : Tree := (.leaf [o17x2664])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0026 : Tree := (.leaf [o17x2664])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0027 : Tree := (.split [o17x2674,o17x2687,o17x2713]
    q17x3f1_part_0023 q17x3f1_part_0024 q17x3f1_part_0025 q17x3f1_part_0026)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0028 : Tree := (.leaf [o17x2674])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0029 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0030 : Tree := (.leaf [o17x2675])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0031 : Tree := (.leaf [o17x2674])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0032 : Tree := (.split [o17x2543,o17x2664,o17x2687,o17x2713]
    q17x3f1_part_0028 q17x3f1_part_0029 q17x3f1_part_0030 q17x3f1_part_0031)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0033 : Tree := (.leaf [o17x2714,o17x2682])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0034 : Tree := (.leaf [o17x2714,o17x2682])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0035 : Tree := (.leaf [o17x2687,o17x2713])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0036 : Tree := (.leaf [o17x2714,o17x2682])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0037 : Tree := (.split [o17x2664,o17x2439] q17x3f1_part_0033
    q17x3f1_part_0034 q17x3f1_part_0035 q17x3f1_part_0036)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0038 : Tree := (.split [o17x2679, o17x2558, o17x2699,
    o17x2533, o17x2418, o17x2700, o17x2660, o17x2661,
   o17x2662, o17x2680, o17x2701, o17x2702, o17x2483, o17x2666, o17x2668, o17x2703, o17x2704,
   o17x2705, o17x2706, o17x2673, o17x2707, o17x2708, o17x2709, o17x2710, o17x2677, o17x2711,
   o17x2712, o17x2688] q17x3f1_part_0022 q17x3f1_part_0027 q17x3f1_part_0032 q17x3f1_part_0037)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0039 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0040 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0041 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0042 : Tree := (.leaf [o17x2667])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0043 : Tree := (.leaf [o17x2662])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0044 : Tree := (.split [o17x2543,o17x2660] q17x3f1_part_0040
    q17x3f1_part_0041 q17x3f1_part_0042 q17x3f1_part_0043)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0045 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0046 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0047 : Tree := (.split [o17x2679, o17x2468, o17x2680,
    o17x2681, o17x2701, o17x2715, o17x2702, o17x2664,
   o17x2685, o17x2483, o17x2666, o17x2668, o17x2603, o17x2669, o17x2705, o17x2706, o17x2675,
   o17x2716] q17x3f1_part_0039 q17x3f1_part_0044 q17x3f1_part_0045 q17x3f1_part_0046)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0048 : Tree := (.leaf [o17x2593,
   o17x2714, o17x2730, o17x2731, o17x2601, o17x2690])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0049 : Tree := (.leaf
    [o17x2679,o17x2714,o17x2418,o17x2730,o17x2683])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0050 : Tree := (.leaf
    [o17x2593,o17x2418,o17x2680,o17x2683,o17x2601])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0051 : Tree := (.leaf
    [o17x2593,o17x2714,o17x2418,o17x2730,o17x2731])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0052 : Tree := (.split [o17x2657, o17x2659, o17x2728,
    o17x2689, o17x2698, o17x2729, o17x2676] q17x3f1_part_0048 q17x3f1_part_0049 q17x3f1_part_0050
    q17x3f1_part_0051)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0053 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0054 : Tree := (.leaf [o17x2702])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0055 : Tree := (.leaf [o17x2702])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0056 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0057 : Tree := (.split
    [o17x2679,o17x2714,o17x2418,o17x2436,o17x2732,o17x2439,o17x2703,o17x2733] q17x3f1_part_0053
    q17x3f1_part_0054 q17x3f1_part_0055 q17x3f1_part_0056)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0058 : Tree := (.leaf [o17x2601, o17x2687, o17x2688])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0059 : Tree := (.leaf [o17x2714,o17x2702])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0060 : Tree := (.leaf [o17x2702,o17x2688])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0061 : Tree := (.leaf [o17x2714])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0062 : Tree := (.split [o17x2679, o17x2418, o17x2680,
    o17x2683, o17x2666, o17x2703, o17x2733, o17x2711] q17x3f1_part_0058 q17x3f1_part_0059
    q17x3f1_part_0060 q17x3f1_part_0061)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0063 : Tree := (.leaf [o17x2593])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0064 : Tree := (.leaf [o17x2679,o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0065 : Tree := (.leaf [o17x2679])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0066 : Tree := (.leaf [o17x2679,o17x2593])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0067 : Tree := (.split [o17x2657, o17x2659, o17x2728,
    o17x2714, o17x2418, o17x2436, o17x2730, o17x2734,
   o17x2689] q17x3f1_part_0063 q17x3f1_part_0064 q17x3f1_part_0065 q17x3f1_part_0066)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0068 : Tree := (.split [o17x2658, o17x2456, o17x2717,
    o17x2660, o17x2661, o17x2662, o17x2701, o17x2718,
   o17x2682, o17x2663, o17x2599, o17x2664, o17x2719, o17x2460, o17x2720, o17x2668, o17x2427,
   o17x2464, o17x2696, o17x2721, o17x2722, o17x2723, o17x2724, o17x2686, o17x2672, o17x2673,
   o17x2707, o17x2674, o17x2725, o17x2675, o17x2726, o17x2709, o17x2727, o17x2712] q17x3f1_part_0052
    q17x3f1_part_0057 q17x3f1_part_0062 q17x3f1_part_0067)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0069 : Tree := (.split [o17x2625, o17x2626, o17x2627,
    o17x2628, o17x2629, o17x2630, o17x2631, o17x2632,
   o17x2633, o17x2634, o17x2635, o17x2636, o17x2637, o17x2638, o17x2639, o17x2640, o17x2641,
   o17x2642, o17x2643, o17x2644, o17x2645, o17x2646, o17x2647, o17x2648, o17x2649, o17x2650,
   o17x2651, o17x2617, o17x2652, o17x2653, o17x2654, o17x2655, o17x2656] q17x3f1_part_0017
    q17x3f1_part_0038 q17x3f1_part_0047 q17x3f1_part_0068)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0070 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0071 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0072 : Tree := (.leaf [o17x2762, o17x2456, o17x2763])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0073 : Tree := (.leaf [o17x2456,o17x2764,o17x2412])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0074 : Tree := (.leaf [o17x2456,o17x2626,o17x2643])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0075 : Tree := (.leaf [o17x2456,o17x2764,o17x2412,o17x2454])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0076 : Tree := (.split [o17x2757,
   o17x2758, o17x2759, o17x2693, o17x2601, o17x2697, o17x2694, o17x2429, o17x2760, o17x2761]
    q17x3f1_part_0072 q17x3f1_part_0073 q17x3f1_part_0074 q17x3f1_part_0075)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0077 : Tree := (.leaf [o17x2626,
   o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0078 : Tree := (.leaf [o17x2766])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0079 : Tree := (.leaf [o17x2626])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0080 : Tree := (.leaf [o17x2418])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0081 : Tree := (.split [o17x2456, o17x2412, o17x2765,
    o17x2436, o17x2701, o17x2696, o17x2729] q17x3f1_part_0077 q17x3f1_part_0078 q17x3f1_part_0079
    q17x3f1_part_0080)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0082 : Tree := (.leaf [o17x2725])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0083 : Tree := (.leaf [o17x2725])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0084 : Tree := (.leaf [o17x2725])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0085 : Tree := (.leaf [o17x2725])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0086 : Tree := (.split [o17x2456, o17x2626, o17x2765,
    o17x2758, o17x2718, o17x2731, o17x2697, o17x2694,
   o17x2696] q17x3f1_part_0082 q17x3f1_part_0083 q17x3f1_part_0084 q17x3f1_part_0085)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0087 : Tree := (.leaf [o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0088 : Tree := (.leaf [o17x2436,o17x2701])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0089 : Tree := (.leaf [o17x2436,o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0090 : Tree := (.leaf [o17x2436,o17x2758])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0091 : Tree := (.split
    [o17x2456,o17x2764,o17x2412,o17x2759,o17x2731,o17x2454,o17x2467] q17x3f1_part_0087
    q17x3f1_part_0088 q17x3f1_part_0089 q17x3f1_part_0090)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0092 : Tree := (.split [o17x2657, o17x2714, o17x2660,
    o17x2661, o17x2662, o17x2730, o17x2631, o17x2633,
   o17x2689, o17x2753, o17x2635, o17x2636, o17x2599, o17x2668, o17x2641, o17x2686, o17x2645,
   o17x2754, o17x2651, o17x2673, o17x2755, o17x2675, o17x2756, o17x2432] q17x3f1_part_0076
    q17x3f1_part_0081 q17x3f1_part_0086 q17x3f1_part_0091)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0093 : Tree := (.leaf [o17x2592, o17x2692,
   o17x2763, o17x2768])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0094 : Tree := (.leaf [o17x2592,o17x2692,o17x2595,o17x2768])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0095 : Tree := (.leaf
    [o17x2718,o17x2768,o17x2427,o17x2698,o17x2686,o17x2725])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0096 : Tree := (.leaf [o17x2692,o17x2691,o17x2769])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0097 : Tree := (.leaf
    [o17x2718,o17x2768,o17x2698,o17x2770,o17x2755])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0098 : Tree := (.split [o17x2456,o17x2627,o17x2695]
    q17x3f1_part_0094 q17x3f1_part_0095 q17x3f1_part_0096 q17x3f1_part_0097)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0099 : Tree := (.leaf
    [o17x2592,o17x2692,o17x2627,o17x2771,o17x2600,o17x2695])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0100 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0101 : Tree := (.leaf [o17x2456])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0102 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0103 : Tree := (.leaf [o17x2592])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0104 : Tree := (.split [o17x2763, o17x2757, o17x2772,
    o17x2768, o17x2633, o17x2753, o17x2773, o17x2641,
   o17x2698, o17x2770, o17x2769] q17x3f1_part_0100 q17x3f1_part_0101 q17x3f1_part_0102
    q17x3f1_part_0103)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0105 : Tree := (.split [o17x2657, o17x2626, o17x2660,
    o17x2661, o17x2662, o17x2631, o17x2693, o17x2689,
   o17x2635, o17x2599, o17x2601, o17x2668, o17x2690, o17x2697, o17x2694, o17x2605, o17x2643,
   o17x2608, o17x2645, o17x2651, o17x2767, o17x2673, o17x2622] q17x3f1_part_0093 q17x3f1_part_0098
    q17x3f1_part_0099 q17x3f1_part_0104)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0106 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0107 : Tree := (.leaf [o17x2657,
   o17x2762])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0108 : Tree := (.leaf [o17x2436])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0109 : Tree := (.leaf [o17x2657,o17x2778])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0110 : Tree := (.leaf [o17x2762])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0111 : Tree := (.split [o17x2595, o17x2661, o17x2777,
    o17x2731, o17x2636, o17x2429, o17x2673] q17x3f1_part_0107 q17x3f1_part_0108 q17x3f1_part_0109
    q17x3f1_part_0110)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0112 : Tree := (.leaf
    [o17x2657,o17x2762,o17x2763,o17x2595,o17x2631,o17x2645,o17x2673])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0113 : Tree := (.leaf [o17x2624])
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0114 : Tree := (.split [o17x2764, o17x2412, o17x2714,
    o17x2757, o17x2758, o17x2662, o17x2730, o17x2759,
   o17x2772, o17x2689, o17x2753, o17x2635, o17x2774, o17x2454, o17x2601, o17x2775, o17x2770,
   o17x2776] q17x3f1_part_0106 q17x3f1_part_0111 q17x3f1_part_0112 q17x3f1_part_0113)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0115 : Tree := (.split [o17x2593, o17x2658, o17x2735,
    o17x2717, o17x2630, o17x2632, o17x2682, o17x2663,
   o17x2634, o17x2664, o17x2736, o17x2737, o17x2738, o17x2667, o17x2739, o17x2740, o17x2741,
   o17x2742, o17x2743, o17x2744, o17x2724, o17x2745, o17x2746, o17x2611, o17x2671, o17x2747,
   o17x2672, o17x2748, o17x2749, o17x2750, o17x2619, o17x2751, o17x2752] q17x3f1_part_0071
    q17x3f1_part_0092 q17x3f1_part_0105 q17x3f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q17x3f1_part_0116 : Tree := (.split [] q17x3f1_part_0004 q17x3f1_part_0069
    q17x3f1_part_0070 q17x3f1_part_0115)

/-- Generated certificate tree. -/
noncomputable def q17x3f1 : Tree := q17x3f1_part_0116
theorem okq17x3f1 : (covered 17 dirs17 (1, 2, 4) (-1, 0, 0) (0, 1, 1) q17x3f1 |||
  (sunMask% [
      "2000000008z551/3z15/11800008001z1143/1z93/2z75/8z184/1z10/4z406/1z43/4z568/400",
      "002z26/1z85/8z183/"]))
  =
  (sunMask% [
      "3g3442/"])
  := by
  rw [← fastCovered_eq masks17_checked]
  decide +kernel

end Sun273568.Triples
