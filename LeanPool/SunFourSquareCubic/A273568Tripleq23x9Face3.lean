/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x9 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x9f3` for the tripleq23x9face3 case. -/
noncomputable def q23x9f3_part_0000 : Tree := (.leaf [o23x2522, o23x2827, o23x2805,
    o23x7249])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0001 : Tree := (.leaf [o23x2199,o23x2076,o23x7406])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0002 : Tree := (.leaf [o23x2522,o23x2827,o23x7249,o23x2653])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0003 : Tree := (.leaf
    [o23x2522,o23x2827,o23x7607,o23x7249,o23x2653])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0004 : Tree := (.split [o23x2070, o23x7234, o23x2200,
    o23x7278, o23x7219, o23x2803, o23x7235,
    o23x2422, o23x1982, o23x2136, o23x2137, o23x2634, o23x1945, o23x2858, o23x7248, o23x2307,
    o23x7269, o23x2807, o23x7606] q23x9f3_part_0000 q23x9f3_part_0001 q23x9f3_part_0002
    q23x9f3_part_0003)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0005 : Tree := (.leaf [o23x2803,
   o23x7328, o23x2422, o23x2858])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0006 : Tree := (.leaf [o23x2148,o23x2326])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0007 : Tree := (.leaf [o23x2240,o23x2803,o23x2778])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0008 : Tree := (.leaf
    [o23x2803,o23x2422,o23x1982,o23x2858,o23x7606])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0009 : Tree := (.split [o23x2199, o23x7311, o23x2076,
    o23x2070, o23x7234, o23x7314, o23x2821, o23x2200,
   o23x7278, o23x7235, o23x2634, o23x1945, o23x7268, o23x2807, o23x2270] q23x9f3_part_0005
    q23x9f3_part_0006 q23x9f3_part_0007 q23x9f3_part_0008)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0010 : Tree := (.leaf [o23x2522, o23x7219, o23x7235,
    o23x2137])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0011 : Tree := (.leaf [o23x2240,o23x2076,o23x7608,o23x7531])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0012 : Tree := (.leaf [o23x2522,o23x2240,o23x7531])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0013 : Tree := (.leaf [o23x2522,o23x2240,o23x7531])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0014 : Tree := (.split [o23x2199, o23x7311, o23x7234,
    o23x7314, o23x2821, o23x2200, o23x2803, o23x2634,
   o23x7607, o23x2653, o23x2807] q23x9f3_part_0010 q23x9f3_part_0011 q23x9f3_part_0012
    q23x9f3_part_0013)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0015 : Tree := (.leaf [o23x2070, o23x2200,
   o23x7219, o23x7529, o23x2137, o23x7269])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0016 : Tree := (.leaf
    [o23x2070,o23x2200,o23x7219,o23x7529,o23x2137,o23x7269])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0017 : Tree := (.leaf [o23x2200,o23x7529,o23x2137])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0018 : Tree := (.leaf [o23x2070,o23x7219,o23x7529,o23x2392])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0019 : Tree := (.split [o23x2522, o23x7311, o23x7402,
    o23x7234, o23x2803, o23x7235, o23x1982, o23x2827,
   o23x2634, o23x2167, o23x7607, o23x2805, o23x2653, o23x2807] q23x9f3_part_0015 q23x9f3_part_0016
    q23x9f3_part_0017 q23x9f3_part_0018)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0020 : Tree := (.split [o23x7215, o23x2349, o23x2712,
    o23x7176, o23x7604,
    o23x1971, o23x7209, o23x7218, o23x2267, o23x7241, o23x2350, o23x7260, o23x7415, o23x1975,
    o23x7412, o23x2013, o23x7398, o23x7605, o23x2030, o23x2000, o23x7396, o23x7407, o23x7592,
    o23x2016, o23x7183, o23x2019, o23x7222, o23x7309, o23x7403, o23x2586, o23x2235, o23x7197,
    o23x7308, o23x2040, o23x2100, o23x7202, o23x2850, o23x2161, o23x2762, o23x7410, o23x7203,
    o23x2347] q23x9f3_part_0004 q23x9f3_part_0009 q23x9f3_part_0014 q23x9f3_part_0019)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0021 : Tree := (.leaf [o23x7415,
   o23x2276, o23x7412, o23x2270])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0022 : Tree := (.leaf [o23x2141])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0023 : Tree := (.leaf [o23x2571,o23x7312,o23x7412])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0024 : Tree := (.leaf [o23x7415,o23x2276,o23x7412])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0025 : Tree := (.split [o23x2349, o23x2712, o23x2148,
    o23x1971, o23x7207,
   o23x2030, o23x7396, o23x7235, o23x7268, o23x7195, o23x7309, o23x2762] q23x9f3_part_0021
    q23x9f3_part_0022 q23x9f3_part_0023 q23x9f3_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0026 : Tree := (.leaf [o23x7222])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0027 : Tree := (.leaf [o23x2181,o23x7222])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0028 : Tree := (.leaf [o23x2181])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0029 : Tree := (.leaf [o23x7316,o23x7222])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0030 : Tree := (.split [o23x2141, o23x2229, o23x7312,
    o23x2148, o23x2282, o23x7226, o23x2080, o23x2030,
   o23x7330, o23x2778, o23x2021, o23x2335] q23x9f3_part_0026 q23x9f3_part_0027 q23x9f3_part_0028
    q23x9f3_part_0029)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0031 : Tree := (.leaf [o23x7605, o23x2335])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0032 : Tree := (.leaf [o23x2141,o23x2205,o23x7226,o23x2335])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0033 : Tree := (.leaf [o23x2141,o23x7611,o23x2205])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0034 : Tree := (.leaf [o23x2205,o23x7412,o23x7605])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0035 : Tree := (.split [o23x2571, o23x2181, o23x2229,
    o23x7312, o23x2148, o23x2282, o23x2080, o23x7316,
   o23x2649, o23x2021] q23x9f3_part_0031 q23x9f3_part_0032 q23x9f3_part_0033 q23x9f3_part_0034)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0036 : Tree := (.leaf [o23x2349, o23x2148, o23x7396,
    o23x7203])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0037 : Tree := (.leaf
    [o23x2349,o23x2571,o23x7312,o23x2148,o23x7396])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0038 : Tree := (.leaf [o23x2571,o23x2148,o23x7396])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0039 : Tree := (.leaf [o23x2349,o23x7531,o23x7396,o23x7203])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0040 : Tree := (.split [o23x7477, o23x2821, o23x2557,
    o23x7412, o23x7605, o23x7592, o23x2634, o23x2649,
   o23x7612, o23x7613, o23x7614, o23x2762] q23x9f3_part_0036 q23x9f3_part_0037 q23x9f3_part_0038
    q23x9f3_part_0039)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0041 : Tree := (.split [o23x7215, o23x2240, o23x2199,
    o23x7311, o23x2076, o23x7176, o23x2077, o23x7314,
   o23x2081, o23x7209, o23x2164, o23x7218, o23x2200, o23x2267, o23x7608, o23x7241, o23x7259,
   o23x7260, o23x7278, o23x7279, o23x2013, o23x7398, o23x7329, o23x7262, o23x2016, o23x7183,
   o23x2218, o23x2019, o23x2796, o23x7390, o23x7411, o23x2040, o23x7609, o23x7202, o23x7397,
   o23x7610, o23x2347, o23x2139] q23x9f3_part_0025 q23x9f3_part_0030 q23x9f3_part_0035
    q23x9f3_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0042 : Tree := (.leaf [o23x2349, o23x2076, o23x7176,
   o23x2016, o23x7607, o23x7203])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0043 : Tree := (.leaf [o23x2571,o23x2076])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0044 : Tree := (.leaf [o23x2571,o23x2526,o23x2889])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0045 : Tree := (.leaf [o23x7461,o23x2571,o23x7607])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0046 : Tree := (.split [o23x2522, o23x7215, o23x7477,
    o23x2200, o23x2572, o23x7412,
   o23x7454, o23x7329, o23x7605, o23x7531, o23x7592, o23x7183, o23x2019, o23x2643, o23x7619,
   o23x7390, o23x7620, o23x7202, o23x2798, o23x2762] q23x9f3_part_0042 q23x9f3_part_0043
    q23x9f3_part_0044 q23x9f3_part_0045)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0047 : Tree := (.leaf [o23x2076, o23x7312, o23x2282,
    o23x7605,
   o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0048 : Tree := (.leaf [o23x2076,o23x7312,o23x2282,o23x2528])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0049 : Tree := (.leaf
    [o23x2590,o23x7312,o23x2282,o23x2528,o23x7333,o23x2798])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0050 : Tree := (.leaf
    [o23x2522,o23x2528,o23x7531,o23x7619,o23x2798])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0051 : Tree := (.split [o23x7215, o23x2571, o23x7611,
    o23x2181, o23x2205, o23x2526, o23x2229, o23x2148,
   o23x2077, o23x7259, o23x7260, o23x7278, o23x7279, o23x7329, o23x2889, o23x2019, o23x7390,
   o23x7609, o23x7202, o23x7621, o23x7606] q23x9f3_part_0047 q23x9f3_part_0048 q23x9f3_part_0049
    q23x9f3_part_0050)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0052 : Tree := (.leaf [o23x2007, o23x7279, o23x2799,
   o23x7625])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0053 : Tree := (.leaf [o23x7215,o23x7312,o23x7279])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0054 : Tree := (.leaf [o23x2332,o23x7279,o23x2799,o23x2595])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0055 : Tree := (.leaf [o23x2332,o23x2762])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0056 : Tree := (.split [o23x2522, o23x2141, o23x7611,
    o23x2181, o23x2205, o23x2526, o23x2229, o23x2547,
   o23x2528, o23x7329, o23x2219, o23x7531, o23x2822, o23x2050, o23x2796, o23x2800, o23x7390,
   o23x7622, o23x7623, o23x2798, o23x7624, o23x2407] q23x9f3_part_0052 q23x9f3_part_0053
    q23x9f3_part_0054 q23x9f3_part_0055)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0057 : Tree := (.leaf [o23x2007, o23x7402,
   o23x7605, o23x2019, o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0058 : Tree := (.leaf
    [o23x2007,o23x2181,o23x2019,o23x2050,o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0059 : Tree := (.leaf [o23x2141,o23x2007,o23x7402])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0060 : Tree := (.leaf [o23x2141,o23x7402,o23x7623])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0061 : Tree := (.split [o23x7461, o23x7423, o23x2571,
    o23x7477, o23x7611, o23x2478, o23x7626, o23x7454,
   o23x2803, o23x2219, o23x7531, o23x7592, o23x2822, o23x7627, o23x2643, o23x7619, o23x7628,
   o23x7607, o23x2797, o23x7629, o23x2798, o23x2762, o23x7624] q23x9f3_part_0057 q23x9f3_part_0058
    q23x9f3_part_0059 q23x9f3_part_0060)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0062 : Tree := (.split [o23x2240, o23x2199, o23x7311,
    o23x7314, o23x2821, o23x2081, o23x2557, o23x7209,
   o23x2164, o23x7218, o23x7277, o23x7608, o23x2013, o23x7529, o23x7530, o23x7262, o23x2781,
   o23x2322, o23x7316, o23x2634, o23x2649, o23x7615, o23x2783, o23x2787, o23x7612, o23x2653,
   o23x7616, o23x2789, o23x2808, o23x7411, o23x7617, o23x2791, o23x7618, o23x2347, o23x7539,
   o23x2794, o23x7541] q23x9f3_part_0046 q23x9f3_part_0051 q23x9f3_part_0056 q23x9f3_part_0061)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0063 : Tree := (.leaf [o23x1964,
   o23x2019, o23x2167, o23x2392])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0064 : Tree := (.leaf [o23x7215,o23x2240,o23x7234])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0065 : Tree := (.leaf [o23x2240,o23x2821,o23x7531,o23x2019])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0066 : Tree := (.leaf [o23x7234,o23x2416,o23x7531,o23x2392])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0067 : Tree := (.split [o23x7461, o23x7257, o23x7176,
    o23x7255, o23x2070, o23x7402, o23x7241, o23x2013,
   o23x2422, o23x2016, o23x1982, o23x7393, o23x7634, o23x7202, o23x7203] q23x9f3_part_0063
    q23x9f3_part_0064 q23x9f3_part_0065 q23x9f3_part_0066)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0068 : Tree := (.leaf [o23x7215, o23x7402, o23x2200])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0069 : Tree := (.leaf [o23x7215,o23x2199])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0070 : Tree := (.leaf [o23x7461,o23x7402])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0071 : Tree := (.leaf [o23x7461,o23x7402,o23x1982])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0072 : Tree := (.split [o23x2240, o23x2007, o23x7176,
    o23x2821, o23x7218, o23x2350, o23x7260, o23x7605,
   o23x7531, o23x2016, o23x7393, o23x2019, o23x2050, o23x2100, o23x7202, o23x7618, o23x7203,
   o23x2347] q23x9f3_part_0068 q23x9f3_part_0069 q23x9f3_part_0070 q23x9f3_part_0071)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0073 : Tree := (.leaf [o23x7176, o23x7260, o23x7393,
    o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0074 : Tree := (.leaf [o23x7260,o23x7393,o23x2789,o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0075 : Tree := (.leaf
    [o23x7611,o23x2478,o23x7627,o23x2608,o23x7462])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0076 : Tree := (.leaf
    [o23x2478,o23x7627,o23x2608,o23x7468,o23x7462])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0077 : Tree := (.split [o23x7461, o23x2240, o23x2205,
    o23x2070, o23x7402, o23x7422, o23x7531, o23x7635,
   o23x7636, o23x2464, o23x2808, o23x7637, o23x7618, o23x2840, o23x2347, o23x7624] q23x9f3_part_0073
    q23x9f3_part_0074 q23x9f3_part_0075 q23x9f3_part_0076)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0078 : Tree := (.leaf [o23x7611, o23x7176, o23x7260,
   o23x2016, o23x1982])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0079 : Tree := (.leaf
    [o23x7176,o23x7260,o23x2016,o23x1982,o23x7202])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0080 : Tree := (.leaf
    [o23x2608,o23x2840,o23x2405,o23x2473,o23x7462])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0081 : Tree := (.leaf
    [o23x7469,o23x7565,o23x1982,o23x7559,o23x7638,o23x2405])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0082 : Tree := (.split [o23x7461, o23x2240, o23x2070,
    o23x7402, o23x2416, o23x7422, o23x7531, o23x7393,
   o23x7635, o23x7636, o23x2464, o23x7637, o23x7468] q23x9f3_part_0078 q23x9f3_part_0079
    q23x9f3_part_0080 q23x9f3_part_0081)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0083 : Tree := (.split [o23x2522, o23x2349, o23x2712,
    o23x7311, o23x7604, o23x7630, o23x1971, o23x7314,
   o23x2557, o23x7209, o23x2164, o23x2267, o23x7412, o23x7398, o23x7529, o23x7454, o23x2803,
   o23x7592, o23x7183, o23x2822, o23x2425, o23x2781, o23x2634, o23x2643, o23x7631, o23x7628,
   o23x7607, o23x2805, o23x1993, o23x7632, o23x7620, o23x2653, o23x7403, o23x7616, o23x2797,
   o23x7629, o23x2235, o23x7308, o23x2807, o23x7633, o23x7623, o23x2850, o23x2798, o23x2762]
    q23x9f3_part_0067 q23x9f3_part_0072 q23x9f3_part_0077 q23x9f3_part_0082)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0084 : Tree := (.split [o23x7256, o23x7214, o23x2174,
    o23x7230, o23x7225, o23x7594, o23x2055,
    o23x2765, o23x7595, o23x2143, o23x2298, o23x7307, o23x7280, o23x2809, o23x7399, o23x7532,
    o23x7596, o23x7597, o23x7413, o23x7598, o23x7404, o23x7240, o23x7405, o23x7599, o23x2220,
    o23x7401, o23x7408, o23x2770, o23x7250, o23x2771, o23x2518, o23x7229, o23x7271, o23x2338,
    o23x2339, o23x7600, o23x7272, o23x2866, o23x7601, o23x7331, o23x2667, o23x7602, o23x2775,
    o23x2107, o23x2354, o23x7603] q23x9f3_part_0020 q23x9f3_part_0041 q23x9f3_part_0062
    q23x9f3_part_0083)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0085 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0086 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0087 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0088 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0089 : Tree := (.split [o23x7176,
   o23x2657, o23x7263, o23x2054, o23x7330] q23x9f3_part_0085 q23x9f3_part_0086 q23x9f3_part_0087
    q23x9f3_part_0088)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0090 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0091 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0093 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0094 : Tree := (.split
    [o23x1924,o23x2205,o23x2162,o23x7263,o23x2054] q23x9f3_part_0090 q23x9f3_part_0091
    q23x9f3_part_0092 q23x9f3_part_0093)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0095 : Tree := (.leaf [o23x2657])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0096 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0097 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0098 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0099 : Tree := (.split
    [o23x2205,o23x2162,o23x7291,o23x7263,o23x2649] q23x9f3_part_0095 q23x9f3_part_0096
    q23x9f3_part_0097 q23x9f3_part_0098)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0100 : Tree := (.leaf [o23x7263])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0101 : Tree := (.leaf [o23x2162,o23x7263])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0102 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0103 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0104 : Tree := (.split [o23x2205,o23x2657,o23x7413,o23x7598]
    q23x9f3_part_0100 q23x9f3_part_0101 q23x9f3_part_0102 q23x9f3_part_0103)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0105 : Tree := (.split [o23x2141,
   o23x7215, o23x7256, o23x7214, o23x2076, o23x7312, o23x2077, o23x2282, o23x7594, o23x7226,
   o23x2242, o23x2080, o23x7258, o23x2143, o23x7218, o23x7277, o23x7259, o23x7260, o23x7278,
   o23x2528, o23x7299, o23x7261, o23x2030, o23x7300, o23x7333, o23x7303, o23x2019, o23x2090,
   o23x2595, o23x2768, o23x2808, o23x2098, o23x7397, o23x2335, o23x2225] q23x9f3_part_0089
    q23x9f3_part_0094 q23x9f3_part_0099 q23x9f3_part_0104)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0106 : Tree := (.leaf [o23x7175, o23x1924])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0107 : Tree := (.leaf [o23x7175,o23x2143])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0108 : Tree := (.leaf [o23x7641])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0109 : Tree := (.leaf [o23x2143])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0110 : Tree := (.split [o23x2829, o23x2076, o23x7264,
    o23x2768,
   o23x2808] q23x9f3_part_0106 q23x9f3_part_0107 q23x9f3_part_0108 q23x9f3_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0112 : Tree := (.leaf [o23x7322])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0113 : Tree := (.leaf [o23x7322])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0114 : Tree := (.leaf [o23x7322])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0115 : Tree := (.split [o23x2201,o23x2076,o23x7323]
    q23x9f3_part_0111 q23x9f3_part_0112 q23x9f3_part_0113 q23x9f3_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0116 : Tree := (.leaf [o23x2201,o23x2526,o23x7322])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0117 : Tree := (.leaf [o23x2829,o23x2076])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0118 : Tree := (.leaf [o23x2201,o23x2076])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0119 : Tree := (.leaf [o23x2590])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0120 : Tree := (.leaf [o23x2076,o23x2649])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0121 : Tree := (.split [o23x2526,o23x7641,o23x2768,o23x2808]
    q23x9f3_part_0117 q23x9f3_part_0118 q23x9f3_part_0119 q23x9f3_part_0120)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0122 : Tree := (.split [o23x2141, o23x7215, o23x7256,
    o23x2205, o23x7312, o23x2077, o23x2282, o23x2031,
   o23x7226, o23x2242, o23x2080, o23x7258, o23x2183, o23x7314, o23x2162, o23x2947, o23x7277,
   o23x7291, o23x7259, o23x2528, o23x1975, o23x7219, o23x7261, o23x2030, o23x7300, o23x2086,
   o23x7333, o23x7263, o23x2019, o23x2090, o23x2595, o23x1950, o23x7319, o23x2098, o23x2105,
   o23x7274, o23x2335, o23x2225, o23x2112] q23x9f3_part_0110 q23x9f3_part_0115 q23x9f3_part_0116
    q23x9f3_part_0121)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0123 : Tree := (.leaf [o23x7256, o23x2031])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0124 : Tree := (.leaf [o23x7256,o23x2076])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0125 : Tree := (.leaf [o23x2242,o23x7300,o23x7303])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0126 : Tree := (.leaf [o23x2525,o23x2242,o23x7300,o23x7303])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0127 : Tree := (.leaf [o23x2525,o23x7643])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0128 : Tree := (.leaf [o23x2525,o23x7303,o23x7644])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0129 : Tree := (.split [o23x2076,o23x7226,o23x2555]
    q23x9f3_part_0125 q23x9f3_part_0126 q23x9f3_part_0127 q23x9f3_part_0128)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0130 : Tree := (.leaf
    [o23x2547,o23x7594,o23x7226,o23x2242,o23x2649])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0131 : Tree := (.leaf [o23x7226,o23x2242])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0132 : Tree := (.leaf [o23x2547,o23x7594,o23x7226])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0133 : Tree := (.leaf [o23x2547,o23x7594,o23x2649])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0134 : Tree := (.split [o23x7300,o23x7303,o23x2555]
    q23x9f3_part_0130 q23x9f3_part_0131 q23x9f3_part_0132 q23x9f3_part_0133)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0135 : Tree := (.split [o23x2201, o23x2141, o23x7215,
    o23x2590, o23x7304, o23x2205, o23x2526, o23x7312,
   o23x2077, o23x2282, o23x2080, o23x7258, o23x7314, o23x2081, o23x7291, o23x7261, o23x7322,
   o23x7263, o23x7340, o23x2118, o23x2595, o23x2796, o23x7318, o23x7642, o23x2279, o23x2225]
    q23x9f3_part_0123 q23x9f3_part_0124 q23x9f3_part_0129 q23x9f3_part_0134)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0136 : Tree := (.leaf [o23x2076, o23x7260, o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0137 : Tree := (.leaf [o23x2031,o23x2162,o23x7260,o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0138 : Tree := (.leaf [o23x2590,o23x2162,o23x2098,o23x7397])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0139 : Tree := (.leaf [o23x2590,o23x7529])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0140 : Tree := (.split [o23x2141, o23x7215, o23x2077,
    o23x2282, o23x2143, o23x7259, o23x7278,
   o23x7600, o23x7610, o23x2775, o23x2225] q23x9f3_part_0136 q23x9f3_part_0137 q23x9f3_part_0138
    q23x9f3_part_0139)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0141 : Tree := (.leaf [o23x7226])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0142 : Tree := (.leaf [o23x7226])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0143 : Tree := (.leaf [o23x7226])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0144 : Tree := (.leaf [o23x2247])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0145 : Tree := (.split [o23x2141, o23x7215, o23x2590,
    o23x2077, o23x2282, o23x2242, o23x2162, o23x7259,
   o23x7219, o23x2225] q23x9f3_part_0141 q23x9f3_part_0142 q23x9f3_part_0143 q23x9f3_part_0144)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0146 : Tree := (.leaf [o23x2279, o23x2225])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0147 : Tree := (.leaf [o23x2201,o23x2242,o23x2225])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0148 : Tree := (.leaf [o23x2201,o23x2279,o23x2225])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0149 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0150 : Tree := (.split [o23x2141, o23x7215, o23x2590,
    o23x2282, o23x2547, o23x2162, o23x7219, o23x2251] q23x9f3_part_0146 q23x9f3_part_0147
    q23x9f3_part_0148 q23x9f3_part_0149)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0151 : Tree := (.leaf [o23x7215, o23x2765, o23x7278,
    o23x7529, o23x2775, o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0152 : Tree := (.leaf [o23x7215,o23x7648,o23x2775,o23x2225])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0153 : Tree := (.leaf [o23x7257,o23x7648,o23x7383])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0154 : Tree := (.leaf [o23x7461,o23x7423,o23x2765,o23x7529])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0155 : Tree := (.split [o23x2141, o23x2590, o23x7230,
    o23x2282, o23x2547, o23x2162, o23x2298, o23x7596,
   o23x2822, o23x7647] q23x9f3_part_0151 q23x9f3_part_0152 q23x9f3_part_0153 q23x9f3_part_0154)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0156 : Tree := (.split [o23x7256, o23x7214, o23x7611,
    o23x2205, o23x2526, o23x7312, o23x7594, o23x2557,
   o23x7277, o23x7608, o23x2657, o23x2528, o23x2012, o23x7530, o23x7300, o23x2889, o23x7532,
   o23x7645, o23x2263, o23x7333, o23x7303, o23x7404, o23x2019, o23x2649, o23x2050, o23x2675,
   o23x2595, o23x2796, o23x7390, o23x2768, o23x2789, o23x7646, o23x2808, o23x2945, o23x7601,
   o23x7624] q23x9f3_part_0140 q23x9f3_part_0145 q23x9f3_part_0150 q23x9f3_part_0155)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0157 : Tree := (.split [o23x2240, o23x2199, o23x2571,
    o23x7311, o23x2181, o23x2229, o23x2148, o23x2164,
   o23x2200, o23x7279, o23x2013, o23x2809, o23x7329, o23x2207, o23x7262, o23x7335, o23x7639,
   o23x2184, o23x2322, o23x7316, o23x2177, o23x7640, o23x7265, o23x7268, o23x2787, o23x2810,
   o23x7408, o23x2812, o23x7343, o23x2770, o23x2025, o23x7411, o23x2173, o23x7609, o23x2193,
   o23x2930, o23x7623, o23x7301, o23x7334, o23x2941, o23x7321, o23x2814] q23x9f3_part_0105
    q23x9f3_part_0122 q23x9f3_part_0135 q23x9f3_part_0156)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0158 : Tree := (.leaf [o23x7312, o23x7279, o23x7529,
   o23x2263, o23x2050, o23x2608, o23x2798])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0159 : Tree := (.leaf
    [o23x7257,o23x7312,o23x2282,o23x7279,o23x7513,o23x2050,o23x7383])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0160 : Tree := (.leaf
    [o23x7469,o23x2829,o23x7312,o23x2263,o23x7513,o23x7383,o23x7607])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0161 : Tree := (.leaf
    [o23x2332,o23x7482,o23x7529,o23x7513,o23x2542,o23x2608,o23x2798,o23x7540])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0162 : Tree := (.split [o23x7461, o23x7423, o23x7225,
    o23x7595, o23x2163, o23x2904,
   o23x7596, o23x7636, o23x7408, o23x2025, o23x7331] q23x9f3_part_0158 q23x9f3_part_0159
    q23x9f3_part_0160 q23x9f3_part_0161)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0163 : Tree := (.leaf [o23x7469, o23x7461, o23x7214,
    o23x2180])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0164 : Tree := (.leaf
    [o23x2201,o23x2180,o23x7482,o23x2279,o23x2225])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0165 : Tree := (.leaf [o23x7469,o23x2201,o23x2180,o23x2086])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0166 : Tree := (.leaf
    [o23x7461,o23x2201,o23x7482,o23x7313,o23x7513])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0167 : Tree := (.split [o23x2199, o23x7257, o23x2181,
    o23x7312, o23x2282, o23x7314, o23x7279, o23x7333,
   o23x2649, o23x7383, o23x7408, o23x7655, o23x2025, o23x2544, o23x7656, o23x7657, o23x2555]
    q23x9f3_part_0163 q23x9f3_part_0164 q23x9f3_part_0165 q23x9f3_part_0166)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0168 : Tree := (.leaf [o23x7461, o23x7257, o23x2181])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0169 : Tree := (.leaf
    [o23x7257,o23x2525,o23x2181,o23x2086,o23x7475,o23x7385,o23x7658,o23x7268])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0170 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0171 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0172 : Tree := (.split [o23x7469, o23x2201, o23x7482,
    o23x7313, o23x7513, o23x7607, o23x7656, o23x2555,
   o23x2896, o23x7540] q23x9f3_part_0168 q23x9f3_part_0169 q23x9f3_part_0170 q23x9f3_part_0171)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0173 : Tree := (.leaf [o23x2332, o23x7462])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0174 : Tree := (.leaf [o23x7281,o23x7596])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0175 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0176 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0177 : Tree := (.split [o23x7469, o23x7461, o23x7423,
    o23x2829, o23x7513, o23x7607, o23x7636, o23x7540,
   o23x7603] q23x9f3_part_0173 q23x9f3_part_0174 q23x9f3_part_0175 q23x9f3_part_0176)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0178 : Tree := (.split [o23x2240, o23x7611, o23x2205,
    o23x2229, o23x2547,
   o23x7594, o23x2081, o23x7652, o23x2557, o23x7298, o23x7292, o23x7422, o23x7653, o23x7531,
   o23x7262, o23x2231, o23x7639, o23x2322, o23x2827, o23x7640, o23x7265, o23x7285, o23x2800,
   o23x7401, o23x2812, o23x7622, o23x7654, o23x7623, o23x7334, o23x2828, o23x2169, o23x7606,
   o23x2407, o23x2226] q23x9f3_part_0162 q23x9f3_part_0167 q23x9f3_part_0172 q23x9f3_part_0177)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0179 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0180 : Tree := (.leaf [o23x2525,o23x7340])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0181 : Tree := (.leaf [o23x2525])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0182 : Tree := (.leaf [o23x2525])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0183 : Tree := (.split [o23x2180,
   o23x7257, o23x2547, o23x7594, o23x7292, o23x7279, o23x7262, o23x7268, o23x7656, o23x2225]
    q23x9f3_part_0179 q23x9f3_part_0180 q23x9f3_part_0181 q23x9f3_part_0182)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0184 : Tree := (.leaf [o23x2547,
   o23x7656])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0185 : Tree := (.leaf [o23x2480,o23x7643])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0186 : Tree := (.leaf [o23x2547,o23x2480])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0187 : Tree := (.leaf [o23x2547,o23x2480])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0188 : Tree := (.split [o23x7257, o23x2525, o23x2076,
    o23x2476, o23x7414, o23x7262, o23x2936] q23x9f3_part_0184 q23x9f3_part_0185 q23x9f3_part_0186
    q23x9f3_part_0187)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0189 : Tree := (.leaf [o23x7594,
   o23x7262, o23x7268])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0190 : Tree := (.leaf [o23x7257,o23x7268])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0191 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0192 : Tree := (.leaf [o23x7594])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0193 : Tree := (.split [o23x7387, o23x2525, o23x2076,
    o23x2547, o23x2480, o23x2936, o23x7416] q23x9f3_part_0189 q23x9f3_part_0190 q23x9f3_part_0191
    q23x9f3_part_0192)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0194 : Tree := (.leaf [o23x7292, o23x7262,
   o23x7268])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0195 : Tree := (.leaf [o23x7262,o23x7268])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0196 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0197 : Tree := (.leaf [o23x7513])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0198 : Tree := (.split [o23x7469, o23x2525, o23x2547,
    o23x7594, o23x2476, o23x2480] q23x9f3_part_0194 q23x9f3_part_0195 q23x9f3_part_0196
    q23x9f3_part_0197)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0199 : Tree := (.split [o23x2201, o23x2240, o23x2199,
    o23x7304, o23x2181, o23x2205, o23x2229, o23x2148,
   o23x7604, o23x7482, o23x2081, o23x2582, o23x7291, o23x7298, o23x7231, o23x2115, o23x7261,
   o23x2086, o23x7494, o23x2904, o23x2263, o23x7639, o23x7475, o23x7322, o23x7263, o23x7385,
   o23x7395, o23x2118, o23x7658, o23x7383, o23x7285, o23x2812, o23x2555] q23x9f3_part_0183
    q23x9f3_part_0188 q23x9f3_part_0193 q23x9f3_part_0198)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0200 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0201 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0202 : Tree := (.split [o23x2141, o23x2590, o23x2174,
    o23x2526, o23x2621, o23x7648, o23x2183, o23x2821,
   o23x2162, o23x2216, o23x2440, o23x2143, o23x2947, o23x7608, o23x2528, o23x7307, o23x2599,
   o23x7329, o23x2219, o23x7530, o23x2481, o23x7335, o23x2184, o23x2822, o23x2564, o23x2177,
   o23x7404, o23x7649, o23x7484, o23x2899, o23x2595, o23x2796, o23x7647, o23x7642, o23x2573,
   o23x7650, o23x2826, o23x7485, o23x2808, o23x7651, o23x2514, o23x2667, o23x2158, o23x2671,
   o23x7624, o23x2819, o23x7332] q23x9f3_part_0178 q23x9f3_part_0199 q23x9f3_part_0200
    q23x9f3_part_0201)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0203 : Tree := (.leaf [o23x7469, o23x2632, o23x1982,
    o23x7404])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0204 : Tree := (.leaf
    [o23x2267,o23x7183,o23x2904,o23x7601,o23x7623,o23x2347])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0205 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0206 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0207 : Tree := (.split [o23x2240, o23x7314, o23x2143,
    o23x2350, o23x2478, o23x7559,
   o23x7599, o23x7628, o23x7403, o23x7468, o23x7331, o23x2850, o23x2405, o23x2354] q23x9f3_part_0203
    q23x9f3_part_0204 q23x9f3_part_0205 q23x9f3_part_0206)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0208 : Tree := (.leaf [o23x2267,o23x2219,o23x7623])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0209 : Tree := (.leaf [o23x2267,o23x2219])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0210 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0211 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0212 : Tree := (.split
    [o23x2141,o23x2240,o23x2547,o23x2143,o23x7331] q23x9f3_part_0208 q23x9f3_part_0209
    q23x9f3_part_0210 q23x9f3_part_0211)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0213 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0214 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0215 : Tree := (.split [o23x7477, o23x7611, o23x2332,
    o23x2070, o23x7604, o23x7225, o23x7402, o23x2055, o23x2765,
   o23x7595, o23x2557, o23x7209, o23x7254, o23x2416, o23x7398, o23x7626, o23x2809, o23x7454,
   o23x7592, o23x7596, o23x7597, o23x7627, o23x2218, o23x2634, o23x2643, o23x2381, o23x7641,
   o23x2220, o23x7607, o23x7632, o23x7620, o23x2653, o23x7637, o23x2608, o23x2798, o23x2107,
   o23x7446, o23x7462] q23x9f3_part_0207 q23x9f3_part_0212 q23x9f3_part_0213 q23x9f3_part_0214)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0216 : Tree := (.leaf [o23x2267])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0217 : Tree := (.leaf [o23x7648,o23x2267])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0218 : Tree := (.leaf [o23x7648,o23x7329,o23x2595])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0219 : Tree := (.leaf [o23x7648,o23x7329,o23x2595])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0220 : Tree := (.split [o23x7477, o23x7225, o23x7402,
    o23x7454, o23x7597, o23x2781, o23x2218, o23x7607, o23x2608,
   o23x7331] q23x9f3_part_0216 q23x9f3_part_0217 q23x9f3_part_0218 q23x9f3_part_0219)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0221 : Tree := (.leaf [o23x2781,
   o23x2218, o23x7607, o23x7623, o23x7446, o23x7462, o23x7603, o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0222 : Tree := (.leaf
    [o23x2181,o23x2781,o23x2595,o23x7623,o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0223 : Tree := (.leaf
    [o23x7513,o23x2595,o23x7623,o23x7540,o23x7446,o23x7462,o23x2611,o23x7603,o23x2226])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0224 : Tree := (.leaf
    [o23x2781,o23x2218,o23x7607,o23x7446,o23x7462,o23x2611,o23x7603])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0225 : Tree := (.split [o23x2229, o23x7225, o23x7648,
    o23x7329, o23x7647, o23x2608, o23x7331] q23x9f3_part_0221 q23x9f3_part_0222 q23x9f3_part_0223
    q23x9f3_part_0224)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0226 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0227 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0228 : Tree := (.split [o23x2141, o23x2240, o23x7611,
    o23x2205, o23x2526, o23x2332, o23x2547, o23x7594,
   o23x2055, o23x7314, o23x2149, o23x2143, o23x2809, o23x2219, o23x2904, o23x7596, o23x2634,
   o23x7662, o23x2220, o23x7612, o23x2808, o23x2798, o23x7618, o23x2819, o23x7663] q23x9f3_part_0220
    q23x9f3_part_0225 q23x9f3_part_0226 q23x9f3_part_0227)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0229 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0230 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0231 : Tree := (.split [o23x7461, o23x7423, o23x2174,
    o23x2580, o23x7230, o23x7630, o23x2164, o23x7412,
   o23x7529, o23x7530, o23x7531, o23x2633, o23x2822, o23x2827, o23x7635, o23x7659, o23x7631,
   o23x7636, o23x7420, o23x7616, o23x2797, o23x7629, o23x7660, o23x7334, o23x7661, o23x2514,
   o23x2838, o23x2839, o23x2840, o23x7539, o23x2473, o23x2407, o23x7332, o23x7541] q23x9f3_part_0215
    q23x9f3_part_0228 q23x9f3_part_0229 q23x9f3_part_0230)
/-- Generated certificate helper. -/
noncomputable def q23x9f3_part_0232 : Tree := (.split [] q23x9f3_part_0084 q23x9f3_part_0157
    q23x9f3_part_0202 q23x9f3_part_0231)

/-- Generated certificate tree. -/
noncomputable def q23x9f3 : Tree := q23x9f3_part_0232
theorem okq23x9f3 : (covered 23 dirs23 (4, 1, 2) (0, -1, 0) (1, 0, 1) q23x9f3 |||
  (sunMask% [
      "8z346/1z42/1z133/8z96/8z208/8z30/8z592/4004z83/11z21/2z13/21z46/4z98/1z106/442",
      "210000004z42/44z13/440210000004z42/84z13/4422900014a408z86/302z11/c28000000500",
      "14z13/8z122/2z39/1402084z10/80500000042z16/5000008z20/2200004z45/2z93/2z61/208",
      "4001z16/42z16/1z16/81c108000000e084z24/6086084108z10/4z88/2018z10/8020000000c0",
      "0006002z13/1z62/2000001084z111/cc2z12/4c27100018c44z23/44z151/18z27/2z106/8018",
      "003z24/2z151/2z10/4z86/1z340/210042z16/180000002z73/1z11/20000000054z11/80001z",
      "11/14z26/4z395/8z910/808z26/1z207/a8z26/2z12/1z205/2108z45/2000000004z106/8400",
      "08003308000000004c221000108400"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
