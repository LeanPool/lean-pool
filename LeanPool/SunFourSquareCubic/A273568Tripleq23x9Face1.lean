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


/-- Subdivision tree `q23x9f1` for the tripleq23x9face1 case. -/
noncomputable def q23x9f1_part_0000 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0001 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0002 : Tree := (.leaf [o23x7372,o23x2491])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0003 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0004 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0005 : Tree := (.split
    [o23x7461,o23x2433,o23x2502,o23x7462,o23x2460] q23x9f1_part_0001 q23x9f1_part_0002
    q23x9f1_part_0003 q23x9f1_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0006 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0007 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0008 : Tree := (.leaf [o23x2922,o23x7350])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0009 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0010 : Tree := (.split
    [o23x7206,o23x2462,o23x7372,o23x2491,o23x2502,o23x7462,o23x2460] q23x9f1_part_0006
    q23x9f1_part_0007 q23x9f1_part_0008 q23x9f1_part_0009)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0011 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0012 : Tree := (.split [o23x1997, o23x2410, o23x2411,
    o23x2412, o23x7449, o23x2414, o23x7450,
    o23x7451, o23x2416, o23x2417, o23x7365, o23x2548, o23x7452, o23x2420, o23x2558, o23x7453,
    o23x2733, o23x7454, o23x2268, o23x7455, o23x7456, o23x7457, o23x2060, o23x2425, o23x2426,
    o23x2606, o23x7458, o23x2869, o23x7459, o23x2432] q23x9f1_part_0000 q23x9f1_part_0005
    q23x9f1_part_0010 q23x9f1_part_0011)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0013 : Tree := (.leaf [o23x7469, o23x2491])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0014 : Tree := (.leaf [o23x7469,o23x7470])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0015 : Tree := (.leaf [o23x2491,o23x7471])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0016 : Tree := (.leaf [o23x7469])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0017 : Tree := (.split [o23x2410, o23x2412, o23x2280,
    o23x2416, o23x7365, o23x2733, o23x2633, o23x2425, o23x2611] q23x9f1_part_0013 q23x9f1_part_0014
    q23x9f1_part_0015 q23x9f1_part_0016)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0018 : Tree := (.leaf
    [o23x7469,o23x7470,o23x2280,o23x2475,o23x2476,o23x7472,o23x2611])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0019 : Tree := (.leaf [o23x7255, o23x2416, o23x2574,
    o23x7457])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0020 : Tree := (.leaf [o23x7470])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0021 : Tree := (.leaf [o23x2416,o23x2574,o23x2733])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0022 : Tree := (.leaf [o23x7469])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0023 : Tree := (.split [o23x2410, o23x7449, o23x2280,
    o23x7473, o23x7474, o23x7475, o23x7372, o23x7476,
   o23x2699, o23x2609, o23x2473] q23x9f1_part_0019 q23x9f1_part_0020 q23x9f1_part_0021
    q23x9f1_part_0022)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0024 : Tree := (.leaf [o23x7469,o23x7470,o23x7477])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0025 : Tree := (.split [o23x1997, o23x7461, o23x2411,
    o23x2438, o23x7463, o23x2414, o23x7450, o23x2440,
   o23x2441, o23x7464, o23x2548, o23x7453, o23x2268, o23x7465, o23x2447, o23x2448, o23x7466,
   o23x2452, o23x2606, o23x7467, o23x2728, o23x7468, o23x7462, o23x2460, o23x2663] q23x9f1_part_0017
    q23x9f1_part_0018 q23x9f1_part_0023 q23x9f1_part_0024)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0026 : Tree := (.leaf [o23x7350, o23x7206, o23x2416,
    o23x2422, o23x7456, o23x7457,
   o23x7224])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0027 : Tree := (.leaf [o23x7457])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0028 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0029 : Tree := (.leaf [o23x2717])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0030 : Tree := (.leaf [o23x7457])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0031 : Tree := (.split
    [o23x7206,o23x2416,o23x7464,o23x1976,o23x2507,o23x2452,o23x7471] q23x9f1_part_0027
    q23x9f1_part_0028 q23x9f1_part_0029 q23x9f1_part_0030)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0032 : Tree := (.leaf [o23x2422])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0033 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0034 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0035 : Tree := (.leaf [o23x2422])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0036 : Tree := (.split
    [o23x7350,o23x7242,o23x7464,o23x2510,o23x7456,o23x2717,o23x7224] q23x9f1_part_0032
    q23x9f1_part_0033 q23x9f1_part_0034 q23x9f1_part_0035)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0037 : Tree := (.leaf [o23x2412,o23x7206,o23x7471])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0038 : Tree := (.leaf [o23x2412,o23x7206,o23x7471])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0039 : Tree := (.leaf [o23x7350,o23x7206,o23x2422,o23x2452])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0040 : Tree := (.leaf [o23x2412,o23x2433])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0041 : Tree := (.split [o23x2416,o23x7464,o23x7457,o23x2425]
    q23x9f1_part_0037 q23x9f1_part_0038 q23x9f1_part_0039 q23x9f1_part_0040)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0042 : Tree := (.split [o23x1997, o23x7461, o23x2410,
    o23x2411, o23x7449, o23x2280, o23x7473, o23x7463,
   o23x2414, o23x7451, o23x2548, o23x7453, o23x2733, o23x2268, o23x2448, o23x7372, o23x7478,
   o23x2491, o23x7466, o23x7479, o23x2606, o23x7467, o23x2728, o23x2699, o23x7480, o23x2502,
   o23x7462, o23x2460] q23x9f1_part_0026 q23x9f1_part_0031 q23x9f1_part_0036 q23x9f1_part_0041)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0043 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0044 : Tree := (.split [o23x7423, o23x7424, o23x2360,
    o23x7425, o23x2366, o23x7426, o23x7427,
    o23x7428, o23x2375, o23x2376, o23x2550, o23x7429, o23x7430, o23x2379, o23x2381, o23x2382,
    o23x7431, o23x7432, o23x7433, o23x2386, o23x2387, o23x7434, o23x2388, o23x2389, o23x2391,
    o23x2392, o23x7435, o23x7436, o23x7437, o23x7438, o23x7439, o23x7440, o23x2875, o23x7441,
    o23x2401, o23x7442, o23x7443, o23x7444, o23x7445, o23x2405, o23x7446, o23x2407, o23x7447,
    o23x7448] q23x9f1_part_0012 q23x9f1_part_0025 q23x9f1_part_0042 q23x9f1_part_0043)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0045 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0046 : Tree := (.leaf [o23x7501, o23x2717])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0047 : Tree := (.leaf [o23x7501,o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0048 : Tree := (.leaf [o23x7501,o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0049 : Tree := (.leaf [o23x7437])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0050 : Tree := (.split [o23x7499, o23x7500,
   o23x7364, o23x2548, o23x7479, o23x7438] q23x9f1_part_0046 q23x9f1_part_0047 q23x9f1_part_0048
    q23x9f1_part_0049)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0051 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0052 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0053 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0054 : Tree := (.leaf [o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0055 : Tree := (.split [o23x7499, o23x7500, o23x2360,
    o23x2211, o23x7502, o23x2304, o23x7503, o23x7479,
   o23x7444] q23x9f1_part_0051 q23x9f1_part_0052 q23x9f1_part_0053 q23x9f1_part_0054)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0056 : Tree := (.leaf [o23x7364, o23x7438])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0057 : Tree := (.leaf [o23x2304,o23x2449,o23x7507,o23x7444])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0058 : Tree := (.leaf [o23x7364,o23x2304,o23x2042])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0059 : Tree := (.leaf [o23x7500,o23x2304])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0060 : Tree := (.split [o23x7499, o23x7501, o23x2360,
    o23x2211, o23x7502, o23x7504, o23x7505, o23x7506] q23x9f1_part_0056 q23x9f1_part_0057
    q23x9f1_part_0058 q23x9f1_part_0059)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0061 : Tree := (.leaf [o23x2060])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0062 : Tree := (.leaf [o23x7499,o23x2526])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0063 : Tree := (.leaf [o23x7499])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0064 : Tree := (.leaf [o23x2526,o23x2060])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0065 : Tree := (.split [o23x7500, o23x7364, o23x2360,
    o23x2366, o23x7479, o23x7437, o23x7438, o23x7444] q23x9f1_part_0061 q23x9f1_part_0062
    q23x9f1_part_0063 q23x9f1_part_0064)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0066 : Tree := (.split [o23x1997, o23x7489, o23x7350,
    o23x7242, o23x2415, o23x7427, o23x7490, o23x7491, o23x2510,
   o23x7452, o23x2613, o23x2733, o23x7492, o23x7455, o23x7370, o23x7493, o23x7494, o23x2375,
   o23x2376, o23x2735, o23x2448, o23x7475, o23x7372, o23x2905, o23x7495, o23x2523, o23x7496,
   o23x7497, o23x7498, o23x2490, o23x7443, o23x2732, o23x7362] q23x9f1_part_0050 q23x9f1_part_0055
    q23x9f1_part_0060 q23x9f1_part_0065)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0067 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0068 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0069 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0070 : Tree := (.leaf [o23x2201,o23x2566])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0071 : Tree := (.leaf [o23x7501])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0072 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0073 : Tree := (.split [o23x2624, o23x2625, o23x2181,
    o23x7502, o23x7492, o23x7379, o23x2563, o23x2911,
   o23x2680, o23x2626, o23x2699] q23x9f1_part_0069 q23x9f1_part_0070 q23x9f1_part_0071
    q23x9f1_part_0072)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0074 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0075 : Tree := (.split [o23x7387, o23x2590, o23x7508,
    o23x2526, o23x2211, o23x2621, o23x7509, o23x2415,
   o23x7510, o23x2304, o23x7490, o23x7511, o23x7455, o23x2735, o23x7512, o23x7513, o23x7475,
   o23x7514, o23x2631, o23x2627, o23x2912, o23x2913, o23x2535, o23x7515, o23x7516, o23x2832,
   o23x7517, o23x7479, o23x7384, o23x7518, o23x7392, o23x7519, o23x2458] q23x9f1_part_0067
    q23x9f1_part_0068 q23x9f1_part_0073 q23x9f1_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0076 : Tree := (.leaf [o23x2042, o23x7506])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0077 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0078 : Tree := (.leaf [o23x2042])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0079 : Tree := (.leaf [o23x2449])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0080 : Tree := (.split [o23x1997, o23x7427, o23x7452,
    o23x2733,
   o23x7494, o23x7495, o23x7326] q23x9f1_part_0076 q23x9f1_part_0077 q23x9f1_part_0078
    q23x9f1_part_0079)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0081 : Tree := (.leaf [o23x2556,o23x2733,o23x2296])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0082 : Tree := (.leaf [o23x7387,o23x2181,o23x2621,o23x2296])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0083 : Tree := (.leaf
    [o23x2556,o23x2163,o23x2293,o23x2153,o23x2296])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0084 : Tree := (.leaf [o23x7387,o23x2181])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0085 : Tree := (.split [o23x2590,o23x2526,o23x7511,o23x2628]
    q23x9f1_part_0081 q23x9f1_part_0082 q23x9f1_part_0083 q23x9f1_part_0084)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0086 : Tree := (.leaf [o23x1997,
   o23x7427, o23x7452, o23x7494, o23x7495])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0087 : Tree := (.leaf [o23x2526,o23x1981])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0088 : Tree := (.leaf [o23x7452,o23x1981])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0089 : Tree := (.leaf [o23x2526,o23x7452,o23x7494])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0090 : Tree := (.split [o23x2556, o23x2733, o23x7511,
    o23x7293, o23x2296, o23x7326, o23x7347] q23x9f1_part_0086 q23x9f1_part_0087 q23x9f1_part_0088
    q23x9f1_part_0089)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0091 : Tree := (.leaf [o23x1997,
   o23x2733, o23x7444])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0092 : Tree := (.leaf [o23x2590,o23x2628])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0093 : Tree := (.leaf [o23x2733,o23x2296,o23x7326])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0094 : Tree := (.leaf [o23x7461,o23x7500,o23x2733])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0095 : Tree := (.split [o23x2526, o23x7425, o23x2556,
    o23x7511, o23x7494, o23x7524, o23x2449] q23x9f1_part_0091 q23x9f1_part_0092 q23x9f1_part_0093
    q23x9f1_part_0094)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0096 : Tree := (.split [o23x2624, o23x2625, o23x7489,
    o23x7499, o23x7501, o23x7508, o23x7350, o23x2211,
   o23x7242, o23x2318, o23x7509, o23x2069, o23x2415, o23x7502, o23x2304, o23x7490, o23x2613,
   o23x7492, o23x7455, o23x7493, o23x7520, o23x7379, o23x7513, o23x7475, o23x2631, o23x2911,
   o23x7521, o23x2680, o23x7516, o23x2752, o23x2905, o23x7522, o23x7523, o23x2523, o23x2619,
   o23x7443, o23x2271, o23x2210, o23x2432] q23x9f1_part_0080 q23x9f1_part_0085 q23x9f1_part_0090
    q23x9f1_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0097 : Tree := (.leaf [o23x2510, o23x2733, o23x7479,
    o23x7438])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0098 : Tree := (.leaf [o23x7470,o23x2304])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0099 : Tree := (.leaf [o23x2304,o23x2733,o23x2531,o23x7392])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0100 : Tree := (.leaf [o23x7470,o23x7443])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0101 : Tree := (.split [o23x1997, o23x7423, o23x7427,
    o23x7490, o23x7465,
   o23x7437] q23x9f1_part_0097 q23x9f1_part_0098 q23x9f1_part_0099 q23x9f1_part_0100)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0102 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0103 : Tree := (.leaf [o23x1997, o23x7502])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0104 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0105 : Tree := (.leaf [o23x2624,o23x2625,o23x7470])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0106 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0107 : Tree := (.split [o23x7499, o23x7508, o23x2211,
    o23x7425, o23x7527, o23x7427, o23x7510, o23x2304,
   o23x7490, o23x7455, o23x2631, o23x2680, o23x2832, o23x7528, o23x7503, o23x7392] q23x9f1_part_0103
    q23x9f1_part_0104 q23x9f1_part_0105 q23x9f1_part_0106)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0108 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0109 : Tree := (.split [o23x7461, o23x2411, o23x7489,
    o23x7500, o23x2526, o23x2360, o23x7509, o23x2556,
   o23x7426, o23x2441, o23x7492, o23x2268, o23x2374, o23x7493, o23x7520, o23x2375, o23x2376,
   o23x2448, o23x7513, o23x7475, o23x2627, o23x7521, o23x7516, o23x7525, o23x7526, o23x2452,
   o23x2732, o23x7444, o23x2473] q23x9f1_part_0101 q23x9f1_part_0102 q23x9f1_part_0107
    q23x9f1_part_0108)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0110 : Tree := (.split [o23x2410, o23x7481, o23x2280,
    o23x2525, o23x2600, o23x7482, o23x7463, o23x2414,
   o23x7464, o23x2369, o23x2574, o23x7483, o23x2480, o23x7453, o23x2463, o23x2445, o23x2447,
   o23x2602, o23x7429, o23x7484, o23x7430, o23x2568, o23x2604, o23x7466, o23x2391, o23x2485,
   o23x2486, o23x7485, o23x2542, o23x7471, o23x2606, o23x2454, o23x7486, o23x7467, o23x7476,
   o23x2608, o23x7442, o23x2609, o23x7487, o23x2610, o23x7488, o23x7462, o23x2611] q23x9f1_part_0066
    q23x9f1_part_0075 q23x9f1_part_0096 q23x9f1_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0111 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0112 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0113 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0114 : Tree := (.leaf [o23x7460])
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0115 : Tree := (.split [o23x7469, o23x7423, o23x2411,
    o23x2597, o23x2476, o23x2433, o23x2548, o23x2562,
   o23x7452, o23x7412, o23x2601, o23x7529, o23x2632, o23x7530, o23x7531, o23x2633, o23x7532,
   o23x7413, o23x2816, o23x2532, o23x2862, o23x7533, o23x2760, o23x2634, o23x7534, o23x7535,
   o23x7525, o23x2382, o23x7536, o23x2386, o23x7537, o23x2636, o23x2513, o23x7538, o23x2470,
   o23x2846, o23x2840, o23x7445, o23x7539, o23x2471, o23x7540, o23x2432, o23x2515, o23x7541]
    q23x9f1_part_0111 q23x9f1_part_0112 q23x9f1_part_0113 q23x9f1_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x9f1_part_0116 : Tree := (.split [] q23x9f1_part_0044 q23x9f1_part_0045
    q23x9f1_part_0110 q23x9f1_part_0115)

/-- Generated certificate tree. -/
noncomputable def q23x9f1 : Tree := q23x9f1_part_0116
theorem okq23x9f1 : (covered 23 dirs23 (4, 1, 2) (-1, 0, 0) (0, 1, 1) q23x9f1 |||
  (sunMask% [
      "14z27/1z1271/4z675/244z35/44888000010000004z1266/4008z28/8z489/1z654/2z24/2z98",
      "/2z18/810001z16/8z27/2z29/4z105/102z13/1z179/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
