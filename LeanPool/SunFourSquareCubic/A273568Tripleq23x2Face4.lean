/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568TripleMoves23
public import LeanPool.SunFourSquareCubic.A273568TripleMasks23
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Tripleq23x2 -/

@[expose] public section

namespace Sun273568.Triples
open Sun273568.Field


/-- Subdivision tree `q23x2f4` for the tripleq23x2face4 case. -/
noncomputable def q23x2f4_part_0000 : Tree := (.leaf [o23x1998, o23x2409])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0001 : Tree := (.leaf [o23x2409])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0002 : Tree := (.leaf [o23x2008,o23x2620])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0003 : Tree := (.leaf [o23x2409])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0004 : Tree := (.leaf [o23x2409,o23x2008])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0005 : Tree := (.split [o23x2070,o23x1969,o23x1975]
    q23x2f4_part_0001 q23x2f4_part_0002 q23x2f4_part_0003 q23x2f4_part_0004)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0006 : Tree := (.leaf [o23x1998,o23x2409])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0007 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0008 : Tree := (.leaf [o23x2073])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0009 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0010 : Tree := (.leaf [o23x2073])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0011 : Tree := (.split [o23x2409,o23x2070,o23x1975]
    q23x2f4_part_0007 q23x2f4_part_0008 q23x2f4_part_0009 q23x2f4_part_0010)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0012 : Tree := (.split [o23x1963, o23x1921, o23x1966,
    o23x1922, o23x1923, o23x1970, o23x1974, o23x2002,
    o23x1978, o23x2000, o23x1980, o23x1937, o23x1982, o23x1944, o23x2851, o23x1995, o23x2072,
    o23x2852] q23x2f4_part_0000 q23x2f4_part_0005 q23x2f4_part_0006 q23x2f4_part_0011)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0013 : Tree := (.leaf [o23x1969, o23x2004])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0014 : Tree := (.leaf [o23x2030,o23x2004])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0015 : Tree := (.leaf [o23x2409])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0016 : Tree := (.leaf [o23x2409])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0017 : Tree := (.split [o23x1976, o23x1942, o23x1986,
    o23x1944,
   o23x2025] q23x2f4_part_0013 q23x2f4_part_0014 q23x2f4_part_0015 q23x2f4_part_0016)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0018 : Tree := (.leaf [o23x1976,o23x2040])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0019 : Tree := (.leaf [o23x2054,o23x2040])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0020 : Tree := (.leaf [o23x1976])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0021 : Tree := (.leaf [o23x2054,o23x2040])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0022 : Tree := (.split
    [o23x2030,o23x2016,o23x1942,o23x1944,o23x2025] q23x2f4_part_0018 q23x2f4_part_0019
    q23x2f4_part_0020 q23x2f4_part_0021)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0023 : Tree := (.leaf [o23x2002])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0024 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0025 : Tree := (.leaf [o23x2002])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0026 : Tree := (.leaf [o23x2002])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0027 : Tree := (.split [o23x2409,o23x1976,o23x1942]
    q23x2f4_part_0023 q23x2f4_part_0024 q23x2f4_part_0025 q23x2f4_part_0026)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0028 : Tree := (.leaf [o23x1976])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0029 : Tree := (.leaf [o23x2352])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0030 : Tree := (.leaf [o23x1976,o23x2352])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0031 : Tree := (.leaf [o23x2352])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0032 : Tree := (.split [o23x2409,o23x2853] q23x2f4_part_0028
    q23x2f4_part_0029 q23x2f4_part_0030 q23x2f4_part_0031)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0033 : Tree := (.split [o23x1963, o23x1921, o23x2073,
    o23x1922, o23x2008, o23x2332, o23x2070, o23x2159,
   o23x2055, o23x1975, o23x1933, o23x2000, o23x1980, o23x2421, o23x1937, o23x1982, o23x1989,
   o23x2851, o23x1995, o23x2072, o23x2027] q23x2f4_part_0017 q23x2f4_part_0022 q23x2f4_part_0027
    q23x2f4_part_0032)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0034 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0035 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0036 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0037 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0038 : Tree := (.split [o23x1963, o23x1998, o23x1966,
    o23x1974] q23x2f4_part_0034 q23x2f4_part_0035 q23x2f4_part_0036 q23x2f4_part_0037)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0039 : Tree := (.leaf [o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0040 : Tree := (.leaf [o23x2008,o23x2070,o23x1975,o23x2853])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0041 : Tree := (.leaf [o23x1966,o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0042 : Tree := (.leaf [o23x2412,o23x2070,o23x2640,o23x2853])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0043 : Tree := (.split
    [o23x1963,o23x1921,o23x1974,o23x1933,o23x1995] q23x2f4_part_0039 q23x2f4_part_0040
    q23x2f4_part_0041 q23x2f4_part_0042)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0044 : Tree := (.leaf [o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0045 : Tree := (.leaf [o23x1963,o23x1998])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0046 : Tree := (.leaf [o23x1998,o23x2413])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0047 : Tree := (.leaf [o23x2757,o23x2383])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0048 : Tree := (.split
    [o23x1966,o23x2412,o23x2241,o23x2422,o23x2756] q23x2f4_part_0044 q23x2f4_part_0045
    q23x2f4_part_0046 q23x2f4_part_0047)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0049 : Tree := (.leaf [o23x1963,o23x1966])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0050 : Tree := (.leaf
    [o23x1963,o23x2055,o23x1933,o23x2136,o23x2248,o23x2853,o23x1995])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0051 : Tree := (.leaf [o23x2416,o23x2418,o23x2757,o23x2756])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0052 : Tree := (.leaf [o23x1963,o23x2416,o23x2757])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0053 : Tree := (.split
    [o23x2412,o23x2640,o23x2422,o23x2830,o23x2857,o23x2405] q23x2f4_part_0049 q23x2f4_part_0050
    q23x2f4_part_0051 q23x2f4_part_0052)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0054 : Tree := (.split [o23x2409, o23x2349, o23x1922,
    o23x1923, o23x1967, o23x2332, o23x2002, o23x2713,
   o23x1976, o23x2421, o23x2356, o23x1982, o23x2736, o23x2678, o23x2137, o23x1984, o23x2655,
   o23x2851, o23x2854, o23x2758, o23x2027, o23x2698, o23x2499, o23x1996, o23x2855, o23x2856]
    q23x2f4_part_0038 q23x2f4_part_0043 q23x2f4_part_0048 q23x2f4_part_0053)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0055 : Tree := (.leaf [o23x2499])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0056 : Tree := (.leaf [o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0057 : Tree := (.leaf [o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0058 : Tree := (.leaf [o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0059 : Tree := (.split [o23x1921, o23x2002, o23x1975,
    o23x1933, o23x1976,
   o23x1937, o23x1989, o23x1995] q23x2f4_part_0055 q23x2f4_part_0056 q23x2f4_part_0057
    q23x2f4_part_0058)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0060 : Tree := (.leaf [o23x1976])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0061 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0062 : Tree := (.leaf [o23x2002])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0063 : Tree := (.leaf [o23x2358])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0064 : Tree := (.split
    [o23x1921,o23x2412,o23x1975,o23x1933,o23x2352,o23x1995] q23x2f4_part_0060 q23x2f4_part_0061
    q23x2f4_part_0062 q23x2f4_part_0063)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0065 : Tree := (.leaf [o23x1921,o23x1995])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0066 : Tree := (.leaf [o23x1921,o23x1995])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0067 : Tree := (.leaf [o23x2678,o23x2757])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0068 : Tree := (.leaf [o23x2757])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0069 : Tree := (.split
    [o23x2412,o23x2640,o23x2002,o23x1976,o23x2137] q23x2f4_part_0065 q23x2f4_part_0066
    q23x2f4_part_0067 q23x2f4_part_0068)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0070 : Tree := (.leaf [o23x2002,o23x1975])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0071 : Tree := (.leaf [o23x2358])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0072 : Tree := (.leaf [o23x2358])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0073 : Tree := (.leaf [o23x2358])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0074 : Tree := (.split
    [o23x2146,o23x2412,o23x2640,o23x1976,o23x2806] q23x2f4_part_0070 q23x2f4_part_0071
    q23x2f4_part_0072 q23x2f4_part_0073)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0075 : Tree := (.split [o23x1963, o23x2409, o23x2073,
    o23x1922, o23x2008, o23x2332, o23x2070, o23x2159,
   o23x2055, o23x1980, o23x2421, o23x1982, o23x2736, o23x2136, o23x2851, o23x2830, o23x2853,
   o23x2027, o23x2857, o23x2855] q23x2f4_part_0059 q23x2f4_part_0064 q23x2f4_part_0069
    q23x2f4_part_0074)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0076 : Tree := (.split [o23x2001, o23x1964, o23x2712,
    o23x1924, o23x1968, o23x2058, o23x2267,
    o23x1929, o23x2677, o23x2071, o23x1977, o23x2689, o23x2049, o23x2776, o23x2641, o23x2512,
    o23x2692, o23x1940, o23x2714, o23x1987, o23x1990, o23x2715, o23x2848, o23x2428, o23x2849,
    o23x1954, o23x2731, o23x2397, o23x2467, o23x2850, o23x2798, o23x1960, o23x2775, o23x2719]
    q23x2f4_part_0012 q23x2f4_part_0033 q23x2f4_part_0054 q23x2f4_part_0075)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0077 : Tree := (.leaf [o23x1944, o23x1955])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0078 : Tree := (.leaf [o23x2331,o23x1944])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0079 : Tree := (.leaf [o23x1944,o23x1955])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0080 : Tree := (.leaf [o23x2331])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0081 : Tree := (.split [o23x1931, o23x1936, o23x1942,
    o23x2025, o23x2040] q23x2f4_part_0077 q23x2f4_part_0078 q23x2f4_part_0079 q23x2f4_part_0080)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0082 : Tree := (.leaf [o23x1936,o23x2330])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0083 : Tree := (.leaf [o23x2143,o23x2330])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0084 : Tree := (.leaf [o23x2522])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0085 : Tree := (.leaf [o23x2522])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0086 : Tree := (.split
    [o23x2331,o23x1942,o23x2025,o23x2178,o23x2040] q23x2f4_part_0082 q23x2f4_part_0083
    q23x2f4_part_0084 q23x2f4_part_0085)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0087 : Tree := (.leaf [o23x1942])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0088 : Tree := (.leaf [o23x2331])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0089 : Tree := (.leaf [o23x1990])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0090 : Tree := (.leaf [o23x2331,o23x1990])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0091 : Tree := (.split [o23x2522,o23x2851] q23x2f4_part_0087
    q23x2f4_part_0088 q23x2f4_part_0089 q23x2f4_part_0090)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0092 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0093 : Tree := (.leaf [o23x2356])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0094 : Tree := (.leaf [o23x2356])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0095 : Tree := (.leaf [o23x2356])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0096 : Tree := (.split [o23x2522,o23x2331,o23x2851]
    q23x2f4_part_0092 q23x2f4_part_0093 q23x2f4_part_0094 q23x2f4_part_0095)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0097 : Tree := (.split [o23x2001, o23x1964, o23x2073,
    o23x1922, o23x1924, o23x2332, o23x2070, o23x2058, o23x1929,
   o23x2071, o23x1975, o23x2003, o23x2558, o23x2014, o23x2049, o23x1937, o23x1940, o23x2333,
   o23x1989, o23x2853, o23x1995] q23x2f4_part_0081 q23x2f4_part_0086 q23x2f4_part_0091
    q23x2f4_part_0096)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0098 : Tree := (.leaf [o23x1924, o23x2598])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0099 : Tree := (.leaf [o23x2522])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0100 : Tree := (.leaf [o23x2522,o23x1924])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0101 : Tree := (.leaf [o23x2522])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0102 : Tree := (.split [o23x1922, o23x2143, o23x1937]
    q23x2f4_part_0098 q23x2f4_part_0099 q23x2f4_part_0100 q23x2f4_part_0101)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0103 : Tree := (.leaf [o23x2522,o23x2179])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0104 : Tree := (.leaf [o23x1924])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0105 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0106 : Tree := (.leaf [o23x1924])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0107 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0108 : Tree := (.split [o23x2522,o23x1922,o23x1937]
    q23x2f4_part_0104 q23x2f4_part_0105 q23x2f4_part_0106 q23x2f4_part_0107)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0109 : Tree := (.leaf [o23x2522,o23x2179])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0110 : Tree := (.split [o23x2001, o23x1964, o23x2074,
    o23x2070, o23x2077, o23x2182, o23x2056, o23x2071,
   o23x1975, o23x2003, o23x2262, o23x2049, o23x2356, o23x2177, o23x2862, o23x2333, o23x1989,
   o23x2040] q23x2f4_part_0102 q23x2f4_part_0103 q23x2f4_part_0108 q23x2f4_part_0109)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0111 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0112 : Tree := (.leaf [o23x2331])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0113 : Tree := (.leaf [o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0114 : Tree := (.leaf [o23x2331])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0115 : Tree := (.split [o23x1964, o23x2358, o23x2014,
    o23x1937, o23x1989,
   o23x1990] q23x2f4_part_0111 q23x2f4_part_0112 q23x2f4_part_0113 q23x2f4_part_0114)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0116 : Tree := (.leaf [o23x2358])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0117 : Tree := (.leaf [o23x2659])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0118 : Tree := (.leaf [o23x2358])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0119 : Tree := (.leaf [o23x2358])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0120 : Tree := (.split
    [o23x1964,o23x2331,o23x2014,o23x1937,o23x2356,o23x1989,o23x1995] q23x2f4_part_0116
    q23x2f4_part_0117 q23x2f4_part_0118 q23x2f4_part_0119)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0121 : Tree := (.leaf [o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0122 : Tree := (.leaf [o23x1937,o23x2356])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0123 : Tree := (.leaf [o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0124 : Tree := (.leaf [o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0125 : Tree := (.split
    [o23x2358,o23x2007,o23x2416,o23x2331,o23x2715] q23x2f4_part_0121 q23x2f4_part_0122
    q23x2f4_part_0123 q23x2f4_part_0124)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0126 : Tree := (.leaf [o23x1964,o23x1989])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0127 : Tree := (.leaf [o23x1964,o23x1989])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0128 : Tree := (.leaf [o23x2843])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0129 : Tree := (.leaf [o23x2766,o23x2843])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0130 : Tree := (.split
    [o23x2358,o23x2416,o23x2331,o23x2356,o23x2324] q23x2f4_part_0126 q23x2f4_part_0127
    q23x2f4_part_0128 q23x2f4_part_0129)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0131 : Tree := (.split [o23x2001, o23x2409, o23x2073,
    o23x1922, o23x1924, o23x2332, o23x2070, o23x2058,
   o23x1929, o23x2071, o23x2003, o23x2558, o23x2017, o23x2822, o23x1940, o23x2851, o23x2863,
   o23x2864, o23x2853, o23x2745] q23x2f4_part_0115 q23x2f4_part_0120 q23x2f4_part_0125
    q23x2f4_part_0130)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0132 : Tree := (.leaf [o23x1922, o23x1924,
   o23x1937, o23x2851])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0133 : Tree := (.leaf [o23x2074])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0134 : Tree := (.leaf [o23x2358,o23x1922,o23x2416,o23x2851])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0135 : Tree := (.leaf [o23x2358,o23x2074])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0136 : Tree := (.split [o23x2001, o23x1964, o23x2182,
    o23x2014, o23x1989] q23x2f4_part_0132 q23x2f4_part_0133 q23x2f4_part_0134 q23x2f4_part_0135)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0137 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0138 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0139 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0140 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0141 : Tree := (.split [o23x2001,o23x2179,o23x2074,o23x2182]
    q23x2f4_part_0137 q23x2f4_part_0138 q23x2f4_part_0139 q23x2f4_part_0140)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0142 : Tree := (.leaf [o23x2001, o23x2058,
   o23x2014, o23x2017, o23x1989, o23x2851, o23x2095])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0143 : Tree := (.leaf [o23x2001,o23x2074])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0144 : Tree := (.leaf [o23x2001,o23x2640,o23x2843])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0145 : Tree := (.leaf [o23x2640,o23x2557,o23x2834,o23x2843])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0146 : Tree := (.split [o23x2358, o23x2416, o23x2668,
    o23x2864, o23x2517, o23x2745] q23x2f4_part_0142 q23x2f4_part_0143 q23x2f4_part_0144
    q23x2f4_part_0145)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0147 : Tree := (.leaf [o23x2001,o23x2179])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0148 : Tree := (.leaf [o23x2179])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0149 : Tree := (.leaf [o23x2517,o23x2608])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0150 : Tree := (.leaf [o23x2179,o23x2580])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0151 : Tree := (.split
    [o23x2358,o23x2074,o23x2557,o23x2668,o23x2092] q23x2f4_part_0147 q23x2f4_part_0148
    q23x2f4_part_0149 q23x2f4_part_0150)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0152 : Tree := (.split [o23x2409, o23x1965, o23x2174,
    o23x2073, o23x2070, o23x2077, o23x2002, o23x2071,
   o23x2558, o23x2331, o23x2803, o23x2356, o23x2324, o23x2822, o23x2766, o23x2659, o23x2177,
   o23x2782, o23x1940, o23x2842, o23x2865, o23x2863, o23x2041, o23x2853, o23x2518, o23x2866]
    q23x2f4_part_0136 q23x2f4_part_0141 q23x2f4_part_0146 q23x2f4_part_0151)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0153 : Tree := (.split [o23x1963, o23x1921, o23x2711,
    o23x2008, o23x1968, o23x2159, o23x2055, o23x2765,
   o23x2267, o23x2689, o23x2000, o23x2337, o23x2776, o23x1982, o23x2780, o23x2423, o23x2425,
   o23x2817, o23x2560, o23x2858, o23x1946, o23x2643, o23x2805, o23x2706, o23x2022, o23x2859,
   o23x2682, o23x2661, o23x2806, o23x2352, o23x2807, o23x2860, o23x2027, o23x2861] q23x2f4_part_0097
    q23x2f4_part_0110 q23x2f4_part_0131 q23x2f4_part_0152)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0154 : Tree := (.leaf [o23x1998, o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0155 : Tree := (.leaf [o23x1964,o23x1940])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0156 : Tree := (.leaf [o23x1998,o23x2272])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0157 : Tree := (.leaf [o23x1964])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0158 : Tree := (.split [o23x2410, o23x1923, o23x2332,
    o23x2413, o23x2259, o23x2415, o23x2260, o23x2071, o23x2718,
   o23x2839] q23x2f4_part_0154 q23x2f4_part_0155 q23x2f4_part_0156 q23x2f4_part_0157)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0159 : Tree := (.leaf [o23x2410,
   o23x2415])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0160 : Tree := (.leaf [o23x1968])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0161 : Tree := (.leaf [o23x2410,o23x2413,o23x2415])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0162 : Tree := (.leaf [o23x2410,o23x2415])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0163 : Tree := (.split [o23x1963, o23x1923, o23x2332,
    o23x2071, o23x1984, o23x1940, o23x2857] q23x2f4_part_0159 q23x2f4_part_0160 q23x2f4_part_0161
    q23x2f4_part_0162)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0164 : Tree := (.leaf [o23x2839])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0165 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0166 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0167 : Tree := (.leaf [o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0168 : Tree := (.split
    [o23x1997,o23x2360,o23x2415,o23x2260,o23x2718] q23x2f4_part_0164 q23x2f4_part_0165
    q23x2f4_part_0166 q23x2f4_part_0167)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0169 : Tree := (.leaf [o23x1997,o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0170 : Tree := (.split [o23x2625, o23x2349, o23x2712,
    o23x2073, o23x1967,
   o23x2058, o23x2418, o23x2371, o23x2721, o23x2376, o23x2781, o23x2736, o23x2137, o23x2692,
   o23x2018, o23x2714, o23x2872, o23x2873, o23x2437, o23x2758, o23x1955, o23x2719] q23x2f4_part_0158
    q23x2f4_part_0163 q23x2f4_part_0168 q23x2f4_part_0169)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0171 : Tree := (.leaf [o23x1923,
   o23x1967, o23x1968, o23x2872])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0172 : Tree := (.leaf [o23x1923,o23x2070,o23x1968,o23x2055])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0173 : Tree := (.leaf [o23x2410])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0174 : Tree := (.leaf [o23x2358,o23x2070,o23x2361,o23x2875])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0175 : Tree := (.split [o23x2007, o23x2071, o23x2137,
    o23x2857] q23x2f4_part_0171 q23x2f4_part_0172 q23x2f4_part_0173 q23x2f4_part_0174)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0176 : Tree := (.leaf [o23x2137])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0177 : Tree := (.leaf [o23x2146])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0178 : Tree := (.leaf [o23x2361,o23x2137])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0179 : Tree := (.leaf [o23x2146])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0180 : Tree := (.split
    [o23x2358,o23x2007,o23x2070,o23x2159,o23x2055] q23x2f4_part_0176 q23x2f4_part_0177
    q23x2f4_part_0178 q23x2f4_part_0179)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0181 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0182 : Tree := (.leaf [o23x2358,o23x2007])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0183 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0184 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0185 : Tree := (.split
    [o23x2410,o23x2361,o23x2058,o23x2071,o23x2781,o23x2807] q23x2f4_part_0181 q23x2f4_part_0182
    q23x2f4_part_0183 q23x2f4_part_0184)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0186 : Tree := (.leaf [o23x2007])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0187 : Tree := (.leaf [o23x2007])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0188 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0189 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0190 : Tree := (.split [o23x2358, o23x2070, o23x2361,
    o23x2369, o23x2876, o23x2807, o23x2875, o23x2877] q23x2f4_part_0186 q23x2f4_part_0187
    q23x2f4_part_0188 q23x2f4_part_0189)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0191 : Tree := (.split [o23x1963, o23x2073, o23x2332,
    o23x2368, o23x1929, o23x1932, o23x2632, o23x2269,
   o23x2780, o23x2692, o23x2862, o23x1940, o23x2018, o23x2874, o23x2864, o23x2036, o23x2843,
   o23x1956, o23x2343] q23x2f4_part_0175 q23x2f4_part_0180 q23x2f4_part_0185 q23x2f4_part_0190)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0192 : Tree := (.leaf [o23x1997,o23x1963])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0193 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0194 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0195 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0196 : Tree := (.leaf [o23x1997])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0197 : Tree := (.split [o23x1963, o23x2358, o23x2073,
    o23x2332, o23x2361, o23x1971, o23x2368, o23x2369,
   o23x2632, o23x2376, o23x2714, o23x2380, o23x2382, o23x2036, o23x2873, o23x2807, o23x2843,
   o23x2875] q23x2f4_part_0193 q23x2f4_part_0194 q23x2f4_part_0195 q23x2f4_part_0196)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0198 : Tree := (.split [o23x2001, o23x2522, o23x2412,
    o23x1922, o23x2597, o23x2640, o23x2416, o23x2434,
   o23x2002, o23x2003, o23x2372, o23x2421, o23x2422, o23x2356, o23x2423, o23x2741, o23x2867,
   o23x2512, o23x2760, o23x2757, o23x2655, o23x2715, o23x2830, o23x2861, o23x2868, o23x2638,
   o23x2855, o23x2430, o23x2869, o23x2870, o23x2756, o23x2762, o23x2764, o23x2686, o23x2353,
   o23x2405, o23x2459, o23x2871] q23x2f4_part_0170 q23x2f4_part_0191 q23x2f4_part_0192
    q23x2f4_part_0197)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0199 : Tree := (.leaf [o23x2007])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0200 : Tree := (.leaf [o23x2324])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0201 : Tree := (.leaf [o23x2007])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0202 : Tree := (.leaf [o23x2369,o23x2324])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0203 : Tree := (.split [o23x2146, o23x2412, o23x1922,
   o23x2058, o23x1929] q23x2f4_part_0199 q23x2f4_part_0200 q23x2f4_part_0201 q23x2f4_part_0202)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0204 : Tree := (.leaf [o23x1922,o23x2077,o23x2058,o23x2267])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0205 : Tree := (.leaf [o23x2174,o23x2077,o23x2267,o23x2882])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0206 : Tree := (.leaf [o23x2412,o23x1922,o23x2369,o23x2876])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0207 : Tree := (.leaf [o23x2487])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0208 : Tree := (.split [o23x2146,o23x1982,o23x2324,o23x2864]
    q23x2f4_part_0204 q23x2f4_part_0205 q23x2f4_part_0206 q23x2f4_part_0207)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0209 : Tree := (.leaf [o23x2146])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0210 : Tree := (.leaf [o23x2146])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0211 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0212 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0213 : Tree := (.split [o23x2412, o23x1922, o23x2361,
    o23x2369, o23x2714, o23x2874, o23x2876, o23x2875] q23x2f4_part_0209 q23x2f4_part_0210
    q23x2f4_part_0211 q23x2f4_part_0212)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0214 : Tree := (.leaf [o23x2146,o23x2412])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0215 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0216 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0217 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0218 : Tree := (.split
    [o23x2487,o23x2055,o23x2369,o23x1982,o23x2690,o23x2714] q23x2f4_part_0214 q23x2f4_part_0215
    q23x2f4_part_0216 q23x2f4_part_0217)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0219 : Tree := (.split [o23x2001, o23x2073, o23x2332,
    o23x2159, o23x2597,
   o23x2372, o23x2015, o23x2780, o23x2218, o23x2692, o23x2018, o23x2757, o23x2020, o23x2830,
   o23x1956, o23x2852, o23x2027, o23x2857, o23x2877] q23x2f4_part_0203 q23x2f4_part_0208
    q23x2f4_part_0213 q23x2f4_part_0218)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0220 : Tree := (.leaf [o23x2267])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0221 : Tree := (.leaf [o23x2487,o23x2593])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0222 : Tree := (.leaf [o23x2487,o23x2593])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0223 : Tree := (.leaf [o23x2487,o23x2580,o23x2593])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0224 : Tree := (.split [o23x2001, o23x2073, o23x2077,
    o23x1982,
   o23x2864, o23x2027, o23x2866] q23x2f4_part_0220 q23x2f4_part_0221 q23x2f4_part_0222
    q23x2f4_part_0223)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0225 : Tree := (.leaf [o23x1921, o23x2027])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0226 : Tree := (.leaf [o23x2179,o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0227 : Tree := (.leaf [o23x1921])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0228 : Tree := (.leaf [o23x2179,o23x2240])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0229 : Tree := (.split [o23x2487, o23x2073, o23x2580,
    o23x2077, o23x2593, o23x2149, o23x2164, o23x1982,
   o23x2785, o23x2754] q23x2f4_part_0225 q23x2f4_part_0226 q23x2f4_part_0227 q23x2f4_part_0228)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0230 : Tree := (.leaf [o23x2001,o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0231 : Tree := (.leaf [o23x2001])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0232 : Tree := (.leaf [o23x2754])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0233 : Tree := (.leaf [o23x2001])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0234 : Tree := (.leaf [])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0235 : Tree := (.split
    [o23x2213,o23x2439,o23x2593,o23x2149,o23x2785] q23x2f4_part_0231 q23x2f4_part_0232
    q23x2f4_part_0233 q23x2f4_part_0234)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0236 : Tree := (.split [o23x1965, o23x2711, o23x2579,
    o23x2174, o23x2332, o23x2055, o23x2557, o23x2809,
   o23x2633, o23x2324, o23x2780, o23x2822, o23x2690, o23x2493, o23x2054, o23x2842, o23x2676,
   o23x2805, o23x2807, o23x1956, o23x2882] q23x2f4_part_0224 q23x2f4_part_0229 q23x2f4_part_0230
    q23x2f4_part_0235)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0237 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0238 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0239 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0240 : Tree := (.leaf [o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0241 : Tree := (.split [o23x2001, o23x2412, o23x2073,
    o23x2332, o23x2361, o23x2597, o23x2341, o23x2369,
   o23x2372, o23x2493, o23x2757, o23x2714, o23x2874, o23x2876, o23x2830, o23x2807, o23x2400,
   o23x2514] q23x2f4_part_0237 q23x2f4_part_0238 q23x2f4_part_0239 q23x2f4_part_0240)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0242 : Tree := (.leaf [o23x2001,o23x2213])
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0243 : Tree := (.split [o23x1963, o23x2409, o23x2358,
    o23x2070, o23x2640, o23x2366, o23x2416, o23x2368,
   o23x2002, o23x2668, o23x2558, o23x2632, o23x1980, o23x2356, o23x2423, o23x2674, o23x2827,
   o23x2512, o23x2381, o23x2863, o23x2878, o23x2848, o23x2517, o23x1993, o23x2845, o23x2716,
   o23x2768, o23x2834, o23x2879, o23x2710, o23x2653, o23x2880, o23x2392, o23x2806, o23x2518,
   o23x2843, o23x2881, o23x2745] q23x2f4_part_0219 q23x2f4_part_0236 q23x2f4_part_0241
    q23x2f4_part_0242)
/-- Generated certificate helper. -/
noncomputable def q23x2f4_part_0244 : Tree := (.split [] q23x2f4_part_0076 q23x2f4_part_0153
    q23x2f4_part_0198 q23x2f4_part_0243)

/-- Generated certificate tree. -/
noncomputable def q23x2f4 : Tree := q23x2f4_part_0244
theorem okq23x2f4 : (covered 23 dirs23 (1, 0, 3) (0, 0, 1) (1, 1, 0) q23x2f4 |||
  (sunMask% [
      "4z477/208008294z10/128z17/10002800024z19/200004z59/202z11/802z15/8000000004z20",
      "/2001z19/4z63/2z16/100000000020000000008z15/210800000a12z11/80800000094z14/420",
      "00000004z18/18801800001400cz11/800000180800004z11/4z21/210130404z18/8z16/1004z",
      "16/2004308002z12/4z22/c000002z57/48z154/8z21/4cz59/22z41/1z545/1z590/1z2583/8z",
      "494/"]))
  =
  (sunMask% [
      "g6210/"])
  := by
  rw [← fastCovered_eq masks23_checked]
  decide +kernel

end Sun273568.Triples
