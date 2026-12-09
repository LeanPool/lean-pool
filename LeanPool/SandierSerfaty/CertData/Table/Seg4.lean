/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Sylvia Serfaty
-/
module

public import LeanPool.SandierSerfaty.CertData.Table.S070
public import LeanPool.SandierSerfaty.CertData.Table.S071
public import LeanPool.SandierSerfaty.CertData.Table.S072
public import LeanPool.SandierSerfaty.CertData.Table.S073
public import LeanPool.SandierSerfaty.CertData.Table.S074
public import LeanPool.SandierSerfaty.CertData.Table.S075
public import LeanPool.SandierSerfaty.CertData.Table.S076
public import LeanPool.SandierSerfaty.CertData.Table.S077
public import LeanPool.SandierSerfaty.CertData.Table.S078
public import LeanPool.SandierSerfaty.CertData.Table.S079
public import LeanPool.SandierSerfaty.CertData.Table.S080
public import LeanPool.SandierSerfaty.CertData.Table.S081
public import LeanPool.SandierSerfaty.CertData.Table.S082
public import LeanPool.SandierSerfaty.CertData.Table.S083
public import LeanPool.SandierSerfaty.CertData.Table.S084
public import LeanPool.SandierSerfaty.CertData.Table.S085
public import LeanPool.SandierSerfaty.CertData.Table.S086
public import LeanPool.SandierSerfaty.CertData.Table.S087
public import LeanPool.SandierSerfaty.CertData.Table.S088
public import LeanPool.SandierSerfaty.CertData.Table.S089
public import LeanPool.SandierSerfaty.CertData.Table.S090
public import LeanPool.SandierSerfaty.CertData.Table.S091
public import LeanPool.SandierSerfaty.CertData.Table.S092
public import LeanPool.SandierSerfaty.CertData.Table.S093
public import LeanPool.SandierSerfaty.CertData.Table.S094
public import LeanPool.SandierSerfaty.CertData.Table.S095
public import LeanPool.SandierSerfaty.CertData.Table.S096
public import LeanPool.SandierSerfaty.CertData.Table.S097
public import LeanPool.SandierSerfaty.CertData.Table.S098
public import LeanPool.SandierSerfaty.CertData.Table.S099
public import LeanPool.SandierSerfaty.CertData.Table.S100
public import LeanPool.SandierSerfaty.CertData.Table.S101
public import LeanPool.SandierSerfaty.CertData.Table.S102
public import LeanPool.SandierSerfaty.CertData.Table.S103
public import LeanPool.SandierSerfaty.CertData.Table.S104
public import LeanPool.SandierSerfaty.CertData.Table.S105
public import LeanPool.SandierSerfaty.CertData.Table.S106
public import LeanPool.SandierSerfaty.CertData.Table.S107
public import LeanPool.SandierSerfaty.CertData.Table.S108
public import LeanPool.SandierSerfaty.CertData.Table.S109
public import LeanPool.SandierSerfaty.CertData.Table.S110
public import LeanPool.SandierSerfaty.CertData.Table.S111
public import LeanPool.SandierSerfaty.CertData.Table.S112
public import LeanPool.SandierSerfaty.CertData.Table.S113
public import LeanPool.SandierSerfaty.CertData.Table.S114
public import LeanPool.SandierSerfaty.CertData.Table.S115
public import LeanPool.SandierSerfaty.CertData.Table.S116
public import LeanPool.SandierSerfaty.CertData.Table.S117
public import LeanPool.SandierSerfaty.CertData.Table.S118
public import LeanPool.SandierSerfaty.CertData.Table.S119
public import LeanPool.SandierSerfaty.CertData.Table.S120
public import LeanPool.SandierSerfaty.CertData.Table.S121
public import LeanPool.SandierSerfaty.CertData.Table.S122
public import LeanPool.SandierSerfaty.CertData.Table.S123
public import LeanPool.SandierSerfaty.CertData.Table.S124
public import LeanPool.SandierSerfaty.CertData.Table.S125
public import LeanPool.SandierSerfaty.CertData.Table.S126
public import LeanPool.SandierSerfaty.CertData.Table.S127
public import LeanPool.SandierSerfaty.CertData.Table.S128
public import LeanPool.SandierSerfaty.CertData.Table.S129
public import LeanPool.SandierSerfaty.Certificate.Assemble.Lists

/-!
# The chunks of segment 4, joined

The shard theorems of segment `4` joined into one statement over all its chunks
(`Assemble.forall_lt_succ_of`).
-/

public section

namespace SandierSerfaty.CertData

open SandierSerfaty.Certificate.Arith SandierSerfaty.Certificate.Basis
  SandierSerfaty.Certificate.Table
open SandierSerfaty.Certificate.Query SandierSerfaty.Certificate.Assemble

/-- The check of the chunk `c` of segment `4`. -/
abbrev SegP4 (c : Nat) : Prop :=
  chunkB (chunkLenAt 4) dLit nodeAt ctAt ntAt ckAt 4 (knotCell 4 + chunkLenAt 4 * c) = true

private theorem seg4ChunksBefore128 : ∀ c, c < 128 → SegP4 c := by
  have h0 : ∀ c, c < 0 → SegP4 c := forall_lt_zero'
  have h1 : ∀ c, c < 1 → SegP4 c := forall_lt_succ_of h0 chunk_2040
  have h2 : ∀ c, c < 2 → SegP4 c := forall_lt_succ_of h1 chunk_2042
  have h3 : ∀ c, c < 3 → SegP4 c := forall_lt_succ_of h2 chunk_2044
  have h4 : ∀ c, c < 4 → SegP4 c := forall_lt_succ_of h3 chunk_2046
  have h5 : ∀ c, c < 5 → SegP4 c := forall_lt_succ_of h4 chunk_2048
  have h6 : ∀ c, c < 6 → SegP4 c := forall_lt_succ_of h5 chunk_2050
  have h7 : ∀ c, c < 7 → SegP4 c := forall_lt_succ_of h6 chunk_2052
  have h8 : ∀ c, c < 8 → SegP4 c := forall_lt_succ_of h7 chunk_2054
  have h9 : ∀ c, c < 9 → SegP4 c := forall_lt_succ_of h8 chunk_2056
  have h10 : ∀ c, c < 10 → SegP4 c := forall_lt_succ_of h9 chunk_2058
  have h11 : ∀ c, c < 11 → SegP4 c := forall_lt_succ_of h10 chunk_2060
  have h12 : ∀ c, c < 12 → SegP4 c := forall_lt_succ_of h11 chunk_2062
  have h13 : ∀ c, c < 13 → SegP4 c := forall_lt_succ_of h12 chunk_2064
  have h14 : ∀ c, c < 14 → SegP4 c := forall_lt_succ_of h13 chunk_2066
  have h15 : ∀ c, c < 15 → SegP4 c := forall_lt_succ_of h14 chunk_2068
  have h16 : ∀ c, c < 16 → SegP4 c := forall_lt_succ_of h15 chunk_2070
  have h17 : ∀ c, c < 17 → SegP4 c := forall_lt_succ_of h16 chunk_2072
  have h18 : ∀ c, c < 18 → SegP4 c := forall_lt_succ_of h17 chunk_2074
  have h19 : ∀ c, c < 19 → SegP4 c := forall_lt_succ_of h18 chunk_2076
  have h20 : ∀ c, c < 20 → SegP4 c := forall_lt_succ_of h19 chunk_2078
  have h21 : ∀ c, c < 21 → SegP4 c := forall_lt_succ_of h20 chunk_2080
  have h22 : ∀ c, c < 22 → SegP4 c := forall_lt_succ_of h21 chunk_2082
  have h23 : ∀ c, c < 23 → SegP4 c := forall_lt_succ_of h22 chunk_2084
  have h24 : ∀ c, c < 24 → SegP4 c := forall_lt_succ_of h23 chunk_2086
  have h25 : ∀ c, c < 25 → SegP4 c := forall_lt_succ_of h24 chunk_2088
  have h26 : ∀ c, c < 26 → SegP4 c := forall_lt_succ_of h25 chunk_2090
  have h27 : ∀ c, c < 27 → SegP4 c := forall_lt_succ_of h26 chunk_2092
  have h28 : ∀ c, c < 28 → SegP4 c := forall_lt_succ_of h27 chunk_2094
  have h29 : ∀ c, c < 29 → SegP4 c := forall_lt_succ_of h28 chunk_2096
  have h30 : ∀ c, c < 30 → SegP4 c := forall_lt_succ_of h29 chunk_2098
  have h31 : ∀ c, c < 31 → SegP4 c := forall_lt_succ_of h30 chunk_2100
  have h32 : ∀ c, c < 32 → SegP4 c := forall_lt_succ_of h31 chunk_2102
  have h33 : ∀ c, c < 33 → SegP4 c := forall_lt_succ_of h32 chunk_2104
  have h34 : ∀ c, c < 34 → SegP4 c := forall_lt_succ_of h33 chunk_2106
  have h35 : ∀ c, c < 35 → SegP4 c := forall_lt_succ_of h34 chunk_2108
  have h36 : ∀ c, c < 36 → SegP4 c := forall_lt_succ_of h35 chunk_2110
  have h37 : ∀ c, c < 37 → SegP4 c := forall_lt_succ_of h36 chunk_2112
  have h38 : ∀ c, c < 38 → SegP4 c := forall_lt_succ_of h37 chunk_2114
  have h39 : ∀ c, c < 39 → SegP4 c := forall_lt_succ_of h38 chunk_2116
  have h40 : ∀ c, c < 40 → SegP4 c := forall_lt_succ_of h39 chunk_2118
  have h41 : ∀ c, c < 41 → SegP4 c := forall_lt_succ_of h40 chunk_2120
  have h42 : ∀ c, c < 42 → SegP4 c := forall_lt_succ_of h41 chunk_2122
  have h43 : ∀ c, c < 43 → SegP4 c := forall_lt_succ_of h42 chunk_2124
  have h44 : ∀ c, c < 44 → SegP4 c := forall_lt_succ_of h43 chunk_2126
  have h45 : ∀ c, c < 45 → SegP4 c := forall_lt_succ_of h44 chunk_2128
  have h46 : ∀ c, c < 46 → SegP4 c := forall_lt_succ_of h45 chunk_2130
  have h47 : ∀ c, c < 47 → SegP4 c := forall_lt_succ_of h46 chunk_2132
  have h48 : ∀ c, c < 48 → SegP4 c := forall_lt_succ_of h47 chunk_2134
  have h49 : ∀ c, c < 49 → SegP4 c := forall_lt_succ_of h48 chunk_2136
  have h50 : ∀ c, c < 50 → SegP4 c := forall_lt_succ_of h49 chunk_2138
  have h51 : ∀ c, c < 51 → SegP4 c := forall_lt_succ_of h50 chunk_2140
  have h52 : ∀ c, c < 52 → SegP4 c := forall_lt_succ_of h51 chunk_2142
  have h53 : ∀ c, c < 53 → SegP4 c := forall_lt_succ_of h52 chunk_2144
  have h54 : ∀ c, c < 54 → SegP4 c := forall_lt_succ_of h53 chunk_2146
  have h55 : ∀ c, c < 55 → SegP4 c := forall_lt_succ_of h54 chunk_2148
  have h56 : ∀ c, c < 56 → SegP4 c := forall_lt_succ_of h55 chunk_2150
  have h57 : ∀ c, c < 57 → SegP4 c := forall_lt_succ_of h56 chunk_2152
  have h58 : ∀ c, c < 58 → SegP4 c := forall_lt_succ_of h57 chunk_2154
  have h59 : ∀ c, c < 59 → SegP4 c := forall_lt_succ_of h58 chunk_2156
  have h60 : ∀ c, c < 60 → SegP4 c := forall_lt_succ_of h59 chunk_2158
  have h61 : ∀ c, c < 61 → SegP4 c := forall_lt_succ_of h60 chunk_2160
  have h62 : ∀ c, c < 62 → SegP4 c := forall_lt_succ_of h61 chunk_2162
  have h63 : ∀ c, c < 63 → SegP4 c := forall_lt_succ_of h62 chunk_2164
  have h64 : ∀ c, c < 64 → SegP4 c := forall_lt_succ_of h63 chunk_2166
  have h65 : ∀ c, c < 65 → SegP4 c := forall_lt_succ_of h64 chunk_2168
  have h66 : ∀ c, c < 66 → SegP4 c := forall_lt_succ_of h65 chunk_2170
  have h67 : ∀ c, c < 67 → SegP4 c := forall_lt_succ_of h66 chunk_2172
  have h68 : ∀ c, c < 68 → SegP4 c := forall_lt_succ_of h67 chunk_2174
  have h69 : ∀ c, c < 69 → SegP4 c := forall_lt_succ_of h68 chunk_2176
  have h70 : ∀ c, c < 70 → SegP4 c := forall_lt_succ_of h69 chunk_2178
  have h71 : ∀ c, c < 71 → SegP4 c := forall_lt_succ_of h70 chunk_2180
  have h72 : ∀ c, c < 72 → SegP4 c := forall_lt_succ_of h71 chunk_2182
  have h73 : ∀ c, c < 73 → SegP4 c := forall_lt_succ_of h72 chunk_2184
  have h74 : ∀ c, c < 74 → SegP4 c := forall_lt_succ_of h73 chunk_2186
  have h75 : ∀ c, c < 75 → SegP4 c := forall_lt_succ_of h74 chunk_2188
  have h76 : ∀ c, c < 76 → SegP4 c := forall_lt_succ_of h75 chunk_2190
  have h77 : ∀ c, c < 77 → SegP4 c := forall_lt_succ_of h76 chunk_2192
  have h78 : ∀ c, c < 78 → SegP4 c := forall_lt_succ_of h77 chunk_2194
  have h79 : ∀ c, c < 79 → SegP4 c := forall_lt_succ_of h78 chunk_2196
  have h80 : ∀ c, c < 80 → SegP4 c := forall_lt_succ_of h79 chunk_2198
  have h81 : ∀ c, c < 81 → SegP4 c := forall_lt_succ_of h80 chunk_2200
  have h82 : ∀ c, c < 82 → SegP4 c := forall_lt_succ_of h81 chunk_2202
  have h83 : ∀ c, c < 83 → SegP4 c := forall_lt_succ_of h82 chunk_2204
  have h84 : ∀ c, c < 84 → SegP4 c := forall_lt_succ_of h83 chunk_2206
  have h85 : ∀ c, c < 85 → SegP4 c := forall_lt_succ_of h84 chunk_2208
  have h86 : ∀ c, c < 86 → SegP4 c := forall_lt_succ_of h85 chunk_2210
  have h87 : ∀ c, c < 87 → SegP4 c := forall_lt_succ_of h86 chunk_2212
  have h88 : ∀ c, c < 88 → SegP4 c := forall_lt_succ_of h87 chunk_2214
  have h89 : ∀ c, c < 89 → SegP4 c := forall_lt_succ_of h88 chunk_2216
  have h90 : ∀ c, c < 90 → SegP4 c := forall_lt_succ_of h89 chunk_2218
  have h91 : ∀ c, c < 91 → SegP4 c := forall_lt_succ_of h90 chunk_2220
  have h92 : ∀ c, c < 92 → SegP4 c := forall_lt_succ_of h91 chunk_2222
  have h93 : ∀ c, c < 93 → SegP4 c := forall_lt_succ_of h92 chunk_2224
  have h94 : ∀ c, c < 94 → SegP4 c := forall_lt_succ_of h93 chunk_2226
  have h95 : ∀ c, c < 95 → SegP4 c := forall_lt_succ_of h94 chunk_2228
  have h96 : ∀ c, c < 96 → SegP4 c := forall_lt_succ_of h95 chunk_2230
  have h97 : ∀ c, c < 97 → SegP4 c := forall_lt_succ_of h96 chunk_2232
  have h98 : ∀ c, c < 98 → SegP4 c := forall_lt_succ_of h97 chunk_2234
  have h99 : ∀ c, c < 99 → SegP4 c := forall_lt_succ_of h98 chunk_2236
  have h100 : ∀ c, c < 100 → SegP4 c := forall_lt_succ_of h99 chunk_2238
  have h101 : ∀ c, c < 101 → SegP4 c := forall_lt_succ_of h100 chunk_2240
  have h102 : ∀ c, c < 102 → SegP4 c := forall_lt_succ_of h101 chunk_2242
  have h103 : ∀ c, c < 103 → SegP4 c := forall_lt_succ_of h102 chunk_2244
  have h104 : ∀ c, c < 104 → SegP4 c := forall_lt_succ_of h103 chunk_2246
  have h105 : ∀ c, c < 105 → SegP4 c := forall_lt_succ_of h104 chunk_2248
  have h106 : ∀ c, c < 106 → SegP4 c := forall_lt_succ_of h105 chunk_2250
  have h107 : ∀ c, c < 107 → SegP4 c := forall_lt_succ_of h106 chunk_2252
  have h108 : ∀ c, c < 108 → SegP4 c := forall_lt_succ_of h107 chunk_2254
  have h109 : ∀ c, c < 109 → SegP4 c := forall_lt_succ_of h108 chunk_2256
  have h110 : ∀ c, c < 110 → SegP4 c := forall_lt_succ_of h109 chunk_2258
  have h111 : ∀ c, c < 111 → SegP4 c := forall_lt_succ_of h110 chunk_2260
  have h112 : ∀ c, c < 112 → SegP4 c := forall_lt_succ_of h111 chunk_2262
  have h113 : ∀ c, c < 113 → SegP4 c := forall_lt_succ_of h112 chunk_2264
  have h114 : ∀ c, c < 114 → SegP4 c := forall_lt_succ_of h113 chunk_2266
  have h115 : ∀ c, c < 115 → SegP4 c := forall_lt_succ_of h114 chunk_2268
  have h116 : ∀ c, c < 116 → SegP4 c := forall_lt_succ_of h115 chunk_2270
  have h117 : ∀ c, c < 117 → SegP4 c := forall_lt_succ_of h116 chunk_2272
  have h118 : ∀ c, c < 118 → SegP4 c := forall_lt_succ_of h117 chunk_2274
  have h119 : ∀ c, c < 119 → SegP4 c := forall_lt_succ_of h118 chunk_2276
  have h120 : ∀ c, c < 120 → SegP4 c := forall_lt_succ_of h119 chunk_2278
  have h121 : ∀ c, c < 121 → SegP4 c := forall_lt_succ_of h120 chunk_2280
  have h122 : ∀ c, c < 122 → SegP4 c := forall_lt_succ_of h121 chunk_2282
  have h123 : ∀ c, c < 123 → SegP4 c := forall_lt_succ_of h122 chunk_2284
  have h124 : ∀ c, c < 124 → SegP4 c := forall_lt_succ_of h123 chunk_2286
  have h125 : ∀ c, c < 125 → SegP4 c := forall_lt_succ_of h124 chunk_2288
  have h126 : ∀ c, c < 126 → SegP4 c := forall_lt_succ_of h125 chunk_2290
  have h127 : ∀ c, c < 127 → SegP4 c := forall_lt_succ_of h126 chunk_2292
  have h128 : ∀ c, c < 128 → SegP4 c := forall_lt_succ_of h127 chunk_2294
  exact h128

private theorem seg4ChunksBefore256 : ∀ c, c < 256 → SegP4 c := by
  have h128 := seg4ChunksBefore128
  have h129 : ∀ c, c < 129 → SegP4 c := forall_lt_succ_of h128 chunk_2296
  have h130 : ∀ c, c < 130 → SegP4 c := forall_lt_succ_of h129 chunk_2298
  have h131 : ∀ c, c < 131 → SegP4 c := forall_lt_succ_of h130 chunk_2300
  have h132 : ∀ c, c < 132 → SegP4 c := forall_lt_succ_of h131 chunk_2302
  have h133 : ∀ c, c < 133 → SegP4 c := forall_lt_succ_of h132 chunk_2304
  have h134 : ∀ c, c < 134 → SegP4 c := forall_lt_succ_of h133 chunk_2306
  have h135 : ∀ c, c < 135 → SegP4 c := forall_lt_succ_of h134 chunk_2308
  have h136 : ∀ c, c < 136 → SegP4 c := forall_lt_succ_of h135 chunk_2310
  have h137 : ∀ c, c < 137 → SegP4 c := forall_lt_succ_of h136 chunk_2312
  have h138 : ∀ c, c < 138 → SegP4 c := forall_lt_succ_of h137 chunk_2314
  have h139 : ∀ c, c < 139 → SegP4 c := forall_lt_succ_of h138 chunk_2316
  have h140 : ∀ c, c < 140 → SegP4 c := forall_lt_succ_of h139 chunk_2318
  have h141 : ∀ c, c < 141 → SegP4 c := forall_lt_succ_of h140 chunk_2320
  have h142 : ∀ c, c < 142 → SegP4 c := forall_lt_succ_of h141 chunk_2322
  have h143 : ∀ c, c < 143 → SegP4 c := forall_lt_succ_of h142 chunk_2324
  have h144 : ∀ c, c < 144 → SegP4 c := forall_lt_succ_of h143 chunk_2326
  have h145 : ∀ c, c < 145 → SegP4 c := forall_lt_succ_of h144 chunk_2328
  have h146 : ∀ c, c < 146 → SegP4 c := forall_lt_succ_of h145 chunk_2330
  have h147 : ∀ c, c < 147 → SegP4 c := forall_lt_succ_of h146 chunk_2332
  have h148 : ∀ c, c < 148 → SegP4 c := forall_lt_succ_of h147 chunk_2334
  have h149 : ∀ c, c < 149 → SegP4 c := forall_lt_succ_of h148 chunk_2336
  have h150 : ∀ c, c < 150 → SegP4 c := forall_lt_succ_of h149 chunk_2338
  have h151 : ∀ c, c < 151 → SegP4 c := forall_lt_succ_of h150 chunk_2340
  have h152 : ∀ c, c < 152 → SegP4 c := forall_lt_succ_of h151 chunk_2342
  have h153 : ∀ c, c < 153 → SegP4 c := forall_lt_succ_of h152 chunk_2344
  have h154 : ∀ c, c < 154 → SegP4 c := forall_lt_succ_of h153 chunk_2346
  have h155 : ∀ c, c < 155 → SegP4 c := forall_lt_succ_of h154 chunk_2348
  have h156 : ∀ c, c < 156 → SegP4 c := forall_lt_succ_of h155 chunk_2350
  have h157 : ∀ c, c < 157 → SegP4 c := forall_lt_succ_of h156 chunk_2352
  have h158 : ∀ c, c < 158 → SegP4 c := forall_lt_succ_of h157 chunk_2354
  have h159 : ∀ c, c < 159 → SegP4 c := forall_lt_succ_of h158 chunk_2356
  have h160 : ∀ c, c < 160 → SegP4 c := forall_lt_succ_of h159 chunk_2358
  have h161 : ∀ c, c < 161 → SegP4 c := forall_lt_succ_of h160 chunk_2360
  have h162 : ∀ c, c < 162 → SegP4 c := forall_lt_succ_of h161 chunk_2362
  have h163 : ∀ c, c < 163 → SegP4 c := forall_lt_succ_of h162 chunk_2364
  have h164 : ∀ c, c < 164 → SegP4 c := forall_lt_succ_of h163 chunk_2366
  have h165 : ∀ c, c < 165 → SegP4 c := forall_lt_succ_of h164 chunk_2368
  have h166 : ∀ c, c < 166 → SegP4 c := forall_lt_succ_of h165 chunk_2370
  have h167 : ∀ c, c < 167 → SegP4 c := forall_lt_succ_of h166 chunk_2372
  have h168 : ∀ c, c < 168 → SegP4 c := forall_lt_succ_of h167 chunk_2374
  have h169 : ∀ c, c < 169 → SegP4 c := forall_lt_succ_of h168 chunk_2376
  have h170 : ∀ c, c < 170 → SegP4 c := forall_lt_succ_of h169 chunk_2378
  have h171 : ∀ c, c < 171 → SegP4 c := forall_lt_succ_of h170 chunk_2380
  have h172 : ∀ c, c < 172 → SegP4 c := forall_lt_succ_of h171 chunk_2382
  have h173 : ∀ c, c < 173 → SegP4 c := forall_lt_succ_of h172 chunk_2384
  have h174 : ∀ c, c < 174 → SegP4 c := forall_lt_succ_of h173 chunk_2386
  have h175 : ∀ c, c < 175 → SegP4 c := forall_lt_succ_of h174 chunk_2388
  have h176 : ∀ c, c < 176 → SegP4 c := forall_lt_succ_of h175 chunk_2390
  have h177 : ∀ c, c < 177 → SegP4 c := forall_lt_succ_of h176 chunk_2392
  have h178 : ∀ c, c < 178 → SegP4 c := forall_lt_succ_of h177 chunk_2394
  have h179 : ∀ c, c < 179 → SegP4 c := forall_lt_succ_of h178 chunk_2396
  have h180 : ∀ c, c < 180 → SegP4 c := forall_lt_succ_of h179 chunk_2398
  have h181 : ∀ c, c < 181 → SegP4 c := forall_lt_succ_of h180 chunk_2400
  have h182 : ∀ c, c < 182 → SegP4 c := forall_lt_succ_of h181 chunk_2402
  have h183 : ∀ c, c < 183 → SegP4 c := forall_lt_succ_of h182 chunk_2404
  have h184 : ∀ c, c < 184 → SegP4 c := forall_lt_succ_of h183 chunk_2406
  have h185 : ∀ c, c < 185 → SegP4 c := forall_lt_succ_of h184 chunk_2408
  have h186 : ∀ c, c < 186 → SegP4 c := forall_lt_succ_of h185 chunk_2410
  have h187 : ∀ c, c < 187 → SegP4 c := forall_lt_succ_of h186 chunk_2412
  have h188 : ∀ c, c < 188 → SegP4 c := forall_lt_succ_of h187 chunk_2414
  have h189 : ∀ c, c < 189 → SegP4 c := forall_lt_succ_of h188 chunk_2416
  have h190 : ∀ c, c < 190 → SegP4 c := forall_lt_succ_of h189 chunk_2418
  have h191 : ∀ c, c < 191 → SegP4 c := forall_lt_succ_of h190 chunk_2420
  have h192 : ∀ c, c < 192 → SegP4 c := forall_lt_succ_of h191 chunk_2422
  have h193 : ∀ c, c < 193 → SegP4 c := forall_lt_succ_of h192 chunk_2424
  have h194 : ∀ c, c < 194 → SegP4 c := forall_lt_succ_of h193 chunk_2426
  have h195 : ∀ c, c < 195 → SegP4 c := forall_lt_succ_of h194 chunk_2428
  have h196 : ∀ c, c < 196 → SegP4 c := forall_lt_succ_of h195 chunk_2430
  have h197 : ∀ c, c < 197 → SegP4 c := forall_lt_succ_of h196 chunk_2432
  have h198 : ∀ c, c < 198 → SegP4 c := forall_lt_succ_of h197 chunk_2434
  have h199 : ∀ c, c < 199 → SegP4 c := forall_lt_succ_of h198 chunk_2436
  have h200 : ∀ c, c < 200 → SegP4 c := forall_lt_succ_of h199 chunk_2438
  have h201 : ∀ c, c < 201 → SegP4 c := forall_lt_succ_of h200 chunk_2440
  have h202 : ∀ c, c < 202 → SegP4 c := forall_lt_succ_of h201 chunk_2442
  have h203 : ∀ c, c < 203 → SegP4 c := forall_lt_succ_of h202 chunk_2444
  have h204 : ∀ c, c < 204 → SegP4 c := forall_lt_succ_of h203 chunk_2446
  have h205 : ∀ c, c < 205 → SegP4 c := forall_lt_succ_of h204 chunk_2448
  have h206 : ∀ c, c < 206 → SegP4 c := forall_lt_succ_of h205 chunk_2450
  have h207 : ∀ c, c < 207 → SegP4 c := forall_lt_succ_of h206 chunk_2452
  have h208 : ∀ c, c < 208 → SegP4 c := forall_lt_succ_of h207 chunk_2454
  have h209 : ∀ c, c < 209 → SegP4 c := forall_lt_succ_of h208 chunk_2456
  have h210 : ∀ c, c < 210 → SegP4 c := forall_lt_succ_of h209 chunk_2458
  have h211 : ∀ c, c < 211 → SegP4 c := forall_lt_succ_of h210 chunk_2460
  have h212 : ∀ c, c < 212 → SegP4 c := forall_lt_succ_of h211 chunk_2462
  have h213 : ∀ c, c < 213 → SegP4 c := forall_lt_succ_of h212 chunk_2464
  have h214 : ∀ c, c < 214 → SegP4 c := forall_lt_succ_of h213 chunk_2466
  have h215 : ∀ c, c < 215 → SegP4 c := forall_lt_succ_of h214 chunk_2468
  have h216 : ∀ c, c < 216 → SegP4 c := forall_lt_succ_of h215 chunk_2470
  have h217 : ∀ c, c < 217 → SegP4 c := forall_lt_succ_of h216 chunk_2472
  have h218 : ∀ c, c < 218 → SegP4 c := forall_lt_succ_of h217 chunk_2474
  have h219 : ∀ c, c < 219 → SegP4 c := forall_lt_succ_of h218 chunk_2476
  have h220 : ∀ c, c < 220 → SegP4 c := forall_lt_succ_of h219 chunk_2478
  have h221 : ∀ c, c < 221 → SegP4 c := forall_lt_succ_of h220 chunk_2480
  have h222 : ∀ c, c < 222 → SegP4 c := forall_lt_succ_of h221 chunk_2482
  have h223 : ∀ c, c < 223 → SegP4 c := forall_lt_succ_of h222 chunk_2484
  have h224 : ∀ c, c < 224 → SegP4 c := forall_lt_succ_of h223 chunk_2486
  have h225 : ∀ c, c < 225 → SegP4 c := forall_lt_succ_of h224 chunk_2488
  have h226 : ∀ c, c < 226 → SegP4 c := forall_lt_succ_of h225 chunk_2490
  have h227 : ∀ c, c < 227 → SegP4 c := forall_lt_succ_of h226 chunk_2492
  have h228 : ∀ c, c < 228 → SegP4 c := forall_lt_succ_of h227 chunk_2494
  have h229 : ∀ c, c < 229 → SegP4 c := forall_lt_succ_of h228 chunk_2496
  have h230 : ∀ c, c < 230 → SegP4 c := forall_lt_succ_of h229 chunk_2498
  have h231 : ∀ c, c < 231 → SegP4 c := forall_lt_succ_of h230 chunk_2500
  have h232 : ∀ c, c < 232 → SegP4 c := forall_lt_succ_of h231 chunk_2502
  have h233 : ∀ c, c < 233 → SegP4 c := forall_lt_succ_of h232 chunk_2504
  have h234 : ∀ c, c < 234 → SegP4 c := forall_lt_succ_of h233 chunk_2506
  have h235 : ∀ c, c < 235 → SegP4 c := forall_lt_succ_of h234 chunk_2508
  have h236 : ∀ c, c < 236 → SegP4 c := forall_lt_succ_of h235 chunk_2510
  have h237 : ∀ c, c < 237 → SegP4 c := forall_lt_succ_of h236 chunk_2512
  have h238 : ∀ c, c < 238 → SegP4 c := forall_lt_succ_of h237 chunk_2514
  have h239 : ∀ c, c < 239 → SegP4 c := forall_lt_succ_of h238 chunk_2516
  have h240 : ∀ c, c < 240 → SegP4 c := forall_lt_succ_of h239 chunk_2518
  have h241 : ∀ c, c < 241 → SegP4 c := forall_lt_succ_of h240 chunk_2520
  have h242 : ∀ c, c < 242 → SegP4 c := forall_lt_succ_of h241 chunk_2522
  have h243 : ∀ c, c < 243 → SegP4 c := forall_lt_succ_of h242 chunk_2524
  have h244 : ∀ c, c < 244 → SegP4 c := forall_lt_succ_of h243 chunk_2526
  have h245 : ∀ c, c < 245 → SegP4 c := forall_lt_succ_of h244 chunk_2528
  have h246 : ∀ c, c < 246 → SegP4 c := forall_lt_succ_of h245 chunk_2530
  have h247 : ∀ c, c < 247 → SegP4 c := forall_lt_succ_of h246 chunk_2532
  have h248 : ∀ c, c < 248 → SegP4 c := forall_lt_succ_of h247 chunk_2534
  have h249 : ∀ c, c < 249 → SegP4 c := forall_lt_succ_of h248 chunk_2536
  have h250 : ∀ c, c < 250 → SegP4 c := forall_lt_succ_of h249 chunk_2538
  have h251 : ∀ c, c < 251 → SegP4 c := forall_lt_succ_of h250 chunk_2540
  have h252 : ∀ c, c < 252 → SegP4 c := forall_lt_succ_of h251 chunk_2542
  have h253 : ∀ c, c < 253 → SegP4 c := forall_lt_succ_of h252 chunk_2544
  have h254 : ∀ c, c < 254 → SegP4 c := forall_lt_succ_of h253 chunk_2546
  have h255 : ∀ c, c < 255 → SegP4 c := forall_lt_succ_of h254 chunk_2548
  have h256 : ∀ c, c < 256 → SegP4 c := forall_lt_succ_of h255 chunk_2550
  exact h256

private theorem seg4ChunksBefore384 : ∀ c, c < 384 → SegP4 c := by
  have h256 := seg4ChunksBefore256
  have h257 : ∀ c, c < 257 → SegP4 c := forall_lt_succ_of h256 chunk_2552
  have h258 : ∀ c, c < 258 → SegP4 c := forall_lt_succ_of h257 chunk_2554
  have h259 : ∀ c, c < 259 → SegP4 c := forall_lt_succ_of h258 chunk_2556
  have h260 : ∀ c, c < 260 → SegP4 c := forall_lt_succ_of h259 chunk_2558
  have h261 : ∀ c, c < 261 → SegP4 c := forall_lt_succ_of h260 chunk_2560
  have h262 : ∀ c, c < 262 → SegP4 c := forall_lt_succ_of h261 chunk_2562
  have h263 : ∀ c, c < 263 → SegP4 c := forall_lt_succ_of h262 chunk_2564
  have h264 : ∀ c, c < 264 → SegP4 c := forall_lt_succ_of h263 chunk_2566
  have h265 : ∀ c, c < 265 → SegP4 c := forall_lt_succ_of h264 chunk_2568
  have h266 : ∀ c, c < 266 → SegP4 c := forall_lt_succ_of h265 chunk_2570
  have h267 : ∀ c, c < 267 → SegP4 c := forall_lt_succ_of h266 chunk_2572
  have h268 : ∀ c, c < 268 → SegP4 c := forall_lt_succ_of h267 chunk_2574
  have h269 : ∀ c, c < 269 → SegP4 c := forall_lt_succ_of h268 chunk_2576
  have h270 : ∀ c, c < 270 → SegP4 c := forall_lt_succ_of h269 chunk_2578
  have h271 : ∀ c, c < 271 → SegP4 c := forall_lt_succ_of h270 chunk_2580
  have h272 : ∀ c, c < 272 → SegP4 c := forall_lt_succ_of h271 chunk_2582
  have h273 : ∀ c, c < 273 → SegP4 c := forall_lt_succ_of h272 chunk_2584
  have h274 : ∀ c, c < 274 → SegP4 c := forall_lt_succ_of h273 chunk_2586
  have h275 : ∀ c, c < 275 → SegP4 c := forall_lt_succ_of h274 chunk_2588
  have h276 : ∀ c, c < 276 → SegP4 c := forall_lt_succ_of h275 chunk_2590
  have h277 : ∀ c, c < 277 → SegP4 c := forall_lt_succ_of h276 chunk_2592
  have h278 : ∀ c, c < 278 → SegP4 c := forall_lt_succ_of h277 chunk_2594
  have h279 : ∀ c, c < 279 → SegP4 c := forall_lt_succ_of h278 chunk_2596
  have h280 : ∀ c, c < 280 → SegP4 c := forall_lt_succ_of h279 chunk_2598
  have h281 : ∀ c, c < 281 → SegP4 c := forall_lt_succ_of h280 chunk_2600
  have h282 : ∀ c, c < 282 → SegP4 c := forall_lt_succ_of h281 chunk_2602
  have h283 : ∀ c, c < 283 → SegP4 c := forall_lt_succ_of h282 chunk_2604
  have h284 : ∀ c, c < 284 → SegP4 c := forall_lt_succ_of h283 chunk_2606
  have h285 : ∀ c, c < 285 → SegP4 c := forall_lt_succ_of h284 chunk_2608
  have h286 : ∀ c, c < 286 → SegP4 c := forall_lt_succ_of h285 chunk_2610
  have h287 : ∀ c, c < 287 → SegP4 c := forall_lt_succ_of h286 chunk_2612
  have h288 : ∀ c, c < 288 → SegP4 c := forall_lt_succ_of h287 chunk_2614
  have h289 : ∀ c, c < 289 → SegP4 c := forall_lt_succ_of h288 chunk_2616
  have h290 : ∀ c, c < 290 → SegP4 c := forall_lt_succ_of h289 chunk_2618
  have h291 : ∀ c, c < 291 → SegP4 c := forall_lt_succ_of h290 chunk_2620
  have h292 : ∀ c, c < 292 → SegP4 c := forall_lt_succ_of h291 chunk_2622
  have h293 : ∀ c, c < 293 → SegP4 c := forall_lt_succ_of h292 chunk_2624
  have h294 : ∀ c, c < 294 → SegP4 c := forall_lt_succ_of h293 chunk_2626
  have h295 : ∀ c, c < 295 → SegP4 c := forall_lt_succ_of h294 chunk_2628
  have h296 : ∀ c, c < 296 → SegP4 c := forall_lt_succ_of h295 chunk_2630
  have h297 : ∀ c, c < 297 → SegP4 c := forall_lt_succ_of h296 chunk_2632
  have h298 : ∀ c, c < 298 → SegP4 c := forall_lt_succ_of h297 chunk_2634
  have h299 : ∀ c, c < 299 → SegP4 c := forall_lt_succ_of h298 chunk_2636
  have h300 : ∀ c, c < 300 → SegP4 c := forall_lt_succ_of h299 chunk_2638
  have h301 : ∀ c, c < 301 → SegP4 c := forall_lt_succ_of h300 chunk_2640
  have h302 : ∀ c, c < 302 → SegP4 c := forall_lt_succ_of h301 chunk_2642
  have h303 : ∀ c, c < 303 → SegP4 c := forall_lt_succ_of h302 chunk_2644
  have h304 : ∀ c, c < 304 → SegP4 c := forall_lt_succ_of h303 chunk_2646
  have h305 : ∀ c, c < 305 → SegP4 c := forall_lt_succ_of h304 chunk_2648
  have h306 : ∀ c, c < 306 → SegP4 c := forall_lt_succ_of h305 chunk_2650
  have h307 : ∀ c, c < 307 → SegP4 c := forall_lt_succ_of h306 chunk_2652
  have h308 : ∀ c, c < 308 → SegP4 c := forall_lt_succ_of h307 chunk_2654
  have h309 : ∀ c, c < 309 → SegP4 c := forall_lt_succ_of h308 chunk_2656
  have h310 : ∀ c, c < 310 → SegP4 c := forall_lt_succ_of h309 chunk_2658
  have h311 : ∀ c, c < 311 → SegP4 c := forall_lt_succ_of h310 chunk_2660
  have h312 : ∀ c, c < 312 → SegP4 c := forall_lt_succ_of h311 chunk_2662
  have h313 : ∀ c, c < 313 → SegP4 c := forall_lt_succ_of h312 chunk_2664
  have h314 : ∀ c, c < 314 → SegP4 c := forall_lt_succ_of h313 chunk_2666
  have h315 : ∀ c, c < 315 → SegP4 c := forall_lt_succ_of h314 chunk_2668
  have h316 : ∀ c, c < 316 → SegP4 c := forall_lt_succ_of h315 chunk_2670
  have h317 : ∀ c, c < 317 → SegP4 c := forall_lt_succ_of h316 chunk_2672
  have h318 : ∀ c, c < 318 → SegP4 c := forall_lt_succ_of h317 chunk_2674
  have h319 : ∀ c, c < 319 → SegP4 c := forall_lt_succ_of h318 chunk_2676
  have h320 : ∀ c, c < 320 → SegP4 c := forall_lt_succ_of h319 chunk_2678
  have h321 : ∀ c, c < 321 → SegP4 c := forall_lt_succ_of h320 chunk_2680
  have h322 : ∀ c, c < 322 → SegP4 c := forall_lt_succ_of h321 chunk_2682
  have h323 : ∀ c, c < 323 → SegP4 c := forall_lt_succ_of h322 chunk_2684
  have h324 : ∀ c, c < 324 → SegP4 c := forall_lt_succ_of h323 chunk_2686
  have h325 : ∀ c, c < 325 → SegP4 c := forall_lt_succ_of h324 chunk_2688
  have h326 : ∀ c, c < 326 → SegP4 c := forall_lt_succ_of h325 chunk_2690
  have h327 : ∀ c, c < 327 → SegP4 c := forall_lt_succ_of h326 chunk_2692
  have h328 : ∀ c, c < 328 → SegP4 c := forall_lt_succ_of h327 chunk_2694
  have h329 : ∀ c, c < 329 → SegP4 c := forall_lt_succ_of h328 chunk_2696
  have h330 : ∀ c, c < 330 → SegP4 c := forall_lt_succ_of h329 chunk_2698
  have h331 : ∀ c, c < 331 → SegP4 c := forall_lt_succ_of h330 chunk_2700
  have h332 : ∀ c, c < 332 → SegP4 c := forall_lt_succ_of h331 chunk_2702
  have h333 : ∀ c, c < 333 → SegP4 c := forall_lt_succ_of h332 chunk_2704
  have h334 : ∀ c, c < 334 → SegP4 c := forall_lt_succ_of h333 chunk_2706
  have h335 : ∀ c, c < 335 → SegP4 c := forall_lt_succ_of h334 chunk_2708
  have h336 : ∀ c, c < 336 → SegP4 c := forall_lt_succ_of h335 chunk_2710
  have h337 : ∀ c, c < 337 → SegP4 c := forall_lt_succ_of h336 chunk_2712
  have h338 : ∀ c, c < 338 → SegP4 c := forall_lt_succ_of h337 chunk_2714
  have h339 : ∀ c, c < 339 → SegP4 c := forall_lt_succ_of h338 chunk_2716
  have h340 : ∀ c, c < 340 → SegP4 c := forall_lt_succ_of h339 chunk_2718
  have h341 : ∀ c, c < 341 → SegP4 c := forall_lt_succ_of h340 chunk_2720
  have h342 : ∀ c, c < 342 → SegP4 c := forall_lt_succ_of h341 chunk_2722
  have h343 : ∀ c, c < 343 → SegP4 c := forall_lt_succ_of h342 chunk_2724
  have h344 : ∀ c, c < 344 → SegP4 c := forall_lt_succ_of h343 chunk_2726
  have h345 : ∀ c, c < 345 → SegP4 c := forall_lt_succ_of h344 chunk_2728
  have h346 : ∀ c, c < 346 → SegP4 c := forall_lt_succ_of h345 chunk_2730
  have h347 : ∀ c, c < 347 → SegP4 c := forall_lt_succ_of h346 chunk_2732
  have h348 : ∀ c, c < 348 → SegP4 c := forall_lt_succ_of h347 chunk_2734
  have h349 : ∀ c, c < 349 → SegP4 c := forall_lt_succ_of h348 chunk_2736
  have h350 : ∀ c, c < 350 → SegP4 c := forall_lt_succ_of h349 chunk_2738
  have h351 : ∀ c, c < 351 → SegP4 c := forall_lt_succ_of h350 chunk_2740
  have h352 : ∀ c, c < 352 → SegP4 c := forall_lt_succ_of h351 chunk_2742
  have h353 : ∀ c, c < 353 → SegP4 c := forall_lt_succ_of h352 chunk_2744
  have h354 : ∀ c, c < 354 → SegP4 c := forall_lt_succ_of h353 chunk_2746
  have h355 : ∀ c, c < 355 → SegP4 c := forall_lt_succ_of h354 chunk_2748
  have h356 : ∀ c, c < 356 → SegP4 c := forall_lt_succ_of h355 chunk_2750
  have h357 : ∀ c, c < 357 → SegP4 c := forall_lt_succ_of h356 chunk_2752
  have h358 : ∀ c, c < 358 → SegP4 c := forall_lt_succ_of h357 chunk_2754
  have h359 : ∀ c, c < 359 → SegP4 c := forall_lt_succ_of h358 chunk_2756
  have h360 : ∀ c, c < 360 → SegP4 c := forall_lt_succ_of h359 chunk_2758
  have h361 : ∀ c, c < 361 → SegP4 c := forall_lt_succ_of h360 chunk_2760
  have h362 : ∀ c, c < 362 → SegP4 c := forall_lt_succ_of h361 chunk_2762
  have h363 : ∀ c, c < 363 → SegP4 c := forall_lt_succ_of h362 chunk_2764
  have h364 : ∀ c, c < 364 → SegP4 c := forall_lt_succ_of h363 chunk_2766
  have h365 : ∀ c, c < 365 → SegP4 c := forall_lt_succ_of h364 chunk_2768
  have h366 : ∀ c, c < 366 → SegP4 c := forall_lt_succ_of h365 chunk_2770
  have h367 : ∀ c, c < 367 → SegP4 c := forall_lt_succ_of h366 chunk_2772
  have h368 : ∀ c, c < 368 → SegP4 c := forall_lt_succ_of h367 chunk_2774
  have h369 : ∀ c, c < 369 → SegP4 c := forall_lt_succ_of h368 chunk_2776
  have h370 : ∀ c, c < 370 → SegP4 c := forall_lt_succ_of h369 chunk_2778
  have h371 : ∀ c, c < 371 → SegP4 c := forall_lt_succ_of h370 chunk_2780
  have h372 : ∀ c, c < 372 → SegP4 c := forall_lt_succ_of h371 chunk_2782
  have h373 : ∀ c, c < 373 → SegP4 c := forall_lt_succ_of h372 chunk_2784
  have h374 : ∀ c, c < 374 → SegP4 c := forall_lt_succ_of h373 chunk_2786
  have h375 : ∀ c, c < 375 → SegP4 c := forall_lt_succ_of h374 chunk_2788
  have h376 : ∀ c, c < 376 → SegP4 c := forall_lt_succ_of h375 chunk_2790
  have h377 : ∀ c, c < 377 → SegP4 c := forall_lt_succ_of h376 chunk_2792
  have h378 : ∀ c, c < 378 → SegP4 c := forall_lt_succ_of h377 chunk_2794
  have h379 : ∀ c, c < 379 → SegP4 c := forall_lt_succ_of h378 chunk_2796
  have h380 : ∀ c, c < 380 → SegP4 c := forall_lt_succ_of h379 chunk_2798
  have h381 : ∀ c, c < 381 → SegP4 c := forall_lt_succ_of h380 chunk_2800
  have h382 : ∀ c, c < 382 → SegP4 c := forall_lt_succ_of h381 chunk_2802
  have h383 : ∀ c, c < 383 → SegP4 c := forall_lt_succ_of h382 chunk_2804
  have h384 : ∀ c, c < 384 → SegP4 c := forall_lt_succ_of h383 chunk_2806
  exact h384

private theorem seg4ChunksBefore512 : ∀ c, c < 512 → SegP4 c := by
  have h384 := seg4ChunksBefore384
  have h385 : ∀ c, c < 385 → SegP4 c := forall_lt_succ_of h384 chunk_2808
  have h386 : ∀ c, c < 386 → SegP4 c := forall_lt_succ_of h385 chunk_2810
  have h387 : ∀ c, c < 387 → SegP4 c := forall_lt_succ_of h386 chunk_2812
  have h388 : ∀ c, c < 388 → SegP4 c := forall_lt_succ_of h387 chunk_2814
  have h389 : ∀ c, c < 389 → SegP4 c := forall_lt_succ_of h388 chunk_2816
  have h390 : ∀ c, c < 390 → SegP4 c := forall_lt_succ_of h389 chunk_2818
  have h391 : ∀ c, c < 391 → SegP4 c := forall_lt_succ_of h390 chunk_2820
  have h392 : ∀ c, c < 392 → SegP4 c := forall_lt_succ_of h391 chunk_2822
  have h393 : ∀ c, c < 393 → SegP4 c := forall_lt_succ_of h392 chunk_2824
  have h394 : ∀ c, c < 394 → SegP4 c := forall_lt_succ_of h393 chunk_2826
  have h395 : ∀ c, c < 395 → SegP4 c := forall_lt_succ_of h394 chunk_2828
  have h396 : ∀ c, c < 396 → SegP4 c := forall_lt_succ_of h395 chunk_2830
  have h397 : ∀ c, c < 397 → SegP4 c := forall_lt_succ_of h396 chunk_2832
  have h398 : ∀ c, c < 398 → SegP4 c := forall_lt_succ_of h397 chunk_2834
  have h399 : ∀ c, c < 399 → SegP4 c := forall_lt_succ_of h398 chunk_2836
  have h400 : ∀ c, c < 400 → SegP4 c := forall_lt_succ_of h399 chunk_2838
  have h401 : ∀ c, c < 401 → SegP4 c := forall_lt_succ_of h400 chunk_2840
  have h402 : ∀ c, c < 402 → SegP4 c := forall_lt_succ_of h401 chunk_2842
  have h403 : ∀ c, c < 403 → SegP4 c := forall_lt_succ_of h402 chunk_2844
  have h404 : ∀ c, c < 404 → SegP4 c := forall_lt_succ_of h403 chunk_2846
  have h405 : ∀ c, c < 405 → SegP4 c := forall_lt_succ_of h404 chunk_2848
  have h406 : ∀ c, c < 406 → SegP4 c := forall_lt_succ_of h405 chunk_2850
  have h407 : ∀ c, c < 407 → SegP4 c := forall_lt_succ_of h406 chunk_2852
  have h408 : ∀ c, c < 408 → SegP4 c := forall_lt_succ_of h407 chunk_2854
  have h409 : ∀ c, c < 409 → SegP4 c := forall_lt_succ_of h408 chunk_2856
  have h410 : ∀ c, c < 410 → SegP4 c := forall_lt_succ_of h409 chunk_2858
  have h411 : ∀ c, c < 411 → SegP4 c := forall_lt_succ_of h410 chunk_2860
  have h412 : ∀ c, c < 412 → SegP4 c := forall_lt_succ_of h411 chunk_2862
  have h413 : ∀ c, c < 413 → SegP4 c := forall_lt_succ_of h412 chunk_2864
  have h414 : ∀ c, c < 414 → SegP4 c := forall_lt_succ_of h413 chunk_2866
  have h415 : ∀ c, c < 415 → SegP4 c := forall_lt_succ_of h414 chunk_2868
  have h416 : ∀ c, c < 416 → SegP4 c := forall_lt_succ_of h415 chunk_2870
  have h417 : ∀ c, c < 417 → SegP4 c := forall_lt_succ_of h416 chunk_2872
  have h418 : ∀ c, c < 418 → SegP4 c := forall_lt_succ_of h417 chunk_2874
  have h419 : ∀ c, c < 419 → SegP4 c := forall_lt_succ_of h418 chunk_2876
  have h420 : ∀ c, c < 420 → SegP4 c := forall_lt_succ_of h419 chunk_2878
  have h421 : ∀ c, c < 421 → SegP4 c := forall_lt_succ_of h420 chunk_2880
  have h422 : ∀ c, c < 422 → SegP4 c := forall_lt_succ_of h421 chunk_2882
  have h423 : ∀ c, c < 423 → SegP4 c := forall_lt_succ_of h422 chunk_2884
  have h424 : ∀ c, c < 424 → SegP4 c := forall_lt_succ_of h423 chunk_2886
  have h425 : ∀ c, c < 425 → SegP4 c := forall_lt_succ_of h424 chunk_2888
  have h426 : ∀ c, c < 426 → SegP4 c := forall_lt_succ_of h425 chunk_2890
  have h427 : ∀ c, c < 427 → SegP4 c := forall_lt_succ_of h426 chunk_2892
  have h428 : ∀ c, c < 428 → SegP4 c := forall_lt_succ_of h427 chunk_2894
  have h429 : ∀ c, c < 429 → SegP4 c := forall_lt_succ_of h428 chunk_2896
  have h430 : ∀ c, c < 430 → SegP4 c := forall_lt_succ_of h429 chunk_2898
  have h431 : ∀ c, c < 431 → SegP4 c := forall_lt_succ_of h430 chunk_2900
  have h432 : ∀ c, c < 432 → SegP4 c := forall_lt_succ_of h431 chunk_2902
  have h433 : ∀ c, c < 433 → SegP4 c := forall_lt_succ_of h432 chunk_2904
  have h434 : ∀ c, c < 434 → SegP4 c := forall_lt_succ_of h433 chunk_2906
  have h435 : ∀ c, c < 435 → SegP4 c := forall_lt_succ_of h434 chunk_2908
  have h436 : ∀ c, c < 436 → SegP4 c := forall_lt_succ_of h435 chunk_2910
  have h437 : ∀ c, c < 437 → SegP4 c := forall_lt_succ_of h436 chunk_2912
  have h438 : ∀ c, c < 438 → SegP4 c := forall_lt_succ_of h437 chunk_2914
  have h439 : ∀ c, c < 439 → SegP4 c := forall_lt_succ_of h438 chunk_2916
  have h440 : ∀ c, c < 440 → SegP4 c := forall_lt_succ_of h439 chunk_2918
  have h441 : ∀ c, c < 441 → SegP4 c := forall_lt_succ_of h440 chunk_2920
  have h442 : ∀ c, c < 442 → SegP4 c := forall_lt_succ_of h441 chunk_2922
  have h443 : ∀ c, c < 443 → SegP4 c := forall_lt_succ_of h442 chunk_2924
  have h444 : ∀ c, c < 444 → SegP4 c := forall_lt_succ_of h443 chunk_2926
  have h445 : ∀ c, c < 445 → SegP4 c := forall_lt_succ_of h444 chunk_2928
  have h446 : ∀ c, c < 446 → SegP4 c := forall_lt_succ_of h445 chunk_2930
  have h447 : ∀ c, c < 447 → SegP4 c := forall_lt_succ_of h446 chunk_2932
  have h448 : ∀ c, c < 448 → SegP4 c := forall_lt_succ_of h447 chunk_2934
  have h449 : ∀ c, c < 449 → SegP4 c := forall_lt_succ_of h448 chunk_2936
  have h450 : ∀ c, c < 450 → SegP4 c := forall_lt_succ_of h449 chunk_2938
  have h451 : ∀ c, c < 451 → SegP4 c := forall_lt_succ_of h450 chunk_2940
  have h452 : ∀ c, c < 452 → SegP4 c := forall_lt_succ_of h451 chunk_2942
  have h453 : ∀ c, c < 453 → SegP4 c := forall_lt_succ_of h452 chunk_2944
  have h454 : ∀ c, c < 454 → SegP4 c := forall_lt_succ_of h453 chunk_2946
  have h455 : ∀ c, c < 455 → SegP4 c := forall_lt_succ_of h454 chunk_2948
  have h456 : ∀ c, c < 456 → SegP4 c := forall_lt_succ_of h455 chunk_2950
  have h457 : ∀ c, c < 457 → SegP4 c := forall_lt_succ_of h456 chunk_2952
  have h458 : ∀ c, c < 458 → SegP4 c := forall_lt_succ_of h457 chunk_2954
  have h459 : ∀ c, c < 459 → SegP4 c := forall_lt_succ_of h458 chunk_2956
  have h460 : ∀ c, c < 460 → SegP4 c := forall_lt_succ_of h459 chunk_2958
  have h461 : ∀ c, c < 461 → SegP4 c := forall_lt_succ_of h460 chunk_2960
  have h462 : ∀ c, c < 462 → SegP4 c := forall_lt_succ_of h461 chunk_2962
  have h463 : ∀ c, c < 463 → SegP4 c := forall_lt_succ_of h462 chunk_2964
  have h464 : ∀ c, c < 464 → SegP4 c := forall_lt_succ_of h463 chunk_2966
  have h465 : ∀ c, c < 465 → SegP4 c := forall_lt_succ_of h464 chunk_2968
  have h466 : ∀ c, c < 466 → SegP4 c := forall_lt_succ_of h465 chunk_2970
  have h467 : ∀ c, c < 467 → SegP4 c := forall_lt_succ_of h466 chunk_2972
  have h468 : ∀ c, c < 468 → SegP4 c := forall_lt_succ_of h467 chunk_2974
  have h469 : ∀ c, c < 469 → SegP4 c := forall_lt_succ_of h468 chunk_2976
  have h470 : ∀ c, c < 470 → SegP4 c := forall_lt_succ_of h469 chunk_2978
  have h471 : ∀ c, c < 471 → SegP4 c := forall_lt_succ_of h470 chunk_2980
  have h472 : ∀ c, c < 472 → SegP4 c := forall_lt_succ_of h471 chunk_2982
  have h473 : ∀ c, c < 473 → SegP4 c := forall_lt_succ_of h472 chunk_2984
  have h474 : ∀ c, c < 474 → SegP4 c := forall_lt_succ_of h473 chunk_2986
  have h475 : ∀ c, c < 475 → SegP4 c := forall_lt_succ_of h474 chunk_2988
  have h476 : ∀ c, c < 476 → SegP4 c := forall_lt_succ_of h475 chunk_2990
  have h477 : ∀ c, c < 477 → SegP4 c := forall_lt_succ_of h476 chunk_2992
  have h478 : ∀ c, c < 478 → SegP4 c := forall_lt_succ_of h477 chunk_2994
  have h479 : ∀ c, c < 479 → SegP4 c := forall_lt_succ_of h478 chunk_2996
  have h480 : ∀ c, c < 480 → SegP4 c := forall_lt_succ_of h479 chunk_2998
  have h481 : ∀ c, c < 481 → SegP4 c := forall_lt_succ_of h480 chunk_3000
  have h482 : ∀ c, c < 482 → SegP4 c := forall_lt_succ_of h481 chunk_3002
  have h483 : ∀ c, c < 483 → SegP4 c := forall_lt_succ_of h482 chunk_3004
  have h484 : ∀ c, c < 484 → SegP4 c := forall_lt_succ_of h483 chunk_3006
  have h485 : ∀ c, c < 485 → SegP4 c := forall_lt_succ_of h484 chunk_3008
  have h486 : ∀ c, c < 486 → SegP4 c := forall_lt_succ_of h485 chunk_3010
  have h487 : ∀ c, c < 487 → SegP4 c := forall_lt_succ_of h486 chunk_3012
  have h488 : ∀ c, c < 488 → SegP4 c := forall_lt_succ_of h487 chunk_3014
  have h489 : ∀ c, c < 489 → SegP4 c := forall_lt_succ_of h488 chunk_3016
  have h490 : ∀ c, c < 490 → SegP4 c := forall_lt_succ_of h489 chunk_3018
  have h491 : ∀ c, c < 491 → SegP4 c := forall_lt_succ_of h490 chunk_3020
  have h492 : ∀ c, c < 492 → SegP4 c := forall_lt_succ_of h491 chunk_3022
  have h493 : ∀ c, c < 493 → SegP4 c := forall_lt_succ_of h492 chunk_3024
  have h494 : ∀ c, c < 494 → SegP4 c := forall_lt_succ_of h493 chunk_3026
  have h495 : ∀ c, c < 495 → SegP4 c := forall_lt_succ_of h494 chunk_3028
  have h496 : ∀ c, c < 496 → SegP4 c := forall_lt_succ_of h495 chunk_3030
  have h497 : ∀ c, c < 497 → SegP4 c := forall_lt_succ_of h496 chunk_3032
  have h498 : ∀ c, c < 498 → SegP4 c := forall_lt_succ_of h497 chunk_3034
  have h499 : ∀ c, c < 499 → SegP4 c := forall_lt_succ_of h498 chunk_3036
  have h500 : ∀ c, c < 500 → SegP4 c := forall_lt_succ_of h499 chunk_3038
  have h501 : ∀ c, c < 501 → SegP4 c := forall_lt_succ_of h500 chunk_3040
  have h502 : ∀ c, c < 502 → SegP4 c := forall_lt_succ_of h501 chunk_3042
  have h503 : ∀ c, c < 503 → SegP4 c := forall_lt_succ_of h502 chunk_3044
  have h504 : ∀ c, c < 504 → SegP4 c := forall_lt_succ_of h503 chunk_3046
  have h505 : ∀ c, c < 505 → SegP4 c := forall_lt_succ_of h504 chunk_3048
  have h506 : ∀ c, c < 506 → SegP4 c := forall_lt_succ_of h505 chunk_3050
  have h507 : ∀ c, c < 507 → SegP4 c := forall_lt_succ_of h506 chunk_3052
  have h508 : ∀ c, c < 508 → SegP4 c := forall_lt_succ_of h507 chunk_3054
  have h509 : ∀ c, c < 509 → SegP4 c := forall_lt_succ_of h508 chunk_3056
  have h510 : ∀ c, c < 510 → SegP4 c := forall_lt_succ_of h509 chunk_3058
  have h511 : ∀ c, c < 511 → SegP4 c := forall_lt_succ_of h510 chunk_3060
  have h512 : ∀ c, c < 512 → SegP4 c := forall_lt_succ_of h511 chunk_3062
  exact h512

private theorem seg4ChunksBefore640 : ∀ c, c < 640 → SegP4 c := by
  have h512 := seg4ChunksBefore512
  have h513 : ∀ c, c < 513 → SegP4 c := forall_lt_succ_of h512 chunk_3064
  have h514 : ∀ c, c < 514 → SegP4 c := forall_lt_succ_of h513 chunk_3066
  have h515 : ∀ c, c < 515 → SegP4 c := forall_lt_succ_of h514 chunk_3068
  have h516 : ∀ c, c < 516 → SegP4 c := forall_lt_succ_of h515 chunk_3070
  have h517 : ∀ c, c < 517 → SegP4 c := forall_lt_succ_of h516 chunk_3072
  have h518 : ∀ c, c < 518 → SegP4 c := forall_lt_succ_of h517 chunk_3074
  have h519 : ∀ c, c < 519 → SegP4 c := forall_lt_succ_of h518 chunk_3076
  have h520 : ∀ c, c < 520 → SegP4 c := forall_lt_succ_of h519 chunk_3078
  have h521 : ∀ c, c < 521 → SegP4 c := forall_lt_succ_of h520 chunk_3080
  have h522 : ∀ c, c < 522 → SegP4 c := forall_lt_succ_of h521 chunk_3082
  have h523 : ∀ c, c < 523 → SegP4 c := forall_lt_succ_of h522 chunk_3084
  have h524 : ∀ c, c < 524 → SegP4 c := forall_lt_succ_of h523 chunk_3086
  have h525 : ∀ c, c < 525 → SegP4 c := forall_lt_succ_of h524 chunk_3088
  have h526 : ∀ c, c < 526 → SegP4 c := forall_lt_succ_of h525 chunk_3090
  have h527 : ∀ c, c < 527 → SegP4 c := forall_lt_succ_of h526 chunk_3092
  have h528 : ∀ c, c < 528 → SegP4 c := forall_lt_succ_of h527 chunk_3094
  have h529 : ∀ c, c < 529 → SegP4 c := forall_lt_succ_of h528 chunk_3096
  have h530 : ∀ c, c < 530 → SegP4 c := forall_lt_succ_of h529 chunk_3098
  have h531 : ∀ c, c < 531 → SegP4 c := forall_lt_succ_of h530 chunk_3100
  have h532 : ∀ c, c < 532 → SegP4 c := forall_lt_succ_of h531 chunk_3102
  have h533 : ∀ c, c < 533 → SegP4 c := forall_lt_succ_of h532 chunk_3104
  have h534 : ∀ c, c < 534 → SegP4 c := forall_lt_succ_of h533 chunk_3106
  have h535 : ∀ c, c < 535 → SegP4 c := forall_lt_succ_of h534 chunk_3108
  have h536 : ∀ c, c < 536 → SegP4 c := forall_lt_succ_of h535 chunk_3110
  have h537 : ∀ c, c < 537 → SegP4 c := forall_lt_succ_of h536 chunk_3112
  have h538 : ∀ c, c < 538 → SegP4 c := forall_lt_succ_of h537 chunk_3114
  have h539 : ∀ c, c < 539 → SegP4 c := forall_lt_succ_of h538 chunk_3116
  have h540 : ∀ c, c < 540 → SegP4 c := forall_lt_succ_of h539 chunk_3118
  have h541 : ∀ c, c < 541 → SegP4 c := forall_lt_succ_of h540 chunk_3120
  have h542 : ∀ c, c < 542 → SegP4 c := forall_lt_succ_of h541 chunk_3122
  have h543 : ∀ c, c < 543 → SegP4 c := forall_lt_succ_of h542 chunk_3124
  have h544 : ∀ c, c < 544 → SegP4 c := forall_lt_succ_of h543 chunk_3126
  have h545 : ∀ c, c < 545 → SegP4 c := forall_lt_succ_of h544 chunk_3128
  have h546 : ∀ c, c < 546 → SegP4 c := forall_lt_succ_of h545 chunk_3130
  have h547 : ∀ c, c < 547 → SegP4 c := forall_lt_succ_of h546 chunk_3132
  have h548 : ∀ c, c < 548 → SegP4 c := forall_lt_succ_of h547 chunk_3134
  have h549 : ∀ c, c < 549 → SegP4 c := forall_lt_succ_of h548 chunk_3136
  have h550 : ∀ c, c < 550 → SegP4 c := forall_lt_succ_of h549 chunk_3138
  have h551 : ∀ c, c < 551 → SegP4 c := forall_lt_succ_of h550 chunk_3140
  have h552 : ∀ c, c < 552 → SegP4 c := forall_lt_succ_of h551 chunk_3142
  have h553 : ∀ c, c < 553 → SegP4 c := forall_lt_succ_of h552 chunk_3144
  have h554 : ∀ c, c < 554 → SegP4 c := forall_lt_succ_of h553 chunk_3146
  have h555 : ∀ c, c < 555 → SegP4 c := forall_lt_succ_of h554 chunk_3148
  have h556 : ∀ c, c < 556 → SegP4 c := forall_lt_succ_of h555 chunk_3150
  have h557 : ∀ c, c < 557 → SegP4 c := forall_lt_succ_of h556 chunk_3152
  have h558 : ∀ c, c < 558 → SegP4 c := forall_lt_succ_of h557 chunk_3154
  have h559 : ∀ c, c < 559 → SegP4 c := forall_lt_succ_of h558 chunk_3156
  have h560 : ∀ c, c < 560 → SegP4 c := forall_lt_succ_of h559 chunk_3158
  have h561 : ∀ c, c < 561 → SegP4 c := forall_lt_succ_of h560 chunk_3160
  have h562 : ∀ c, c < 562 → SegP4 c := forall_lt_succ_of h561 chunk_3162
  have h563 : ∀ c, c < 563 → SegP4 c := forall_lt_succ_of h562 chunk_3164
  have h564 : ∀ c, c < 564 → SegP4 c := forall_lt_succ_of h563 chunk_3166
  have h565 : ∀ c, c < 565 → SegP4 c := forall_lt_succ_of h564 chunk_3168
  have h566 : ∀ c, c < 566 → SegP4 c := forall_lt_succ_of h565 chunk_3170
  have h567 : ∀ c, c < 567 → SegP4 c := forall_lt_succ_of h566 chunk_3172
  have h568 : ∀ c, c < 568 → SegP4 c := forall_lt_succ_of h567 chunk_3174
  have h569 : ∀ c, c < 569 → SegP4 c := forall_lt_succ_of h568 chunk_3176
  have h570 : ∀ c, c < 570 → SegP4 c := forall_lt_succ_of h569 chunk_3178
  have h571 : ∀ c, c < 571 → SegP4 c := forall_lt_succ_of h570 chunk_3180
  have h572 : ∀ c, c < 572 → SegP4 c := forall_lt_succ_of h571 chunk_3182
  have h573 : ∀ c, c < 573 → SegP4 c := forall_lt_succ_of h572 chunk_3184
  have h574 : ∀ c, c < 574 → SegP4 c := forall_lt_succ_of h573 chunk_3186
  have h575 : ∀ c, c < 575 → SegP4 c := forall_lt_succ_of h574 chunk_3188
  have h576 : ∀ c, c < 576 → SegP4 c := forall_lt_succ_of h575 chunk_3190
  have h577 : ∀ c, c < 577 → SegP4 c := forall_lt_succ_of h576 chunk_3192
  have h578 : ∀ c, c < 578 → SegP4 c := forall_lt_succ_of h577 chunk_3194
  have h579 : ∀ c, c < 579 → SegP4 c := forall_lt_succ_of h578 chunk_3196
  have h580 : ∀ c, c < 580 → SegP4 c := forall_lt_succ_of h579 chunk_3198
  have h581 : ∀ c, c < 581 → SegP4 c := forall_lt_succ_of h580 chunk_3200
  have h582 : ∀ c, c < 582 → SegP4 c := forall_lt_succ_of h581 chunk_3202
  have h583 : ∀ c, c < 583 → SegP4 c := forall_lt_succ_of h582 chunk_3204
  have h584 : ∀ c, c < 584 → SegP4 c := forall_lt_succ_of h583 chunk_3206
  have h585 : ∀ c, c < 585 → SegP4 c := forall_lt_succ_of h584 chunk_3208
  have h586 : ∀ c, c < 586 → SegP4 c := forall_lt_succ_of h585 chunk_3210
  have h587 : ∀ c, c < 587 → SegP4 c := forall_lt_succ_of h586 chunk_3212
  have h588 : ∀ c, c < 588 → SegP4 c := forall_lt_succ_of h587 chunk_3214
  have h589 : ∀ c, c < 589 → SegP4 c := forall_lt_succ_of h588 chunk_3216
  have h590 : ∀ c, c < 590 → SegP4 c := forall_lt_succ_of h589 chunk_3218
  have h591 : ∀ c, c < 591 → SegP4 c := forall_lt_succ_of h590 chunk_3220
  have h592 : ∀ c, c < 592 → SegP4 c := forall_lt_succ_of h591 chunk_3222
  have h593 : ∀ c, c < 593 → SegP4 c := forall_lt_succ_of h592 chunk_3224
  have h594 : ∀ c, c < 594 → SegP4 c := forall_lt_succ_of h593 chunk_3226
  have h595 : ∀ c, c < 595 → SegP4 c := forall_lt_succ_of h594 chunk_3228
  have h596 : ∀ c, c < 596 → SegP4 c := forall_lt_succ_of h595 chunk_3230
  have h597 : ∀ c, c < 597 → SegP4 c := forall_lt_succ_of h596 chunk_3232
  have h598 : ∀ c, c < 598 → SegP4 c := forall_lt_succ_of h597 chunk_3234
  have h599 : ∀ c, c < 599 → SegP4 c := forall_lt_succ_of h598 chunk_3236
  have h600 : ∀ c, c < 600 → SegP4 c := forall_lt_succ_of h599 chunk_3238
  have h601 : ∀ c, c < 601 → SegP4 c := forall_lt_succ_of h600 chunk_3240
  have h602 : ∀ c, c < 602 → SegP4 c := forall_lt_succ_of h601 chunk_3242
  have h603 : ∀ c, c < 603 → SegP4 c := forall_lt_succ_of h602 chunk_3244
  have h604 : ∀ c, c < 604 → SegP4 c := forall_lt_succ_of h603 chunk_3246
  have h605 : ∀ c, c < 605 → SegP4 c := forall_lt_succ_of h604 chunk_3248
  have h606 : ∀ c, c < 606 → SegP4 c := forall_lt_succ_of h605 chunk_3250
  have h607 : ∀ c, c < 607 → SegP4 c := forall_lt_succ_of h606 chunk_3252
  have h608 : ∀ c, c < 608 → SegP4 c := forall_lt_succ_of h607 chunk_3254
  have h609 : ∀ c, c < 609 → SegP4 c := forall_lt_succ_of h608 chunk_3256
  have h610 : ∀ c, c < 610 → SegP4 c := forall_lt_succ_of h609 chunk_3258
  have h611 : ∀ c, c < 611 → SegP4 c := forall_lt_succ_of h610 chunk_3260
  have h612 : ∀ c, c < 612 → SegP4 c := forall_lt_succ_of h611 chunk_3262
  have h613 : ∀ c, c < 613 → SegP4 c := forall_lt_succ_of h612 chunk_3264
  have h614 : ∀ c, c < 614 → SegP4 c := forall_lt_succ_of h613 chunk_3266
  have h615 : ∀ c, c < 615 → SegP4 c := forall_lt_succ_of h614 chunk_3268
  have h616 : ∀ c, c < 616 → SegP4 c := forall_lt_succ_of h615 chunk_3270
  have h617 : ∀ c, c < 617 → SegP4 c := forall_lt_succ_of h616 chunk_3272
  have h618 : ∀ c, c < 618 → SegP4 c := forall_lt_succ_of h617 chunk_3274
  have h619 : ∀ c, c < 619 → SegP4 c := forall_lt_succ_of h618 chunk_3276
  have h620 : ∀ c, c < 620 → SegP4 c := forall_lt_succ_of h619 chunk_3278
  have h621 : ∀ c, c < 621 → SegP4 c := forall_lt_succ_of h620 chunk_3280
  have h622 : ∀ c, c < 622 → SegP4 c := forall_lt_succ_of h621 chunk_3282
  have h623 : ∀ c, c < 623 → SegP4 c := forall_lt_succ_of h622 chunk_3284
  have h624 : ∀ c, c < 624 → SegP4 c := forall_lt_succ_of h623 chunk_3286
  have h625 : ∀ c, c < 625 → SegP4 c := forall_lt_succ_of h624 chunk_3288
  have h626 : ∀ c, c < 626 → SegP4 c := forall_lt_succ_of h625 chunk_3290
  have h627 : ∀ c, c < 627 → SegP4 c := forall_lt_succ_of h626 chunk_3292
  have h628 : ∀ c, c < 628 → SegP4 c := forall_lt_succ_of h627 chunk_3294
  have h629 : ∀ c, c < 629 → SegP4 c := forall_lt_succ_of h628 chunk_3296
  have h630 : ∀ c, c < 630 → SegP4 c := forall_lt_succ_of h629 chunk_3298
  have h631 : ∀ c, c < 631 → SegP4 c := forall_lt_succ_of h630 chunk_3300
  have h632 : ∀ c, c < 632 → SegP4 c := forall_lt_succ_of h631 chunk_3302
  have h633 : ∀ c, c < 633 → SegP4 c := forall_lt_succ_of h632 chunk_3304
  have h634 : ∀ c, c < 634 → SegP4 c := forall_lt_succ_of h633 chunk_3306
  have h635 : ∀ c, c < 635 → SegP4 c := forall_lt_succ_of h634 chunk_3308
  have h636 : ∀ c, c < 636 → SegP4 c := forall_lt_succ_of h635 chunk_3310
  have h637 : ∀ c, c < 637 → SegP4 c := forall_lt_succ_of h636 chunk_3312
  have h638 : ∀ c, c < 638 → SegP4 c := forall_lt_succ_of h637 chunk_3314
  have h639 : ∀ c, c < 639 → SegP4 c := forall_lt_succ_of h638 chunk_3316
  have h640 : ∀ c, c < 640 → SegP4 c := forall_lt_succ_of h639 chunk_3318
  exact h640

private theorem seg4ChunksBefore768 : ∀ c, c < 768 → SegP4 c := by
  have h640 := seg4ChunksBefore640
  have h641 : ∀ c, c < 641 → SegP4 c := forall_lt_succ_of h640 chunk_3320
  have h642 : ∀ c, c < 642 → SegP4 c := forall_lt_succ_of h641 chunk_3322
  have h643 : ∀ c, c < 643 → SegP4 c := forall_lt_succ_of h642 chunk_3324
  have h644 : ∀ c, c < 644 → SegP4 c := forall_lt_succ_of h643 chunk_3326
  have h645 : ∀ c, c < 645 → SegP4 c := forall_lt_succ_of h644 chunk_3328
  have h646 : ∀ c, c < 646 → SegP4 c := forall_lt_succ_of h645 chunk_3330
  have h647 : ∀ c, c < 647 → SegP4 c := forall_lt_succ_of h646 chunk_3332
  have h648 : ∀ c, c < 648 → SegP4 c := forall_lt_succ_of h647 chunk_3334
  have h649 : ∀ c, c < 649 → SegP4 c := forall_lt_succ_of h648 chunk_3336
  have h650 : ∀ c, c < 650 → SegP4 c := forall_lt_succ_of h649 chunk_3338
  have h651 : ∀ c, c < 651 → SegP4 c := forall_lt_succ_of h650 chunk_3340
  have h652 : ∀ c, c < 652 → SegP4 c := forall_lt_succ_of h651 chunk_3342
  have h653 : ∀ c, c < 653 → SegP4 c := forall_lt_succ_of h652 chunk_3344
  have h654 : ∀ c, c < 654 → SegP4 c := forall_lt_succ_of h653 chunk_3346
  have h655 : ∀ c, c < 655 → SegP4 c := forall_lt_succ_of h654 chunk_3348
  have h656 : ∀ c, c < 656 → SegP4 c := forall_lt_succ_of h655 chunk_3350
  have h657 : ∀ c, c < 657 → SegP4 c := forall_lt_succ_of h656 chunk_3352
  have h658 : ∀ c, c < 658 → SegP4 c := forall_lt_succ_of h657 chunk_3354
  have h659 : ∀ c, c < 659 → SegP4 c := forall_lt_succ_of h658 chunk_3356
  have h660 : ∀ c, c < 660 → SegP4 c := forall_lt_succ_of h659 chunk_3358
  have h661 : ∀ c, c < 661 → SegP4 c := forall_lt_succ_of h660 chunk_3360
  have h662 : ∀ c, c < 662 → SegP4 c := forall_lt_succ_of h661 chunk_3362
  have h663 : ∀ c, c < 663 → SegP4 c := forall_lt_succ_of h662 chunk_3364
  have h664 : ∀ c, c < 664 → SegP4 c := forall_lt_succ_of h663 chunk_3366
  have h665 : ∀ c, c < 665 → SegP4 c := forall_lt_succ_of h664 chunk_3368
  have h666 : ∀ c, c < 666 → SegP4 c := forall_lt_succ_of h665 chunk_3370
  have h667 : ∀ c, c < 667 → SegP4 c := forall_lt_succ_of h666 chunk_3372
  have h668 : ∀ c, c < 668 → SegP4 c := forall_lt_succ_of h667 chunk_3374
  have h669 : ∀ c, c < 669 → SegP4 c := forall_lt_succ_of h668 chunk_3376
  have h670 : ∀ c, c < 670 → SegP4 c := forall_lt_succ_of h669 chunk_3378
  have h671 : ∀ c, c < 671 → SegP4 c := forall_lt_succ_of h670 chunk_3380
  have h672 : ∀ c, c < 672 → SegP4 c := forall_lt_succ_of h671 chunk_3382
  have h673 : ∀ c, c < 673 → SegP4 c := forall_lt_succ_of h672 chunk_3384
  have h674 : ∀ c, c < 674 → SegP4 c := forall_lt_succ_of h673 chunk_3386
  have h675 : ∀ c, c < 675 → SegP4 c := forall_lt_succ_of h674 chunk_3388
  have h676 : ∀ c, c < 676 → SegP4 c := forall_lt_succ_of h675 chunk_3390
  have h677 : ∀ c, c < 677 → SegP4 c := forall_lt_succ_of h676 chunk_3392
  have h678 : ∀ c, c < 678 → SegP4 c := forall_lt_succ_of h677 chunk_3394
  have h679 : ∀ c, c < 679 → SegP4 c := forall_lt_succ_of h678 chunk_3396
  have h680 : ∀ c, c < 680 → SegP4 c := forall_lt_succ_of h679 chunk_3398
  have h681 : ∀ c, c < 681 → SegP4 c := forall_lt_succ_of h680 chunk_3400
  have h682 : ∀ c, c < 682 → SegP4 c := forall_lt_succ_of h681 chunk_3402
  have h683 : ∀ c, c < 683 → SegP4 c := forall_lt_succ_of h682 chunk_3404
  have h684 : ∀ c, c < 684 → SegP4 c := forall_lt_succ_of h683 chunk_3406
  have h685 : ∀ c, c < 685 → SegP4 c := forall_lt_succ_of h684 chunk_3408
  have h686 : ∀ c, c < 686 → SegP4 c := forall_lt_succ_of h685 chunk_3410
  have h687 : ∀ c, c < 687 → SegP4 c := forall_lt_succ_of h686 chunk_3412
  have h688 : ∀ c, c < 688 → SegP4 c := forall_lt_succ_of h687 chunk_3414
  have h689 : ∀ c, c < 689 → SegP4 c := forall_lt_succ_of h688 chunk_3416
  have h690 : ∀ c, c < 690 → SegP4 c := forall_lt_succ_of h689 chunk_3418
  have h691 : ∀ c, c < 691 → SegP4 c := forall_lt_succ_of h690 chunk_3420
  have h692 : ∀ c, c < 692 → SegP4 c := forall_lt_succ_of h691 chunk_3422
  have h693 : ∀ c, c < 693 → SegP4 c := forall_lt_succ_of h692 chunk_3424
  have h694 : ∀ c, c < 694 → SegP4 c := forall_lt_succ_of h693 chunk_3426
  have h695 : ∀ c, c < 695 → SegP4 c := forall_lt_succ_of h694 chunk_3428
  have h696 : ∀ c, c < 696 → SegP4 c := forall_lt_succ_of h695 chunk_3430
  have h697 : ∀ c, c < 697 → SegP4 c := forall_lt_succ_of h696 chunk_3432
  have h698 : ∀ c, c < 698 → SegP4 c := forall_lt_succ_of h697 chunk_3434
  have h699 : ∀ c, c < 699 → SegP4 c := forall_lt_succ_of h698 chunk_3436
  have h700 : ∀ c, c < 700 → SegP4 c := forall_lt_succ_of h699 chunk_3438
  have h701 : ∀ c, c < 701 → SegP4 c := forall_lt_succ_of h700 chunk_3440
  have h702 : ∀ c, c < 702 → SegP4 c := forall_lt_succ_of h701 chunk_3442
  have h703 : ∀ c, c < 703 → SegP4 c := forall_lt_succ_of h702 chunk_3444
  have h704 : ∀ c, c < 704 → SegP4 c := forall_lt_succ_of h703 chunk_3446
  have h705 : ∀ c, c < 705 → SegP4 c := forall_lt_succ_of h704 chunk_3448
  have h706 : ∀ c, c < 706 → SegP4 c := forall_lt_succ_of h705 chunk_3450
  have h707 : ∀ c, c < 707 → SegP4 c := forall_lt_succ_of h706 chunk_3452
  have h708 : ∀ c, c < 708 → SegP4 c := forall_lt_succ_of h707 chunk_3454
  have h709 : ∀ c, c < 709 → SegP4 c := forall_lt_succ_of h708 chunk_3456
  have h710 : ∀ c, c < 710 → SegP4 c := forall_lt_succ_of h709 chunk_3458
  have h711 : ∀ c, c < 711 → SegP4 c := forall_lt_succ_of h710 chunk_3460
  have h712 : ∀ c, c < 712 → SegP4 c := forall_lt_succ_of h711 chunk_3462
  have h713 : ∀ c, c < 713 → SegP4 c := forall_lt_succ_of h712 chunk_3464
  have h714 : ∀ c, c < 714 → SegP4 c := forall_lt_succ_of h713 chunk_3466
  have h715 : ∀ c, c < 715 → SegP4 c := forall_lt_succ_of h714 chunk_3468
  have h716 : ∀ c, c < 716 → SegP4 c := forall_lt_succ_of h715 chunk_3470
  have h717 : ∀ c, c < 717 → SegP4 c := forall_lt_succ_of h716 chunk_3472
  have h718 : ∀ c, c < 718 → SegP4 c := forall_lt_succ_of h717 chunk_3474
  have h719 : ∀ c, c < 719 → SegP4 c := forall_lt_succ_of h718 chunk_3476
  have h720 : ∀ c, c < 720 → SegP4 c := forall_lt_succ_of h719 chunk_3478
  have h721 : ∀ c, c < 721 → SegP4 c := forall_lt_succ_of h720 chunk_3480
  have h722 : ∀ c, c < 722 → SegP4 c := forall_lt_succ_of h721 chunk_3482
  have h723 : ∀ c, c < 723 → SegP4 c := forall_lt_succ_of h722 chunk_3484
  have h724 : ∀ c, c < 724 → SegP4 c := forall_lt_succ_of h723 chunk_3486
  have h725 : ∀ c, c < 725 → SegP4 c := forall_lt_succ_of h724 chunk_3488
  have h726 : ∀ c, c < 726 → SegP4 c := forall_lt_succ_of h725 chunk_3490
  have h727 : ∀ c, c < 727 → SegP4 c := forall_lt_succ_of h726 chunk_3492
  have h728 : ∀ c, c < 728 → SegP4 c := forall_lt_succ_of h727 chunk_3494
  have h729 : ∀ c, c < 729 → SegP4 c := forall_lt_succ_of h728 chunk_3496
  have h730 : ∀ c, c < 730 → SegP4 c := forall_lt_succ_of h729 chunk_3498
  have h731 : ∀ c, c < 731 → SegP4 c := forall_lt_succ_of h730 chunk_3500
  have h732 : ∀ c, c < 732 → SegP4 c := forall_lt_succ_of h731 chunk_3502
  have h733 : ∀ c, c < 733 → SegP4 c := forall_lt_succ_of h732 chunk_3504
  have h734 : ∀ c, c < 734 → SegP4 c := forall_lt_succ_of h733 chunk_3506
  have h735 : ∀ c, c < 735 → SegP4 c := forall_lt_succ_of h734 chunk_3508
  have h736 : ∀ c, c < 736 → SegP4 c := forall_lt_succ_of h735 chunk_3510
  have h737 : ∀ c, c < 737 → SegP4 c := forall_lt_succ_of h736 chunk_3512
  have h738 : ∀ c, c < 738 → SegP4 c := forall_lt_succ_of h737 chunk_3514
  have h739 : ∀ c, c < 739 → SegP4 c := forall_lt_succ_of h738 chunk_3516
  have h740 : ∀ c, c < 740 → SegP4 c := forall_lt_succ_of h739 chunk_3518
  have h741 : ∀ c, c < 741 → SegP4 c := forall_lt_succ_of h740 chunk_3520
  have h742 : ∀ c, c < 742 → SegP4 c := forall_lt_succ_of h741 chunk_3522
  have h743 : ∀ c, c < 743 → SegP4 c := forall_lt_succ_of h742 chunk_3524
  have h744 : ∀ c, c < 744 → SegP4 c := forall_lt_succ_of h743 chunk_3526
  have h745 : ∀ c, c < 745 → SegP4 c := forall_lt_succ_of h744 chunk_3528
  have h746 : ∀ c, c < 746 → SegP4 c := forall_lt_succ_of h745 chunk_3530
  have h747 : ∀ c, c < 747 → SegP4 c := forall_lt_succ_of h746 chunk_3532
  have h748 : ∀ c, c < 748 → SegP4 c := forall_lt_succ_of h747 chunk_3534
  have h749 : ∀ c, c < 749 → SegP4 c := forall_lt_succ_of h748 chunk_3536
  have h750 : ∀ c, c < 750 → SegP4 c := forall_lt_succ_of h749 chunk_3538
  have h751 : ∀ c, c < 751 → SegP4 c := forall_lt_succ_of h750 chunk_3540
  have h752 : ∀ c, c < 752 → SegP4 c := forall_lt_succ_of h751 chunk_3542
  have h753 : ∀ c, c < 753 → SegP4 c := forall_lt_succ_of h752 chunk_3544
  have h754 : ∀ c, c < 754 → SegP4 c := forall_lt_succ_of h753 chunk_3546
  have h755 : ∀ c, c < 755 → SegP4 c := forall_lt_succ_of h754 chunk_3548
  have h756 : ∀ c, c < 756 → SegP4 c := forall_lt_succ_of h755 chunk_3550
  have h757 : ∀ c, c < 757 → SegP4 c := forall_lt_succ_of h756 chunk_3552
  have h758 : ∀ c, c < 758 → SegP4 c := forall_lt_succ_of h757 chunk_3554
  have h759 : ∀ c, c < 759 → SegP4 c := forall_lt_succ_of h758 chunk_3556
  have h760 : ∀ c, c < 760 → SegP4 c := forall_lt_succ_of h759 chunk_3558
  have h761 : ∀ c, c < 761 → SegP4 c := forall_lt_succ_of h760 chunk_3560
  have h762 : ∀ c, c < 762 → SegP4 c := forall_lt_succ_of h761 chunk_3562
  have h763 : ∀ c, c < 763 → SegP4 c := forall_lt_succ_of h762 chunk_3564
  have h764 : ∀ c, c < 764 → SegP4 c := forall_lt_succ_of h763 chunk_3566
  have h765 : ∀ c, c < 765 → SegP4 c := forall_lt_succ_of h764 chunk_3568
  have h766 : ∀ c, c < 766 → SegP4 c := forall_lt_succ_of h765 chunk_3570
  have h767 : ∀ c, c < 767 → SegP4 c := forall_lt_succ_of h766 chunk_3572
  have h768 : ∀ c, c < 768 → SegP4 c := forall_lt_succ_of h767 chunk_3574
  exact h768

/-- **All chunks of segment `4`** (892 chunks of 2 cells). -/
theorem seg4_chunks : ∀ c, c < chunkCnt 4 → SegP4 c := by
  have h768 := seg4ChunksBefore768
  have h769 : ∀ c, c < 769 → SegP4 c := forall_lt_succ_of h768 chunk_3576
  have h770 : ∀ c, c < 770 → SegP4 c := forall_lt_succ_of h769 chunk_3578
  have h771 : ∀ c, c < 771 → SegP4 c := forall_lt_succ_of h770 chunk_3580
  have h772 : ∀ c, c < 772 → SegP4 c := forall_lt_succ_of h771 chunk_3582
  have h773 : ∀ c, c < 773 → SegP4 c := forall_lt_succ_of h772 chunk_3584
  have h774 : ∀ c, c < 774 → SegP4 c := forall_lt_succ_of h773 chunk_3586
  have h775 : ∀ c, c < 775 → SegP4 c := forall_lt_succ_of h774 chunk_3588
  have h776 : ∀ c, c < 776 → SegP4 c := forall_lt_succ_of h775 chunk_3590
  have h777 : ∀ c, c < 777 → SegP4 c := forall_lt_succ_of h776 chunk_3592
  have h778 : ∀ c, c < 778 → SegP4 c := forall_lt_succ_of h777 chunk_3594
  have h779 : ∀ c, c < 779 → SegP4 c := forall_lt_succ_of h778 chunk_3596
  have h780 : ∀ c, c < 780 → SegP4 c := forall_lt_succ_of h779 chunk_3598
  have h781 : ∀ c, c < 781 → SegP4 c := forall_lt_succ_of h780 chunk_3600
  have h782 : ∀ c, c < 782 → SegP4 c := forall_lt_succ_of h781 chunk_3602
  have h783 : ∀ c, c < 783 → SegP4 c := forall_lt_succ_of h782 chunk_3604
  have h784 : ∀ c, c < 784 → SegP4 c := forall_lt_succ_of h783 chunk_3606
  have h785 : ∀ c, c < 785 → SegP4 c := forall_lt_succ_of h784 chunk_3608
  have h786 : ∀ c, c < 786 → SegP4 c := forall_lt_succ_of h785 chunk_3610
  have h787 : ∀ c, c < 787 → SegP4 c := forall_lt_succ_of h786 chunk_3612
  have h788 : ∀ c, c < 788 → SegP4 c := forall_lt_succ_of h787 chunk_3614
  have h789 : ∀ c, c < 789 → SegP4 c := forall_lt_succ_of h788 chunk_3616
  have h790 : ∀ c, c < 790 → SegP4 c := forall_lt_succ_of h789 chunk_3618
  have h791 : ∀ c, c < 791 → SegP4 c := forall_lt_succ_of h790 chunk_3620
  have h792 : ∀ c, c < 792 → SegP4 c := forall_lt_succ_of h791 chunk_3622
  have h793 : ∀ c, c < 793 → SegP4 c := forall_lt_succ_of h792 chunk_3624
  have h794 : ∀ c, c < 794 → SegP4 c := forall_lt_succ_of h793 chunk_3626
  have h795 : ∀ c, c < 795 → SegP4 c := forall_lt_succ_of h794 chunk_3628
  have h796 : ∀ c, c < 796 → SegP4 c := forall_lt_succ_of h795 chunk_3630
  have h797 : ∀ c, c < 797 → SegP4 c := forall_lt_succ_of h796 chunk_3632
  have h798 : ∀ c, c < 798 → SegP4 c := forall_lt_succ_of h797 chunk_3634
  have h799 : ∀ c, c < 799 → SegP4 c := forall_lt_succ_of h798 chunk_3636
  have h800 : ∀ c, c < 800 → SegP4 c := forall_lt_succ_of h799 chunk_3638
  have h801 : ∀ c, c < 801 → SegP4 c := forall_lt_succ_of h800 chunk_3640
  have h802 : ∀ c, c < 802 → SegP4 c := forall_lt_succ_of h801 chunk_3642
  have h803 : ∀ c, c < 803 → SegP4 c := forall_lt_succ_of h802 chunk_3644
  have h804 : ∀ c, c < 804 → SegP4 c := forall_lt_succ_of h803 chunk_3646
  have h805 : ∀ c, c < 805 → SegP4 c := forall_lt_succ_of h804 chunk_3648
  have h806 : ∀ c, c < 806 → SegP4 c := forall_lt_succ_of h805 chunk_3650
  have h807 : ∀ c, c < 807 → SegP4 c := forall_lt_succ_of h806 chunk_3652
  have h808 : ∀ c, c < 808 → SegP4 c := forall_lt_succ_of h807 chunk_3654
  have h809 : ∀ c, c < 809 → SegP4 c := forall_lt_succ_of h808 chunk_3656
  have h810 : ∀ c, c < 810 → SegP4 c := forall_lt_succ_of h809 chunk_3658
  have h811 : ∀ c, c < 811 → SegP4 c := forall_lt_succ_of h810 chunk_3660
  have h812 : ∀ c, c < 812 → SegP4 c := forall_lt_succ_of h811 chunk_3662
  have h813 : ∀ c, c < 813 → SegP4 c := forall_lt_succ_of h812 chunk_3664
  have h814 : ∀ c, c < 814 → SegP4 c := forall_lt_succ_of h813 chunk_3666
  have h815 : ∀ c, c < 815 → SegP4 c := forall_lt_succ_of h814 chunk_3668
  have h816 : ∀ c, c < 816 → SegP4 c := forall_lt_succ_of h815 chunk_3670
  have h817 : ∀ c, c < 817 → SegP4 c := forall_lt_succ_of h816 chunk_3672
  have h818 : ∀ c, c < 818 → SegP4 c := forall_lt_succ_of h817 chunk_3674
  have h819 : ∀ c, c < 819 → SegP4 c := forall_lt_succ_of h818 chunk_3676
  have h820 : ∀ c, c < 820 → SegP4 c := forall_lt_succ_of h819 chunk_3678
  have h821 : ∀ c, c < 821 → SegP4 c := forall_lt_succ_of h820 chunk_3680
  have h822 : ∀ c, c < 822 → SegP4 c := forall_lt_succ_of h821 chunk_3682
  have h823 : ∀ c, c < 823 → SegP4 c := forall_lt_succ_of h822 chunk_3684
  have h824 : ∀ c, c < 824 → SegP4 c := forall_lt_succ_of h823 chunk_3686
  have h825 : ∀ c, c < 825 → SegP4 c := forall_lt_succ_of h824 chunk_3688
  have h826 : ∀ c, c < 826 → SegP4 c := forall_lt_succ_of h825 chunk_3690
  have h827 : ∀ c, c < 827 → SegP4 c := forall_lt_succ_of h826 chunk_3692
  have h828 : ∀ c, c < 828 → SegP4 c := forall_lt_succ_of h827 chunk_3694
  have h829 : ∀ c, c < 829 → SegP4 c := forall_lt_succ_of h828 chunk_3696
  have h830 : ∀ c, c < 830 → SegP4 c := forall_lt_succ_of h829 chunk_3698
  have h831 : ∀ c, c < 831 → SegP4 c := forall_lt_succ_of h830 chunk_3700
  have h832 : ∀ c, c < 832 → SegP4 c := forall_lt_succ_of h831 chunk_3702
  have h833 : ∀ c, c < 833 → SegP4 c := forall_lt_succ_of h832 chunk_3704
  have h834 : ∀ c, c < 834 → SegP4 c := forall_lt_succ_of h833 chunk_3706
  have h835 : ∀ c, c < 835 → SegP4 c := forall_lt_succ_of h834 chunk_3708
  have h836 : ∀ c, c < 836 → SegP4 c := forall_lt_succ_of h835 chunk_3710
  have h837 : ∀ c, c < 837 → SegP4 c := forall_lt_succ_of h836 chunk_3712
  have h838 : ∀ c, c < 838 → SegP4 c := forall_lt_succ_of h837 chunk_3714
  have h839 : ∀ c, c < 839 → SegP4 c := forall_lt_succ_of h838 chunk_3716
  have h840 : ∀ c, c < 840 → SegP4 c := forall_lt_succ_of h839 chunk_3718
  have h841 : ∀ c, c < 841 → SegP4 c := forall_lt_succ_of h840 chunk_3720
  have h842 : ∀ c, c < 842 → SegP4 c := forall_lt_succ_of h841 chunk_3722
  have h843 : ∀ c, c < 843 → SegP4 c := forall_lt_succ_of h842 chunk_3724
  have h844 : ∀ c, c < 844 → SegP4 c := forall_lt_succ_of h843 chunk_3726
  have h845 : ∀ c, c < 845 → SegP4 c := forall_lt_succ_of h844 chunk_3728
  have h846 : ∀ c, c < 846 → SegP4 c := forall_lt_succ_of h845 chunk_3730
  have h847 : ∀ c, c < 847 → SegP4 c := forall_lt_succ_of h846 chunk_3732
  have h848 : ∀ c, c < 848 → SegP4 c := forall_lt_succ_of h847 chunk_3734
  have h849 : ∀ c, c < 849 → SegP4 c := forall_lt_succ_of h848 chunk_3736
  have h850 : ∀ c, c < 850 → SegP4 c := forall_lt_succ_of h849 chunk_3738
  have h851 : ∀ c, c < 851 → SegP4 c := forall_lt_succ_of h850 chunk_3740
  have h852 : ∀ c, c < 852 → SegP4 c := forall_lt_succ_of h851 chunk_3742
  have h853 : ∀ c, c < 853 → SegP4 c := forall_lt_succ_of h852 chunk_3744
  have h854 : ∀ c, c < 854 → SegP4 c := forall_lt_succ_of h853 chunk_3746
  have h855 : ∀ c, c < 855 → SegP4 c := forall_lt_succ_of h854 chunk_3748
  have h856 : ∀ c, c < 856 → SegP4 c := forall_lt_succ_of h855 chunk_3750
  have h857 : ∀ c, c < 857 → SegP4 c := forall_lt_succ_of h856 chunk_3752
  have h858 : ∀ c, c < 858 → SegP4 c := forall_lt_succ_of h857 chunk_3754
  have h859 : ∀ c, c < 859 → SegP4 c := forall_lt_succ_of h858 chunk_3756
  have h860 : ∀ c, c < 860 → SegP4 c := forall_lt_succ_of h859 chunk_3758
  have h861 : ∀ c, c < 861 → SegP4 c := forall_lt_succ_of h860 chunk_3760
  have h862 : ∀ c, c < 862 → SegP4 c := forall_lt_succ_of h861 chunk_3762
  have h863 : ∀ c, c < 863 → SegP4 c := forall_lt_succ_of h862 chunk_3764
  have h864 : ∀ c, c < 864 → SegP4 c := forall_lt_succ_of h863 chunk_3766
  have h865 : ∀ c, c < 865 → SegP4 c := forall_lt_succ_of h864 chunk_3768
  have h866 : ∀ c, c < 866 → SegP4 c := forall_lt_succ_of h865 chunk_3770
  have h867 : ∀ c, c < 867 → SegP4 c := forall_lt_succ_of h866 chunk_3772
  have h868 : ∀ c, c < 868 → SegP4 c := forall_lt_succ_of h867 chunk_3774
  have h869 : ∀ c, c < 869 → SegP4 c := forall_lt_succ_of h868 chunk_3776
  have h870 : ∀ c, c < 870 → SegP4 c := forall_lt_succ_of h869 chunk_3778
  have h871 : ∀ c, c < 871 → SegP4 c := forall_lt_succ_of h870 chunk_3780
  have h872 : ∀ c, c < 872 → SegP4 c := forall_lt_succ_of h871 chunk_3782
  have h873 : ∀ c, c < 873 → SegP4 c := forall_lt_succ_of h872 chunk_3784
  have h874 : ∀ c, c < 874 → SegP4 c := forall_lt_succ_of h873 chunk_3786
  have h875 : ∀ c, c < 875 → SegP4 c := forall_lt_succ_of h874 chunk_3788
  have h876 : ∀ c, c < 876 → SegP4 c := forall_lt_succ_of h875 chunk_3790
  have h877 : ∀ c, c < 877 → SegP4 c := forall_lt_succ_of h876 chunk_3792
  have h878 : ∀ c, c < 878 → SegP4 c := forall_lt_succ_of h877 chunk_3794
  have h879 : ∀ c, c < 879 → SegP4 c := forall_lt_succ_of h878 chunk_3796
  have h880 : ∀ c, c < 880 → SegP4 c := forall_lt_succ_of h879 chunk_3798
  have h881 : ∀ c, c < 881 → SegP4 c := forall_lt_succ_of h880 chunk_3800
  have h882 : ∀ c, c < 882 → SegP4 c := forall_lt_succ_of h881 chunk_3802
  have h883 : ∀ c, c < 883 → SegP4 c := forall_lt_succ_of h882 chunk_3804
  have h884 : ∀ c, c < 884 → SegP4 c := forall_lt_succ_of h883 chunk_3806
  have h885 : ∀ c, c < 885 → SegP4 c := forall_lt_succ_of h884 chunk_3808
  have h886 : ∀ c, c < 886 → SegP4 c := forall_lt_succ_of h885 chunk_3810
  have h887 : ∀ c, c < 887 → SegP4 c := forall_lt_succ_of h886 chunk_3812
  have h888 : ∀ c, c < 888 → SegP4 c := forall_lt_succ_of h887 chunk_3814
  have h889 : ∀ c, c < 889 → SegP4 c := forall_lt_succ_of h888 chunk_3816
  have h890 : ∀ c, c < 890 → SegP4 c := forall_lt_succ_of h889 chunk_3818
  have h891 : ∀ c, c < 891 → SegP4 c := forall_lt_succ_of h890 chunk_3820
  have h892 : ∀ c, c < 892 → SegP4 c := forall_lt_succ_of h891 chunk_3822
  exact h892

end SandierSerfaty.CertData
