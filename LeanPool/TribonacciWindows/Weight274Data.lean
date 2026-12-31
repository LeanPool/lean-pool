/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowRows

/-!
# Window and state data for shift 274

The finite certificate uses shared factors and a tree of table lookups.
Its correctness is checked in the row and state intervals.
-/

@[expose] public section
namespace Tribonacci.Shift274
open Letter

/-- Word of length 8. -/ def factor0 : List Letter := [a, b, a, c, a, b, a, a]
/-- Word of length 9. -/ def factor1 : List Letter := [b, a, c, a, b, a, b, a, c]
/-- Word of length 17. -/ def factor2 : List Letter := factor0 ++ factor1
/-- Word of length 8. -/ def factor3 : List Letter := [a, b, a, a, b, a, c, a]
/-- Word of length 9. -/ def factor4 : List Letter := [b, a, c, a, b, a, a, b, a]
/-- Word of length 17. -/ def factor5 : List Letter := factor3 ++ factor4
/-- Word of length 34. -/ def factor6 : List Letter := factor2 ++ factor5
/-- Word of length 8. -/ def factor7 : List Letter := [c, a, b, a, b, a, c, a]
/-- Word of length 9. -/ def factor8 : List Letter := [b, a, a, b, a, c, a, b, a]
/-- Word of length 17. -/ def factor9 : List Letter := factor7 ++ factor8
/-- Word of length 8. -/ def factor10 : List Letter := [a, b, a, c, a, b, a, b]
/-- Word of length 9. -/ def factor11 : List Letter := [a, c, a, b, a, a, b, a, c]
/-- Word of length 17. -/ def factor12 : List Letter := factor10 ++ factor11
/-- Word of length 34. -/ def factor13 : List Letter := factor9 ++ factor12
/-- Word of length 68. -/ def factor14 : List Letter := factor6 ++ factor13
/-- Word of length 9. -/ def factor15 : List Letter := [b, a, b, a, c, a, b, a, a]
/-- Word of length 17. -/ def factor16 : List Letter := factor3 ++ factor15
/-- Word of length 34. -/ def factor17 : List Letter := factor2 ++ factor16
/-- Word of length 8. -/ def factor18 : List Letter := [b, a, c, a, b, a, c, a]
/-- Word of length 17. -/ def factor19 : List Letter := factor18 ++ factor8
/-- Word of length 9. -/ def factor20 : List Letter := [c, a, b, a, a, b, a, c, a]
/-- Word of length 18. -/ def factor21 : List Letter := factor4 ++ factor20
/-- Word of length 35. -/ def factor22 : List Letter := factor19 ++ factor21
/-- Word of length 69. -/ def factor23 : List Letter := factor17 ++ factor22
/-- Word of length 137. -/ def factor24 : List Letter := factor14 ++ factor23
/-- Word of length 8. -/ def factor25 : List Letter := [b, a, b, a, c, a, b, a]
/-- Word of length 9. -/ def factor26 : List Letter := [a, b, a, c, a, b, a, c, a]
/-- Word of length 17. -/ def factor27 : List Letter := factor25 ++ factor26
/-- Word of length 8. -/ def factor28 : List Letter := [b, a, a, b, a, c, a, b]
/-- Word of length 9. -/ def factor29 : List Letter := [a, b, a, c, a, b, a, a, b]
/-- Word of length 17. -/ def factor30 : List Letter := factor28 ++ factor29
/-- Word of length 34. -/ def factor31 : List Letter := factor27 ++ factor30
/-- Word of length 8. -/ def factor32 : List Letter := [a, c, a, b, a, c, a, b]
/-- Word of length 9. -/ def factor33 : List Letter := [a, a, b, a, c, a, b, a, b]
/-- Word of length 17. -/ def factor34 : List Letter := factor32 ++ factor33
/-- Word of length 9. -/ def factor35 : List Letter := [a, b, a, a, b, a, c, a, b]
/-- Word of length 18. -/ def factor36 : List Letter := factor11 ++ factor35
/-- Word of length 35. -/ def factor37 : List Letter := factor34 ++ factor36
/-- Word of length 69. -/ def factor38 : List Letter := factor31 ++ factor37
/-- Word of length 9. -/ def factor39 : List Letter := [b, a, c, a, b, a, c, a, b]
/-- Word of length 17. -/ def factor40 : List Letter := factor0 ++ factor39
/-- Word of length 8. -/ def factor41 : List Letter := [a, a, b, a, c, a, b, a]
/-- Word of length 17. -/ def factor42 : List Letter := factor41 ++ factor4
/-- Word of length 34. -/ def factor43 : List Letter := factor40 ++ factor42
/-- Word of length 18. -/ def factor44 : List Letter := factor20 ++ factor15
/-- Word of length 35. -/ def factor45 : List Letter := factor9 ++ factor44
/-- Word of length 69. -/ def factor46 : List Letter := factor43 ++ factor45
/-- Word of length 138. -/ def factor47 : List Letter := factor38 ++ factor46
/-- Word of length 275. -/ def factor48 : List Letter := factor24 ++ factor47
/-- Word of length 8. -/ def factor49 : List Letter := [b, a, c, a, b, a, a, b]
/-- Word of length 9. -/ def factor50 : List Letter := [a, c, a, b, a, b, a, c, a]
/-- Word of length 17. -/ def factor51 : List Letter := factor49 ++ factor50
/-- Word of length 17. -/ def factor52 : List Letter := factor28 ++ factor11
/-- Word of length 34. -/ def factor53 : List Letter := factor51 ++ factor52
/-- Word of length 8. -/ def factor54 : List Letter := [a, b, a, b, a, c, a, b]
/-- Word of length 9. -/ def factor55 : List Letter := [a, a, b, a, c, a, b, a, a]
/-- Word of length 17. -/ def factor56 : List Letter := factor54 ++ factor55
/-- Word of length 8. -/ def factor57 : List Letter := [b, a, c, a, b, a, b, a]
/-- Word of length 17. -/ def factor58 : List Letter := factor57 ++ factor20
/-- Word of length 34. -/ def factor59 : List Letter := factor56 ++ factor58
/-- Word of length 68. -/ def factor60 : List Letter := factor53 ++ factor59
/-- Word of length 34. -/ def factor61 : List Letter := factor51 ++ factor30
/-- Word of length 69. -/ def factor62 : List Letter := factor61 ++ factor37
/-- Word of length 137. -/ def factor63 : List Letter := factor60 ++ factor62
/-- Word of length 8. -/ def factor64 : List Letter := [c, a, b, a, c, a, b, a]
/-- Word of length 9. -/ def factor65 : List Letter := [a, b, a, c, a, b, a, b, a]
/-- Word of length 17. -/ def factor66 : List Letter := factor64 ++ factor65
/-- Word of length 18. -/ def factor67 : List Letter := factor20 ++ factor8
/-- Word of length 35. -/ def factor68 : List Letter := factor66 ++ factor67
/-- Word of length 69. -/ def factor69 : List Letter := factor43 ++ factor68
/-- Word of length 9. -/ def factor70 : List Letter := [a, c, a, b, a, c, a, b, a]
/-- Word of length 17. -/ def factor71 : List Letter := factor49 ++ factor70
/-- Word of length 34. -/ def factor72 : List Letter := factor71 ++ factor12
/-- Word of length 9. -/ def factor73 : List Letter := [a, a, b, a, c, a, b, a, c]
/-- Word of length 17. -/ def factor74 : List Letter := factor54 ++ factor73
/-- Word of length 18. -/ def factor75 : List Letter := factor35 ++ factor29
/-- Word of length 35. -/ def factor76 : List Letter := factor74 ++ factor75
/-- Word of length 69. -/ def factor77 : List Letter := factor72 ++ factor76
/-- Word of length 138. -/ def factor78 : List Letter := factor69 ++ factor77
/-- Word of length 275. -/ def factor79 : List Letter := factor63 ++ factor78
/-- Word of length 8. -/ def factor80 : List Letter := [a, c, a, b, a, a, b, a]
/-- Word of length 9. -/ def factor81 : List Letter := [c, a, b, a, b, a, c, a, b]
/-- Word of length 17. -/ def factor82 : List Letter := factor80 ++ factor81
/-- Word of length 17. -/ def factor83 : List Letter := factor41 ++ factor20
/-- Word of length 34. -/ def factor84 : List Letter := factor82 ++ factor83
/-- Word of length 17. -/ def factor85 : List Letter := factor25 ++ factor29
/-- Word of length 8. -/ def factor86 : List Letter := [a, c, a, b, a, b, a, c]
/-- Word of length 17. -/ def factor87 : List Letter := factor86 ++ factor35
/-- Word of length 34. -/ def factor88 : List Letter := factor85 ++ factor87
/-- Word of length 68. -/ def factor89 : List Letter := factor84 ++ factor88
/-- Word of length 34. -/ def factor90 : List Letter := factor82 ++ factor42
/-- Word of length 69. -/ def factor91 : List Letter := factor90 ++ factor68
/-- Word of length 137. -/ def factor92 : List Letter := factor89 ++ factor91
/-- Word of length 18. -/ def factor93 : List Letter := factor35 ++ factor33
/-- Word of length 35. -/ def factor94 : List Letter := factor2 ++ factor93
/-- Word of length 69. -/ def factor95 : List Letter := factor72 ++ factor94
/-- Word of length 9. -/ def factor96 : List Letter := [c, a, b, a, c, a, b, a, a]
/-- Word of length 17. -/ def factor97 : List Letter := factor80 ++ factor96
/-- Word of length 34. -/ def factor98 : List Letter := factor97 ++ factor58
/-- Word of length 18. -/ def factor99 : List Letter := factor8 ++ factor4
/-- Word of length 35. -/ def factor100 : List Letter := factor27 ++ factor99
/-- Word of length 69. -/ def factor101 : List Letter := factor98 ++ factor100
/-- Word of length 138. -/ def factor102 : List Letter := factor95 ++ factor101
/-- Word of length 275. -/ def factor103 : List Letter := factor92 ++ factor102
/-- Word of length 8. -/ def factor104 : List Letter := [c, a, b, a, a, b, a, c]
/-- Word of length 9. -/ def factor105 : List Letter := [a, b, a, b, a, c, a, b, a]
/-- Word of length 17. -/ def factor106 : List Letter := factor104 ++ factor105
/-- Word of length 8. -/ def factor107 : List Letter := [a, b, a, c, a, b, a, c]
/-- Word of length 17. -/ def factor108 : List Letter := factor107 ++ factor35
/-- Word of length 34. -/ def factor109 : List Letter := factor106 ++ factor108
/-- Word of length 17. -/ def factor110 : List Letter := factor0 ++ factor4
/-- Word of length 34. -/ def factor111 : List Letter := factor110 ++ factor9
/-- Word of length 68. -/ def factor112 : List Letter := factor109 ++ factor111
/-- Word of length 34. -/ def factor113 : List Letter := factor106 ++ factor12
/-- Word of length 69. -/ def factor114 : List Letter := factor113 ++ factor94
/-- Word of length 137. -/ def factor115 : List Letter := factor112 ++ factor114
/-- Word of length 18. -/ def factor116 : List Letter := factor8 ++ factor65
/-- Word of length 35. -/ def factor117 : List Letter := factor51 ++ factor116
/-- Word of length 69. -/ def factor118 : List Letter := factor98 ++ factor117
/-- Word of length 17. -/ def factor119 : List Letter := factor104 ++ factor29
/-- Word of length 34. -/ def factor120 : List Letter := factor119 ++ factor87
/-- Word of length 18. -/ def factor121 : List Letter := factor33 ++ factor11
/-- Word of length 35. -/ def factor122 : List Letter := factor40 ++ factor121
/-- Word of length 69. -/ def factor123 : List Letter := factor120 ++ factor122
/-- Word of length 138. -/ def factor124 : List Letter := factor118 ++ factor123
/-- Word of length 275. -/ def factor125 : List Letter := factor115 ++ factor124
/-- Word of length 34. -/ def factor126 : List Letter := factor16 ++ factor19
/-- Word of length 17. -/ def factor127 : List Letter := factor49 ++ factor11
/-- Word of length 34. -/ def factor128 : List Letter := factor127 ++ factor74
/-- Word of length 68. -/ def factor129 : List Letter := factor126 ++ factor128
/-- Word of length 34. -/ def factor130 : List Letter := factor16 ++ factor58
/-- Word of length 69. -/ def factor131 : List Letter := factor130 ++ factor117
/-- Word of length 137. -/ def factor132 : List Letter := factor129 ++ factor131
/-- Word of length 18. -/ def factor133 : List Letter := factor55 ++ factor1
/-- Word of length 35. -/ def factor134 : List Letter := factor82 ++ factor133
/-- Word of length 69. -/ def factor135 : List Letter := factor120 ++ factor134
/-- Word of length 34. -/ def factor136 : List Letter := factor5 ++ factor9
/-- Word of length 18. -/ def factor137 : List Letter := factor65 ++ factor20
/-- Word of length 35. -/ def factor138 : List Letter := factor71 ++ factor137
/-- Word of length 69. -/ def factor139 : List Letter := factor136 ++ factor138
/-- Word of length 138. -/ def factor140 : List Letter := factor135 ++ factor139
/-- Word of length 275. -/ def factor141 : List Letter := factor132 ++ factor140
/-- Word of length 34. -/ def factor142 : List Letter := factor30 ++ factor34
/-- Word of length 17. -/ def factor143 : List Letter := factor80 ++ factor20
/-- Word of length 34. -/ def factor144 : List Letter := factor143 ++ factor27
/-- Word of length 68. -/ def factor145 : List Letter := factor142 ++ factor144
/-- Word of length 34. -/ def factor146 : List Letter := factor30 ++ factor87
/-- Word of length 69. -/ def factor147 : List Letter := factor146 ++ factor134
/-- Word of length 137. -/ def factor148 : List Letter := factor145 ++ factor147
/-- Word of length 18. -/ def factor149 : List Letter := factor29 ++ factor50
/-- Word of length 35. -/ def factor150 : List Letter := factor106 ++ factor149
/-- Word of length 69. -/ def factor151 : List Letter := factor136 ++ factor150
/-- Word of length 17. -/ def factor152 : List Letter := factor54 ++ factor33
/-- Word of length 34. -/ def factor153 : List Letter := factor52 ++ factor152
/-- Word of length 18. -/ def factor154 : List Letter := factor1 ++ factor35
/-- Word of length 35. -/ def factor155 : List Letter := factor97 ++ factor154
/-- Word of length 69. -/ def factor156 : List Letter := factor153 ++ factor155
/-- Word of length 138. -/ def factor157 : List Letter := factor151 ++ factor156
/-- Word of length 275. -/ def factor158 : List Letter := factor148 ++ factor157
/-- Word of length 34. -/ def factor159 : List Letter := factor42 ++ factor66
/-- Word of length 17. -/ def factor160 : List Letter := factor104 ++ factor35
/-- Word of length 34. -/ def factor161 : List Letter := factor160 ++ factor40
/-- Word of length 68. -/ def factor162 : List Letter := factor159 ++ factor161
/-- Word of length 34. -/ def factor163 : List Letter := factor42 ++ factor9
/-- Word of length 69. -/ def factor164 : List Letter := factor163 ++ factor150
/-- Word of length 137. -/ def factor165 : List Letter := factor162 ++ factor164
/-- Word of length 34. -/ def factor166 : List Letter := factor52 ++ factor74
/-- Word of length 18. -/ def factor167 : List Letter := factor4 ++ factor81
/-- Word of length 35. -/ def factor168 : List Letter := factor16 ++ factor167
/-- Word of length 69. -/ def factor169 : List Letter := factor166 ++ factor168
/-- Word of length 17. -/ def factor170 : List Letter := factor25 ++ factor65
/-- Word of length 34. -/ def factor171 : List Letter := factor83 ++ factor170
/-- Word of length 18. -/ def factor172 : List Letter := factor50 ++ factor8
/-- Word of length 35. -/ def factor173 : List Letter := factor119 ++ factor172
/-- Word of length 69. -/ def factor174 : List Letter := factor171 ++ factor173
/-- Word of length 138. -/ def factor175 : List Letter := factor169 ++ factor174
/-- Word of length 275. -/ def factor176 : List Letter := factor165 ++ factor175
/-- Word of length 34. -/ def factor177 : List Letter := factor12 ++ factor2
/-- Word of length 17. -/ def factor178 : List Letter := factor3 ++ factor8
/-- Word of length 34. -/ def factor179 : List Letter := factor178 ++ factor71
/-- Word of length 68. -/ def factor180 : List Letter := factor177 ++ factor179
/-- Word of length 34. -/ def factor181 : List Letter := factor12 ++ factor74
/-- Word of length 69. -/ def factor182 : List Letter := factor181 ++ factor168
/-- Word of length 137. -/ def factor183 : List Letter := factor180 ++ factor182
/-- Word of length 34. -/ def factor184 : List Letter := factor83 ++ factor27
/-- Word of length 18. -/ def factor185 : List Letter := factor11 ++ factor105
/-- Word of length 35. -/ def factor186 : List Letter := factor30 ++ factor185
/-- Word of length 69. -/ def factor187 : List Letter := factor184 ++ factor186
/-- Word of length 34. -/ def factor188 : List Letter := factor108 ++ factor2
/-- Word of length 18. -/ def factor189 : List Letter := factor81 ++ factor55
/-- Word of length 35. -/ def factor190 : List Letter := factor5 ++ factor189
/-- Word of length 69. -/ def factor191 : List Letter := factor188 ++ factor190
/-- Word of length 138. -/ def factor192 : List Letter := factor187 ++ factor191
/-- Word of length 275. -/ def factor193 : List Letter := factor183 ++ factor192
/-- Word of length 34. -/ def factor194 : List Letter := factor58 ++ factor51
/-- Word of length 17. -/ def factor195 : List Letter := factor28 ++ factor33
/-- Word of length 34. -/ def factor196 : List Letter := factor195 ++ factor97
/-- Word of length 68. -/ def factor197 : List Letter := factor194 ++ factor196
/-- Word of length 34. -/ def factor198 : List Letter := factor58 ++ factor27
/-- Word of length 69. -/ def factor199 : List Letter := factor198 ++ factor186
/-- Word of length 137. -/ def factor200 : List Letter := factor197 ++ factor199
/-- Word of length 34. -/ def factor201 : List Letter := factor108 ++ factor40
/-- Word of length 35. -/ def factor202 : List Letter := factor42 ++ factor44
/-- Word of length 69. -/ def factor203 : List Letter := factor201 ++ factor202
/-- Word of length 34. -/ def factor204 : List Letter := factor19 ++ factor51
/-- Word of length 18. -/ def factor205 : List Letter := factor105 ++ factor29
/-- Word of length 35. -/ def factor206 : List Letter := factor52 ++ factor205
/-- Word of length 69. -/ def factor207 : List Letter := factor204 ++ factor206
/-- Word of length 138. -/ def factor208 : List Letter := factor203 ++ factor207
/-- Word of length 275. -/ def factor209 : List Letter := factor200 ++ factor208
/-- Word of length 34. -/ def factor210 : List Letter := factor87 ++ factor82
/-- Word of length 17. -/ def factor211 : List Letter := factor41 ++ factor65
/-- Word of length 34. -/ def factor212 : List Letter := factor211 ++ factor119
/-- Word of length 68. -/ def factor213 : List Letter := factor210 ++ factor212
/-- Word of length 34. -/ def factor214 : List Letter := factor87 ++ factor40
/-- Word of length 69. -/ def factor215 : List Letter := factor214 ++ factor202
/-- Word of length 137. -/ def factor216 : List Letter := factor213 ++ factor215
/-- Word of length 34. -/ def factor217 : List Letter := factor19 ++ factor71
/-- Word of length 35. -/ def factor218 : List Letter := factor12 ++ factor75
/-- Word of length 69. -/ def factor219 : List Letter := factor217 ++ factor218
/-- Word of length 34. -/ def factor220 : List Letter := factor34 ++ factor82
/-- Word of length 18. -/ def factor221 : List Letter := factor15 ++ factor4
/-- Word of length 35. -/ def factor222 : List Letter := factor83 ++ factor221
/-- Word of length 69. -/ def factor223 : List Letter := factor220 ++ factor222
/-- Word of length 138. -/ def factor224 : List Letter := factor219 ++ factor223
/-- Word of length 275. -/ def factor225 : List Letter := factor216 ++ factor224
/-- Word of length 34. -/ def factor226 : List Letter := factor9 ++ factor106
/-- Word of length 68. -/ def factor227 : List Letter := factor226 ++ factor6
/-- Word of length 34. -/ def factor228 : List Letter := factor9 ++ factor71
/-- Word of length 69. -/ def factor229 : List Letter := factor228 ++ factor218
/-- Word of length 137. -/ def factor230 : List Letter := factor227 ++ factor229
/-- Word of length 34. -/ def factor231 : List Letter := factor34 ++ factor97
/-- Word of length 35. -/ def factor232 : List Letter := factor58 ++ factor99
/-- Word of length 69. -/ def factor233 : List Letter := factor231 ++ factor232
/-- Word of length 34. -/ def factor234 : List Letter := factor66 ++ factor106
/-- Word of length 18. -/ def factor235 : List Letter := factor29 ++ factor11
/-- Word of length 35. -/ def factor236 : List Letter := factor108 ++ factor235
/-- Word of length 69. -/ def factor237 : List Letter := factor234 ++ factor236
/-- Word of length 138. -/ def factor238 : List Letter := factor233 ++ factor237
/-- Word of length 275. -/ def factor239 : List Letter := factor230 ++ factor238
/-- Word of length 34. -/ def factor240 : List Letter := factor74 ++ factor16
/-- Word of length 68. -/ def factor241 : List Letter := factor240 ++ factor53
/-- Word of length 34. -/ def factor242 : List Letter := factor152 ++ factor97
/-- Word of length 69. -/ def factor243 : List Letter := factor242 ++ factor232
/-- Word of length 137. -/ def factor244 : List Letter := factor241 ++ factor243
/-- Word of length 34. -/ def factor245 : List Letter := factor66 ++ factor119
/-- Word of length 35. -/ def factor246 : List Letter := factor87 ++ factor121
/-- Word of length 69. -/ def factor247 : List Letter := factor245 ++ factor246
/-- Word of length 138. -/ def factor248 : List Letter := factor247 ++ factor23
/-- Word of length 275. -/ def factor249 : List Letter := factor244 ++ factor248
/-- Word of length 68. -/ def factor250 : List Letter := factor31 ++ factor84
/-- Word of length 34. -/ def factor251 : List Letter := factor170 ++ factor119
/-- Word of length 69. -/ def factor252 : List Letter := factor251 ++ factor246
/-- Word of length 137. -/ def factor253 : List Letter := factor250 ++ factor252
/-- Word of length 35. -/ def factor254 : List Letter := factor9 ++ factor137
/-- Word of length 69. -/ def factor255 : List Letter := factor6 ++ factor254
/-- Word of length 138. -/ def factor256 : List Letter := factor255 ++ factor62
/-- Word of length 275. -/ def factor257 : List Letter := factor253 ++ factor256
/-- Word of length 68. -/ def factor258 : List Letter := factor43 ++ factor109
/-- Word of length 137. -/ def factor259 : List Letter := factor258 ++ factor255
/-- Word of length 35. -/ def factor260 : List Letter := factor56 ++ factor154
/-- Word of length 69. -/ def factor261 : List Letter := factor53 ++ factor260
/-- Word of length 138. -/ def factor262 : List Letter := factor261 ++ factor91
/-- Word of length 275. -/ def factor263 : List Letter := factor259 ++ factor262
/-- Word of length 68. -/ def factor264 : List Letter := factor72 ++ factor126
/-- Word of length 137. -/ def factor265 : List Letter := factor264 ++ factor261
/-- Word of length 35. -/ def factor266 : List Letter := factor85 ++ factor172
/-- Word of length 69. -/ def factor267 : List Letter := factor84 ++ factor266
/-- Word of length 138. -/ def factor268 : List Letter := factor267 ++ factor114
/-- Word of length 275. -/ def factor269 : List Letter := factor265 ++ factor268
/-- Word of length 68. -/ def factor270 : List Letter := factor98 ++ factor142
/-- Word of length 137. -/ def factor271 : List Letter := factor270 ++ factor267
/-- Word of length 18. -/ def factor272 : List Letter := factor81 ++ factor73
/-- Word of length 35. -/ def factor273 : List Letter := factor110 ++ factor272
/-- Word of length 69. -/ def factor274 : List Letter := factor109 ++ factor273
/-- Word of length 138. -/ def factor275 : List Letter := factor274 ++ factor131
/-- Word of length 275. -/ def factor276 : List Letter := factor271 ++ factor275
/-- Word of length 68. -/ def factor277 : List Letter := factor120 ++ factor159
/-- Word of length 137. -/ def factor278 : List Letter := factor277 ++ factor274
/-- Word of length 18. -/ def factor279 : List Letter := factor105 ++ factor26
/-- Word of length 35. -/ def factor280 : List Letter := factor127 ++ factor279
/-- Word of length 69. -/ def factor281 : List Letter := factor126 ++ factor280
/-- Word of length 138. -/ def factor282 : List Letter := factor281 ++ factor147
/-- Word of length 275. -/ def factor283 : List Letter := factor278 ++ factor282
/-- Word of length 68. -/ def factor284 : List Letter := factor136 ++ factor177
/-- Word of length 137. -/ def factor285 : List Letter := factor284 ++ factor281
/-- Word of length 18. -/ def factor286 : List Letter := factor15 ++ factor39
/-- Word of length 35. -/ def factor287 : List Letter := factor143 ++ factor286
/-- Word of length 69. -/ def factor288 : List Letter := factor142 ++ factor287
/-- Word of length 138. -/ def factor289 : List Letter := factor288 ++ factor164
/-- Word of length 275. -/ def factor290 : List Letter := factor285 ++ factor289
/-- Word of length 34. -/ def factor291 : List Letter := factor52 ++ factor56
/-- Word of length 68. -/ def factor292 : List Letter := factor291 ++ factor194
/-- Word of length 137. -/ def factor293 : List Letter := factor292 ++ factor288
/-- Word of length 18. -/ def factor294 : List Letter := factor29 ++ factor70
/-- Word of length 35. -/ def factor295 : List Letter := factor160 ++ factor294
/-- Word of length 69. -/ def factor296 : List Letter := factor159 ++ factor295
/-- Word of length 138. -/ def factor297 : List Letter := factor296 ++ factor182
/-- Word of length 275. -/ def factor298 : List Letter := factor293 ++ factor297
/-- Word of length 34. -/ def factor299 : List Letter := factor83 ++ factor85
/-- Word of length 68. -/ def factor300 : List Letter := factor299 ++ factor210
/-- Word of length 137. -/ def factor301 : List Letter := factor300 ++ factor296
/-- Word of length 18. -/ def factor302 : List Letter := factor4 ++ factor96
/-- Word of length 35. -/ def factor303 : List Letter := factor178 ++ factor302
/-- Word of length 69. -/ def factor304 : List Letter := factor177 ++ factor303
/-- Word of length 138. -/ def factor305 : List Letter := factor304 ++ factor199
/-- Word of length 275. -/ def factor306 : List Letter := factor301 ++ factor305
/-- Word of length 34. -/ def factor307 : List Letter := factor108 ++ factor110
/-- Word of length 68. -/ def factor308 : List Letter := factor307 ++ factor226
/-- Word of length 137. -/ def factor309 : List Letter := factor308 ++ factor304
/-- Word of length 18. -/ def factor310 : List Letter := factor11 ++ factor29
/-- Word of length 35. -/ def factor311 : List Letter := factor195 ++ factor310
/-- Word of length 69. -/ def factor312 : List Letter := factor194 ++ factor311
/-- Word of length 138. -/ def factor313 : List Letter := factor312 ++ factor215
/-- Word of length 275. -/ def factor314 : List Letter := factor309 ++ factor313
/-- Word of length 34. -/ def factor315 : List Letter := factor19 ++ factor127
/-- Word of length 68. -/ def factor316 : List Letter := factor315 ++ factor240
/-- Word of length 137. -/ def factor317 : List Letter := factor316 ++ factor312
/-- Word of length 18. -/ def factor318 : List Letter := factor20 ++ factor4
/-- Word of length 35. -/ def factor319 : List Letter := factor211 ++ factor318
/-- Word of length 69. -/ def factor320 : List Letter := factor210 ++ factor319
/-- Word of length 138. -/ def factor321 : List Letter := factor320 ++ factor229
/-- Word of length 275. -/ def factor322 : List Letter := factor317 ++ factor321
/-- Word of length 34. -/ def factor323 : List Letter := factor34 ++ factor143
/-- Word of length 68. -/ def factor324 : List Letter := factor323 ++ factor31
/-- Word of length 137. -/ def factor325 : List Letter := factor324 ++ factor320
/-- Word of length 18. -/ def factor326 : List Letter := factor35 ++ factor11
/-- Word of length 35. -/ def factor327 : List Letter := factor2 ++ factor326
/-- Word of length 69. -/ def factor328 : List Letter := factor226 ++ factor327
/-- Word of length 138. -/ def factor329 : List Letter := factor328 ++ factor243
/-- Word of length 275. -/ def factor330 : List Letter := factor325 ++ factor329
/-- Word of length 34. -/ def factor331 : List Letter := factor66 ++ factor160
/-- Word of length 68. -/ def factor332 : List Letter := factor331 ++ factor43
/-- Word of length 137. -/ def factor333 : List Letter := factor332 ++ factor328
/-- Word of length 18. -/ def factor334 : List Letter := factor8 ++ factor20
/-- Word of length 35. -/ def factor335 : List Letter := factor51 ++ factor334
/-- Word of length 69. -/ def factor336 : List Letter := factor240 ++ factor335
/-- Word of length 138. -/ def factor337 : List Letter := factor336 ++ factor252
/-- Word of length 275. -/ def factor338 : List Letter := factor333 ++ factor337
/-- Word of length 34. -/ def factor339 : List Letter := factor2 ++ factor178
/-- Word of length 68. -/ def factor340 : List Letter := factor339 ++ factor72
/-- Word of length 137. -/ def factor341 : List Letter := factor340 ++ factor336
/-- Word of length 18. -/ def factor342 : List Letter := factor73 ++ factor35
/-- Word of length 35. -/ def factor343 : List Letter := factor82 ++ factor342
/-- Word of length 69. -/ def factor344 : List Letter := factor31 ++ factor343
/-- Word of length 138. -/ def factor345 : List Letter := factor344 ++ factor255
/-- Word of length 275. -/ def factor346 : List Letter := factor341 ++ factor345
/-- Word of length 34. -/ def factor347 : List Letter := factor51 ++ factor195
/-- Word of length 68. -/ def factor348 : List Letter := factor347 ++ factor98
/-- Word of length 137. -/ def factor349 : List Letter := factor348 ++ factor344
/-- Word of length 18. -/ def factor350 : List Letter := factor26 ++ factor8
/-- Word of length 35. -/ def factor351 : List Letter := factor106 ++ factor350
/-- Word of length 69. -/ def factor352 : List Letter := factor43 ++ factor351
/-- Word of length 138. -/ def factor353 : List Letter := factor352 ++ factor261
/-- Word of length 275. -/ def factor354 : List Letter := factor349 ++ factor353
/-- Word of length 34. -/ def factor355 : List Letter := factor82 ++ factor211
/-- Word of length 68. -/ def factor356 : List Letter := factor355 ++ factor120
/-- Word of length 137. -/ def factor357 : List Letter := factor356 ++ factor352
/-- Word of length 18. -/ def factor358 : List Letter := factor39 ++ factor33
/-- Word of length 35. -/ def factor359 : List Letter := factor16 ++ factor358
/-- Word of length 69. -/ def factor360 : List Letter := factor72 ++ factor359
/-- Word of length 138. -/ def factor361 : List Letter := factor360 ++ factor267
/-- Word of length 275. -/ def factor362 : List Letter := factor357 ++ factor361
/-- Word of length 34. -/ def factor363 : List Letter := factor106 ++ factor2
/-- Word of length 68. -/ def factor364 : List Letter := factor363 ++ factor136
/-- Word of length 137. -/ def factor365 : List Letter := factor364 ++ factor360
/-- Word of length 18. -/ def factor366 : List Letter := factor70 ++ factor65
/-- Word of length 35. -/ def factor367 : List Letter := factor30 ++ factor366
/-- Word of length 69. -/ def factor368 : List Letter := factor98 ++ factor367
/-- Word of length 138. -/ def factor369 : List Letter := factor368 ++ factor274
/-- Word of length 275. -/ def factor370 : List Letter := factor365 ++ factor369
/-- Word of length 34. -/ def factor371 : List Letter := factor16 ++ factor51
/-- Word of length 68. -/ def factor372 : List Letter := factor371 ++ factor153
/-- Word of length 137. -/ def factor373 : List Letter := factor372 ++ factor368
/-- Word of length 18. -/ def factor374 : List Letter := factor96 ++ factor1
/-- Word of length 35. -/ def factor375 : List Letter := factor42 ++ factor374
/-- Word of length 69. -/ def factor376 : List Letter := factor120 ++ factor375
/-- Word of length 138. -/ def factor377 : List Letter := factor376 ++ factor281
/-- Word of length 275. -/ def factor378 : List Letter := factor373 ++ factor377
/-- Word of length 34. -/ def factor379 : List Letter := factor30 ++ factor82
/-- Word of length 68. -/ def factor380 : List Letter := factor379 ++ factor171
/-- Word of length 137. -/ def factor381 : List Letter := factor380 ++ factor376
/-- Word of length 35. -/ def factor382 : List Letter := factor12 ++ factor149
/-- Word of length 69. -/ def factor383 : List Letter := factor136 ++ factor382
/-- Word of length 138. -/ def factor384 : List Letter := factor383 ++ factor288
/-- Word of length 275. -/ def factor385 : List Letter := factor381 ++ factor384
/-- Word of length 34. -/ def factor386 : List Letter := factor42 ++ factor106
/-- Word of length 68. -/ def factor387 : List Letter := factor386 ++ factor188
/-- Word of length 137. -/ def factor388 : List Letter := factor387 ++ factor383
/-- Word of length 35. -/ def factor389 : List Letter := factor58 ++ factor167
/-- Word of length 69. -/ def factor390 : List Letter := factor291 ++ factor389
/-- Word of length 138. -/ def factor391 : List Letter := factor390 ++ factor296
/-- Word of length 275. -/ def factor392 : List Letter := factor388 ++ factor391
/-- Word of length 34. -/ def factor393 : List Letter := factor12 ++ factor16
/-- Word of length 68. -/ def factor394 : List Letter := factor393 ++ factor204
/-- Word of length 137. -/ def factor395 : List Letter := factor394 ++ factor390
/-- Word of length 35. -/ def factor396 : List Letter := factor87 ++ factor185
/-- Word of length 69. -/ def factor397 : List Letter := factor299 ++ factor396
/-- Word of length 138. -/ def factor398 : List Letter := factor397 ++ factor304
/-- Word of length 275. -/ def factor399 : List Letter := factor395 ++ factor398
/-- Word of length 34. -/ def factor400 : List Letter := factor58 ++ factor30
/-- Word of length 68. -/ def factor401 : List Letter := factor400 ++ factor220
/-- Word of length 137. -/ def factor402 : List Letter := factor401 ++ factor397
/-- Word of length 69. -/ def factor403 : List Letter := factor307 ++ factor45
/-- Word of length 138. -/ def factor404 : List Letter := factor403 ++ factor312
/-- Word of length 275. -/ def factor405 : List Letter := factor402 ++ factor404
/-- Word of length 34. -/ def factor406 : List Letter := factor87 ++ factor42
/-- Word of length 68. -/ def factor407 : List Letter := factor406 ++ factor234
/-- Word of length 137. -/ def factor408 : List Letter := factor407 ++ factor403
/-- Word of length 69. -/ def factor409 : List Letter := factor315 ++ factor76
/-- Word of length 138. -/ def factor410 : List Letter := factor409 ++ factor320
/-- Word of length 275. -/ def factor411 : List Letter := factor408 ++ factor410
/-- Word of length 68. -/ def factor412 : List Letter := factor13 ++ factor17
/-- Word of length 137. -/ def factor413 : List Letter := factor412 ++ factor409
/-- Word of length 69. -/ def factor414 : List Letter := factor323 ++ factor100
/-- Word of length 138. -/ def factor415 : List Letter := factor414 ++ factor328
/-- Word of length 275. -/ def factor416 : List Letter := factor413 ++ factor415
/-- Word of length 68. -/ def factor417 : List Letter := factor59 ++ factor61
/-- Word of length 137. -/ def factor418 : List Letter := factor417 ++ factor414
/-- Word of length 69. -/ def factor419 : List Letter := factor331 ++ factor122
/-- Word of length 138. -/ def factor420 : List Letter := factor419 ++ factor336
/-- Word of length 275. -/ def factor421 : List Letter := factor418 ++ factor420
/-- Word of length 68. -/ def factor422 : List Letter := factor88 ++ factor90
/-- Word of length 137. -/ def factor423 : List Letter := factor422 ++ factor419
/-- Word of length 69. -/ def factor424 : List Letter := factor339 ++ factor138
/-- Word of length 138. -/ def factor425 : List Letter := factor424 ++ factor344
/-- Word of length 275. -/ def factor426 : List Letter := factor423 ++ factor425
/-- Word of length 68. -/ def factor427 : List Letter := factor111 ++ factor113
/-- Word of length 137. -/ def factor428 : List Letter := factor427 ++ factor424
/-- Word of length 69. -/ def factor429 : List Letter := factor347 ++ factor155
/-- Word of length 138. -/ def factor430 : List Letter := factor429 ++ factor352
/-- Word of length 275. -/ def factor431 : List Letter := factor428 ++ factor430
/-- Word of length 68. -/ def factor432 : List Letter := factor128 ++ factor130
/-- Word of length 137. -/ def factor433 : List Letter := factor432 ++ factor429
/-- Word of length 69. -/ def factor434 : List Letter := factor355 ++ factor173
/-- Word of length 138. -/ def factor435 : List Letter := factor434 ++ factor360
/-- Word of length 275. -/ def factor436 : List Letter := factor433 ++ factor435
/-- Word of length 68. -/ def factor437 : List Letter := factor144 ++ factor146
/-- Word of length 137. -/ def factor438 : List Letter := factor437 ++ factor434
/-- Word of length 18. -/ def factor439 : List Letter := factor81 ++ factor33
/-- Word of length 35. -/ def factor440 : List Letter := factor5 ++ factor439
/-- Word of length 69. -/ def factor441 : List Letter := factor363 ++ factor440
/-- Word of length 138. -/ def factor442 : List Letter := factor441 ++ factor368
/-- Word of length 275. -/ def factor443 : List Letter := factor438 ++ factor442
/-- Word of length 68. -/ def factor444 : List Letter := factor161 ++ factor163
/-- Word of length 35. -/ def factor445 : List Letter := factor5 ++ factor272
/-- Word of length 69. -/ def factor446 : List Letter := factor363 ++ factor445
/-- Word of length 137. -/ def factor447 : List Letter := factor444 ++ factor446
/-- Word of length 18. -/ def factor448 : List Letter := factor105 ++ factor65
/-- Word of length 35. -/ def factor449 : List Letter := factor52 ++ factor448
/-- Word of length 69. -/ def factor450 : List Letter := factor371 ++ factor449
/-- Word of length 138. -/ def factor451 : List Letter := factor450 ++ factor376
/-- Word of length 275. -/ def factor452 : List Letter := factor447 ++ factor451
/-- Word of length 68. -/ def factor453 : List Letter := factor179 ++ factor181
/-- Word of length 35. -/ def factor454 : List Letter := factor52 ++ factor279
/-- Word of length 69. -/ def factor455 : List Letter := factor371 ++ factor454
/-- Word of length 137. -/ def factor456 : List Letter := factor453 ++ factor455
/-- Word of length 18. -/ def factor457 : List Letter := factor15 ++ factor1
/-- Word of length 35. -/ def factor458 : List Letter := factor83 ++ factor457
/-- Word of length 69. -/ def factor459 : List Letter := factor379 ++ factor458
/-- Word of length 138. -/ def factor460 : List Letter := factor459 ++ factor383
/-- Word of length 275. -/ def factor461 : List Letter := factor456 ++ factor460
/-- Word of length 68. -/ def factor462 : List Letter := factor196 ++ factor198
/-- Word of length 35. -/ def factor463 : List Letter := factor83 ++ factor286
/-- Word of length 69. -/ def factor464 : List Letter := factor379 ++ factor463
/-- Word of length 137. -/ def factor465 : List Letter := factor462 ++ factor464
/-- Word of length 35. -/ def factor466 : List Letter := factor108 ++ factor149
/-- Word of length 69. -/ def factor467 : List Letter := factor386 ++ factor466
/-- Word of length 138. -/ def factor468 : List Letter := factor467 ++ factor390
/-- Word of length 275. -/ def factor469 : List Letter := factor465 ++ factor468
/-- Word of length 68. -/ def factor470 : List Letter := factor212 ++ factor214
/-- Word of length 35. -/ def factor471 : List Letter := factor108 ++ factor294
/-- Word of length 69. -/ def factor472 : List Letter := factor386 ++ factor471
/-- Word of length 137. -/ def factor473 : List Letter := factor470 ++ factor472
/-- Word of length 35. -/ def factor474 : List Letter := factor19 ++ factor167
/-- Word of length 69. -/ def factor475 : List Letter := factor393 ++ factor474
/-- Word of length 138. -/ def factor476 : List Letter := factor475 ++ factor397
/-- Word of length 275. -/ def factor477 : List Letter := factor473 ++ factor476
/-- Word of length 68. -/ def factor478 : List Letter := factor6 ++ factor228
/-- Word of length 35. -/ def factor479 : List Letter := factor19 ++ factor302
/-- Word of length 69. -/ def factor480 : List Letter := factor393 ++ factor479
/-- Word of length 137. -/ def factor481 : List Letter := factor478 ++ factor480
/-- Word of length 35. -/ def factor482 : List Letter := factor34 ++ factor185
/-- Word of length 69. -/ def factor483 : List Letter := factor400 ++ factor482
/-- Word of length 138. -/ def factor484 : List Letter := factor483 ++ factor403
/-- Word of length 275. -/ def factor485 : List Letter := factor481 ++ factor484
/-- Word of length 68. -/ def factor486 : List Letter := factor53 ++ factor242
/-- Word of length 35. -/ def factor487 : List Letter := factor34 ++ factor310
/-- Word of length 69. -/ def factor488 : List Letter := factor400 ++ factor487
/-- Word of length 137. -/ def factor489 : List Letter := factor486 ++ factor488
/-- Word of length 35. -/ def factor490 : List Letter := factor66 ++ factor44
/-- Word of length 69. -/ def factor491 : List Letter := factor406 ++ factor490
/-- Word of length 138. -/ def factor492 : List Letter := factor491 ++ factor409
/-- Word of length 275. -/ def factor493 : List Letter := factor489 ++ factor492
/-- Word of length 68. -/ def factor494 : List Letter := factor84 ++ factor251
/-- Word of length 35. -/ def factor495 : List Letter := factor66 ++ factor318
/-- Word of length 69. -/ def factor496 : List Letter := factor406 ++ factor495
/-- Word of length 137. -/ def factor497 : List Letter := factor494 ++ factor496
/-- Word of length 35. -/ def factor498 : List Letter := factor2 ++ factor75
/-- Word of length 69. -/ def factor499 : List Letter := factor13 ++ factor498
/-- Word of length 138. -/ def factor500 : List Letter := factor499 ++ factor414
/-- Word of length 275. -/ def factor501 : List Letter := factor497 ++ factor500
/-- Word of length 68. -/ def factor502 : List Letter := factor109 ++ factor6
/-- Word of length 69. -/ def factor503 : List Letter := factor13 ++ factor327
/-- Word of length 137. -/ def factor504 : List Letter := factor502 ++ factor503
/-- Word of length 35. -/ def factor505 : List Letter := factor51 ++ factor99
/-- Word of length 69. -/ def factor506 : List Letter := factor59 ++ factor505
/-- Word of length 138. -/ def factor507 : List Letter := factor506 ++ factor419
/-- Word of length 275. -/ def factor508 : List Letter := factor504 ++ factor507
/-- Word of length 68. -/ def factor509 : List Letter := factor126 ++ factor53
/-- Word of length 69. -/ def factor510 : List Letter := factor59 ++ factor335
/-- Word of length 137. -/ def factor511 : List Letter := factor509 ++ factor510
/-- Word of length 35. -/ def factor512 : List Letter := factor82 ++ factor121
/-- Word of length 69. -/ def factor513 : List Letter := factor88 ++ factor512
/-- Word of length 138. -/ def factor514 : List Letter := factor513 ++ factor424
/-- Word of length 275. -/ def factor515 : List Letter := factor511 ++ factor514
/-- Word of length 68. -/ def factor516 : List Letter := factor142 ++ factor84
/-- Word of length 69. -/ def factor517 : List Letter := factor88 ++ factor343
/-- Word of length 137. -/ def factor518 : List Letter := factor516 ++ factor517
/-- Word of length 35. -/ def factor519 : List Letter := factor106 ++ factor137
/-- Word of length 69. -/ def factor520 : List Letter := factor111 ++ factor519
/-- Word of length 138. -/ def factor521 : List Letter := factor520 ++ factor429
/-- Word of length 275. -/ def factor522 : List Letter := factor518 ++ factor521
/-- Word of length 68. -/ def factor523 : List Letter := factor159 ++ factor109
/-- Word of length 69. -/ def factor524 : List Letter := factor111 ++ factor351
/-- Word of length 137. -/ def factor525 : List Letter := factor523 ++ factor524
/-- Word of length 35. -/ def factor526 : List Letter := factor16 ++ factor154
/-- Word of length 69. -/ def factor527 : List Letter := factor128 ++ factor526
/-- Word of length 138. -/ def factor528 : List Letter := factor527 ++ factor434
/-- Word of length 275. -/ def factor529 : List Letter := factor525 ++ factor528
/-- Word of length 68. -/ def factor530 : List Letter := factor177 ++ factor126
/-- Word of length 69. -/ def factor531 : List Letter := factor128 ++ factor359
/-- Word of length 137. -/ def factor532 : List Letter := factor530 ++ factor531
/-- Word of length 35. -/ def factor533 : List Letter := factor30 ++ factor172
/-- Word of length 69. -/ def factor534 : List Letter := factor144 ++ factor533
/-- Word of length 69. -/ def factor535 : List Letter := factor363 ++ factor190
/-- Word of length 138. -/ def factor536 : List Letter := factor534 ++ factor535
/-- Word of length 275. -/ def factor537 : List Letter := factor532 ++ factor536
/-- Word of length 68. -/ def factor538 : List Letter := factor194 ++ factor142
/-- Word of length 69. -/ def factor539 : List Letter := factor144 ++ factor367
/-- Word of length 137. -/ def factor540 : List Letter := factor538 ++ factor539
/-- Word of length 35. -/ def factor541 : List Letter := factor42 ++ factor272
/-- Word of length 69. -/ def factor542 : List Letter := factor161 ++ factor541
/-- Word of length 69. -/ def factor543 : List Letter := factor371 ++ factor206
/-- Word of length 138. -/ def factor544 : List Letter := factor542 ++ factor543
/-- Word of length 275. -/ def factor545 : List Letter := factor540 ++ factor544
/-- Word of length 68. -/ def factor546 : List Letter := factor210 ++ factor159
/-- Word of length 69. -/ def factor547 : List Letter := factor161 ++ factor375
/-- Word of length 137. -/ def factor548 : List Letter := factor546 ++ factor547
/-- Word of length 35. -/ def factor549 : List Letter := factor12 ++ factor279
/-- Word of length 69. -/ def factor550 : List Letter := factor179 ++ factor549
/-- Word of length 69. -/ def factor551 : List Letter := factor379 ++ factor222
/-- Word of length 138. -/ def factor552 : List Letter := factor550 ++ factor551
/-- Word of length 275. -/ def factor553 : List Letter := factor548 ++ factor552
/-- Word of length 68. -/ def factor554 : List Letter := factor226 ++ factor177
/-- Word of length 69. -/ def factor555 : List Letter := factor179 ++ factor382
/-- Word of length 137. -/ def factor556 : List Letter := factor554 ++ factor555
/-- Word of length 35. -/ def factor557 : List Letter := factor58 ++ factor286
/-- Word of length 69. -/ def factor558 : List Letter := factor196 ++ factor557
/-- Word of length 69. -/ def factor559 : List Letter := factor386 ++ factor236
/-- Word of length 138. -/ def factor560 : List Letter := factor558 ++ factor559
/-- Word of length 275. -/ def factor561 : List Letter := factor556 ++ factor560
/-- Word of length 68. -/ def factor562 : List Letter := factor240 ++ factor194
/-- Word of length 69. -/ def factor563 : List Letter := factor196 ++ factor389
/-- Word of length 137. -/ def factor564 : List Letter := factor562 ++ factor563
/-- Word of length 35. -/ def factor565 : List Letter := factor87 ++ factor294
/-- Word of length 69. -/ def factor566 : List Letter := factor212 ++ factor565
/-- Word of length 69. -/ def factor567 : List Letter := factor393 ++ factor22
/-- Word of length 138. -/ def factor568 : List Letter := factor566 ++ factor567
/-- Word of length 275. -/ def factor569 : List Letter := factor564 ++ factor568
/-- Word of length 68. -/ def factor570 : List Letter := factor31 ++ factor210
/-- Word of length 69. -/ def factor571 : List Letter := factor212 ++ factor396
/-- Word of length 137. -/ def factor572 : List Letter := factor570 ++ factor571
/-- Word of length 35. -/ def factor573 : List Letter := factor9 ++ factor302
/-- Word of length 69. -/ def factor574 : List Letter := factor6 ++ factor573
/-- Word of length 69. -/ def factor575 : List Letter := factor400 ++ factor37
/-- Word of length 138. -/ def factor576 : List Letter := factor574 ++ factor575
/-- Word of length 275. -/ def factor577 : List Letter := factor572 ++ factor576
/-- Word of length 68. -/ def factor578 : List Letter := factor43 ++ factor226
/-- Word of length 69. -/ def factor579 : List Letter := factor6 ++ factor45
/-- Word of length 137. -/ def factor580 : List Letter := factor578 ++ factor579
/-- Word of length 35. -/ def factor581 : List Letter := factor152 ++ factor310
/-- Word of length 69. -/ def factor582 : List Letter := factor53 ++ factor581
/-- Word of length 69. -/ def factor583 : List Letter := factor406 ++ factor68
/-- Word of length 138. -/ def factor584 : List Letter := factor582 ++ factor583
/-- Word of length 275. -/ def factor585 : List Letter := factor580 ++ factor584
/-- Word of length 68. -/ def factor586 : List Letter := factor72 ++ factor240
/-- Word of length 69. -/ def factor587 : List Letter := factor53 ++ factor76
/-- Word of length 137. -/ def factor588 : List Letter := factor586 ++ factor587
/-- Word of length 35. -/ def factor589 : List Letter := factor170 ++ factor318
/-- Word of length 69. -/ def factor590 : List Letter := factor84 ++ factor589
/-- Word of length 69. -/ def factor591 : List Letter := factor13 ++ factor94
/-- Word of length 138. -/ def factor592 : List Letter := factor590 ++ factor591
/-- Word of length 275. -/ def factor593 : List Letter := factor588 ++ factor592
/-- Word of length 68. -/ def factor594 : List Letter := factor98 ++ factor31
/-- Word of length 69. -/ def factor595 : List Letter := factor84 ++ factor100
/-- Word of length 137. -/ def factor596 : List Letter := factor594 ++ factor595
/-- Word of length 69. -/ def factor597 : List Letter := factor109 ++ factor327
/-- Word of length 69. -/ def factor598 : List Letter := factor59 ++ factor117
/-- Word of length 138. -/ def factor599 : List Letter := factor597 ++ factor598
/-- Word of length 275. -/ def factor600 : List Letter := factor596 ++ factor599
/-- Word of length 68. -/ def factor601 : List Letter := factor120 ++ factor43
/-- Word of length 69. -/ def factor602 : List Letter := factor109 ++ factor122
/-- Word of length 137. -/ def factor603 : List Letter := factor601 ++ factor602
/-- Word of length 69. -/ def factor604 : List Letter := factor126 ++ factor335
/-- Word of length 69. -/ def factor605 : List Letter := factor88 ++ factor134
/-- Word of length 138. -/ def factor606 : List Letter := factor604 ++ factor605
/-- Word of length 275. -/ def factor607 : List Letter := factor603 ++ factor606
/-- Word of length 68. -/ def factor608 : List Letter := factor136 ++ factor72
/-- Word of length 69. -/ def factor609 : List Letter := factor126 ++ factor138
/-- Word of length 137. -/ def factor610 : List Letter := factor608 ++ factor609
/-- Word of length 69. -/ def factor611 : List Letter := factor142 ++ factor343
/-- Word of length 69. -/ def factor612 : List Letter := factor111 ++ factor150
/-- Word of length 138. -/ def factor613 : List Letter := factor611 ++ factor612
/-- Word of length 275. -/ def factor614 : List Letter := factor610 ++ factor613
/-- Word of length 68. -/ def factor615 : List Letter := factor153 ++ factor98
/-- Word of length 69. -/ def factor616 : List Letter := factor142 ++ factor155
/-- Word of length 137. -/ def factor617 : List Letter := factor615 ++ factor616
/-- Word of length 69. -/ def factor618 : List Letter := factor159 ++ factor351
/-- Word of length 69. -/ def factor619 : List Letter := factor128 ++ factor168
/-- Word of length 138. -/ def factor620 : List Letter := factor618 ++ factor619
/-- Word of length 275. -/ def factor621 : List Letter := factor617 ++ factor620
/-- Word of length 68. -/ def factor622 : List Letter := factor171 ++ factor120
/-- Word of length 69. -/ def factor623 : List Letter := factor159 ++ factor173
/-- Word of length 137. -/ def factor624 : List Letter := factor622 ++ factor623
/-- Word of length 69. -/ def factor625 : List Letter := factor177 ++ factor359
/-- Word of length 69. -/ def factor626 : List Letter := factor144 ++ factor186
/-- Word of length 138. -/ def factor627 : List Letter := factor625 ++ factor626
/-- Word of length 275. -/ def factor628 : List Letter := factor624 ++ factor627
/-- Word of length 68. -/ def factor629 : List Letter := factor188 ++ factor136
/-- Word of length 69. -/ def factor630 : List Letter := factor177 ++ factor190
/-- Word of length 137. -/ def factor631 : List Letter := factor629 ++ factor630
/-- Word of length 69. -/ def factor632 : List Letter := factor194 ++ factor367
/-- Word of length 69. -/ def factor633 : List Letter := factor161 ++ factor202
/-- Word of length 138. -/ def factor634 : List Letter := factor632 ++ factor633
/-- Word of length 275. -/ def factor635 : List Letter := factor631 ++ factor634
/-- Word of length 68. -/ def factor636 : List Letter := factor204 ++ factor291
/-- Word of length 69. -/ def factor637 : List Letter := factor194 ++ factor206
/-- Word of length 137. -/ def factor638 : List Letter := factor636 ++ factor637
/-- Word of length 69. -/ def factor639 : List Letter := factor210 ++ factor375
/-- Word of length 69. -/ def factor640 : List Letter := factor179 ++ factor218
/-- Word of length 138. -/ def factor641 : List Letter := factor639 ++ factor640
/-- Word of length 275. -/ def factor642 : List Letter := factor638 ++ factor641
/-- Word of length 68. -/ def factor643 : List Letter := factor220 ++ factor299
/-- Word of length 69. -/ def factor644 : List Letter := factor210 ++ factor222
/-- Word of length 137. -/ def factor645 : List Letter := factor643 ++ factor644
/-- Word of length 69. -/ def factor646 : List Letter := factor226 ++ factor382
/-- Word of length 69. -/ def factor647 : List Letter := factor196 ++ factor232
/-- Word of length 138. -/ def factor648 : List Letter := factor646 ++ factor647
/-- Word of length 275. -/ def factor649 : List Letter := factor645 ++ factor648
/-- Word of length 68. -/ def factor650 : List Letter := factor234 ++ factor307
/-- Word of length 69. -/ def factor651 : List Letter := factor226 ++ factor236
/-- Word of length 137. -/ def factor652 : List Letter := factor650 ++ factor651
/-- Word of length 69. -/ def factor653 : List Letter := factor240 ++ factor389
/-- Word of length 69. -/ def factor654 : List Letter := factor212 ++ factor246
/-- Word of length 138. -/ def factor655 : List Letter := factor653 ++ factor654
/-- Word of length 275. -/ def factor656 : List Letter := factor652 ++ factor655
/-- Word of length 68. -/ def factor657 : List Letter := factor17 ++ factor315
/-- Word of length 69. -/ def factor658 : List Letter := factor240 ++ factor22
/-- Word of length 137. -/ def factor659 : List Letter := factor657 ++ factor658
/-- Word of length 69. -/ def factor660 : List Letter := factor31 ++ factor396
/-- Word of length 138. -/ def factor661 : List Letter := factor660 ++ factor255
/-- Word of length 275. -/ def factor662 : List Letter := factor659 ++ factor661
/-- Word of length 68. -/ def factor663 : List Letter := factor61 ++ factor323
/-- Word of length 137. -/ def factor664 : List Letter := factor663 ++ factor38
/-- Word of length 138. -/ def factor665 : List Letter := factor46 ++ factor261
/-- Word of length 275. -/ def factor666 : List Letter := factor664 ++ factor665
/-- Word of length 68. -/ def factor667 : List Letter := factor90 ++ factor331
/-- Word of length 137. -/ def factor668 : List Letter := factor667 ++ factor69
/-- Word of length 138. -/ def factor669 : List Letter := factor77 ++ factor267
/-- Word of length 275. -/ def factor670 : List Letter := factor668 ++ factor669
/-- Word of length 68. -/ def factor671 : List Letter := factor113 ++ factor339
/-- Word of length 137. -/ def factor672 : List Letter := factor671 ++ factor95
/-- Word of length 138. -/ def factor673 : List Letter := factor101 ++ factor274
/-- Word of length 275. -/ def factor674 : List Letter := factor672 ++ factor673
/-- Word of length 68. -/ def factor675 : List Letter := factor130 ++ factor347
/-- Word of length 137. -/ def factor676 : List Letter := factor675 ++ factor118
/-- Word of length 138. -/ def factor677 : List Letter := factor123 ++ factor281
/-- Word of length 275. -/ def factor678 : List Letter := factor676 ++ factor677
/-- Word of length 68. -/ def factor679 : List Letter := factor146 ++ factor355
/-- Word of length 137. -/ def factor680 : List Letter := factor679 ++ factor135
/-- Word of length 138. -/ def factor681 : List Letter := factor139 ++ factor288
/-- Word of length 275. -/ def factor682 : List Letter := factor680 ++ factor681
/-- Word of length 68. -/ def factor683 : List Letter := factor163 ++ factor363
/-- Word of length 137. -/ def factor684 : List Letter := factor683 ++ factor151
/-- Word of length 138. -/ def factor685 : List Letter := factor156 ++ factor296
/-- Word of length 275. -/ def factor686 : List Letter := factor684 ++ factor685
/-- Word of length 68. -/ def factor687 : List Letter := factor181 ++ factor371
/-- Word of length 137. -/ def factor688 : List Letter := factor687 ++ factor169
/-- Word of length 138. -/ def factor689 : List Letter := factor174 ++ factor304
/-- Word of length 275. -/ def factor690 : List Letter := factor688 ++ factor689
/-- Word of length 68. -/ def factor691 : List Letter := factor198 ++ factor379
/-- Word of length 137. -/ def factor692 : List Letter := factor691 ++ factor187
/-- Word of length 138. -/ def factor693 : List Letter := factor191 ++ factor312
/-- Word of length 275. -/ def factor694 : List Letter := factor692 ++ factor693
/-- Word of length 68. -/ def factor695 : List Letter := factor214 ++ factor386
/-- Word of length 137. -/ def factor696 : List Letter := factor695 ++ factor203
/-- Word of length 138. -/ def factor697 : List Letter := factor207 ++ factor320
/-- Word of length 275. -/ def factor698 : List Letter := factor696 ++ factor697
/-- Word of length 68. -/ def factor699 : List Letter := factor228 ++ factor393
/-- Word of length 137. -/ def factor700 : List Letter := factor699 ++ factor219
/-- Word of length 138. -/ def factor701 : List Letter := factor223 ++ factor328
/-- Word of length 275. -/ def factor702 : List Letter := factor700 ++ factor701
/-- Word of length 68. -/ def factor703 : List Letter := factor242 ++ factor400
/-- Word of length 137. -/ def factor704 : List Letter := factor703 ++ factor233
/-- Word of length 138. -/ def factor705 : List Letter := factor237 ++ factor336
/-- Word of length 275. -/ def factor706 : List Letter := factor704 ++ factor705
/-- Word of length 68. -/ def factor707 : List Letter := factor251 ++ factor406
/-- Word of length 137. -/ def factor708 : List Letter := factor707 ++ factor247
/-- Word of length 138. -/ def factor709 : List Letter := factor23 ++ factor344
/-- Word of length 275. -/ def factor710 : List Letter := factor708 ++ factor709
/-- Word of length 137. -/ def factor711 : List Letter := factor14 ++ factor255
/-- Word of length 138. -/ def factor712 : List Letter := factor62 ++ factor352
/-- Word of length 275. -/ def factor713 : List Letter := factor711 ++ factor712
/-- Word of length 137. -/ def factor714 : List Letter := factor60 ++ factor261
/-- Word of length 138. -/ def factor715 : List Letter := factor91 ++ factor360
/-- Word of length 275. -/ def factor716 : List Letter := factor714 ++ factor715
/-- Word of length 137. -/ def factor717 : List Letter := factor89 ++ factor267
/-- Word of length 138. -/ def factor718 : List Letter := factor114 ++ factor368
/-- Word of length 275. -/ def factor719 : List Letter := factor717 ++ factor718
/-- Word of length 137. -/ def factor720 : List Letter := factor112 ++ factor274
/-- Word of length 138. -/ def factor721 : List Letter := factor131 ++ factor376
/-- Word of length 275. -/ def factor722 : List Letter := factor720 ++ factor721
/-- Word of length 137. -/ def factor723 : List Letter := factor129 ++ factor281
/-- Word of length 138. -/ def factor724 : List Letter := factor147 ++ factor383
/-- Word of length 275. -/ def factor725 : List Letter := factor723 ++ factor724
/-- Word of length 137. -/ def factor726 : List Letter := factor145 ++ factor288
/-- Word of length 138. -/ def factor727 : List Letter := factor164 ++ factor390
/-- Word of length 275. -/ def factor728 : List Letter := factor726 ++ factor727
/-- Word of length 137. -/ def factor729 : List Letter := factor162 ++ factor296
/-- Word of length 138. -/ def factor730 : List Letter := factor182 ++ factor397
/-- Word of length 275. -/ def factor731 : List Letter := factor729 ++ factor730
/-- Word of length 137. -/ def factor732 : List Letter := factor180 ++ factor304
/-- Word of length 138. -/ def factor733 : List Letter := factor199 ++ factor403
/-- Word of length 275. -/ def factor734 : List Letter := factor732 ++ factor733
/-- Word of length 137. -/ def factor735 : List Letter := factor197 ++ factor312
/-- Word of length 138. -/ def factor736 : List Letter := factor215 ++ factor409
/-- Word of length 275. -/ def factor737 : List Letter := factor735 ++ factor736
/-- Word of length 137. -/ def factor738 : List Letter := factor213 ++ factor320
/-- Word of length 138. -/ def factor739 : List Letter := factor229 ++ factor414
/-- Word of length 275. -/ def factor740 : List Letter := factor738 ++ factor739
/-- Word of length 137. -/ def factor741 : List Letter := factor227 ++ factor328
/-- Word of length 138. -/ def factor742 : List Letter := factor243 ++ factor419
/-- Word of length 275. -/ def factor743 : List Letter := factor741 ++ factor742
/-- Word of length 137. -/ def factor744 : List Letter := factor241 ++ factor336
/-- Word of length 138. -/ def factor745 : List Letter := factor252 ++ factor424
/-- Word of length 275. -/ def factor746 : List Letter := factor744 ++ factor745
/-- Word of length 137. -/ def factor747 : List Letter := factor250 ++ factor344
/-- Word of length 138. -/ def factor748 : List Letter := factor255 ++ factor429
/-- Word of length 275. -/ def factor749 : List Letter := factor747 ++ factor748
/-- Word of length 137. -/ def factor750 : List Letter := factor258 ++ factor352
/-- Word of length 138. -/ def factor751 : List Letter := factor261 ++ factor434
/-- Word of length 275. -/ def factor752 : List Letter := factor750 ++ factor751
/-- Word of length 137. -/ def factor753 : List Letter := factor264 ++ factor360
/-- Word of length 138. -/ def factor754 : List Letter := factor267 ++ factor441
/-- Word of length 275. -/ def factor755 : List Letter := factor753 ++ factor754
/-- Word of length 137. -/ def factor756 : List Letter := factor270 ++ factor368
/-- Word of length 138. -/ def factor757 : List Letter := factor274 ++ factor450
/-- Word of length 275. -/ def factor758 : List Letter := factor756 ++ factor757
/-- Word of length 137. -/ def factor759 : List Letter := factor277 ++ factor376
/-- Word of length 138. -/ def factor760 : List Letter := factor281 ++ factor459
/-- Word of length 275. -/ def factor761 : List Letter := factor759 ++ factor760
/-- Word of length 137. -/ def factor762 : List Letter := factor284 ++ factor383
/-- Word of length 138. -/ def factor763 : List Letter := factor288 ++ factor467
/-- Word of length 275. -/ def factor764 : List Letter := factor762 ++ factor763
/-- Word of length 137. -/ def factor765 : List Letter := factor292 ++ factor390
/-- Word of length 138. -/ def factor766 : List Letter := factor296 ++ factor475
/-- Word of length 275. -/ def factor767 : List Letter := factor765 ++ factor766
/-- Word of length 137. -/ def factor768 : List Letter := factor300 ++ factor397
/-- Word of length 138. -/ def factor769 : List Letter := factor304 ++ factor483
/-- Word of length 275. -/ def factor770 : List Letter := factor768 ++ factor769
/-- Word of length 137. -/ def factor771 : List Letter := factor308 ++ factor403
/-- Word of length 138. -/ def factor772 : List Letter := factor312 ++ factor491
/-- Word of length 275. -/ def factor773 : List Letter := factor771 ++ factor772
/-- Word of length 137. -/ def factor774 : List Letter := factor316 ++ factor409
/-- Word of length 138. -/ def factor775 : List Letter := factor320 ++ factor499
/-- Word of length 275. -/ def factor776 : List Letter := factor774 ++ factor775
/-- Word of length 137. -/ def factor777 : List Letter := factor324 ++ factor414
/-- Word of length 138. -/ def factor778 : List Letter := factor328 ++ factor506
/-- Word of length 275. -/ def factor779 : List Letter := factor777 ++ factor778
/-- Word of length 137. -/ def factor780 : List Letter := factor332 ++ factor419
/-- Word of length 138. -/ def factor781 : List Letter := factor336 ++ factor513
/-- Word of length 275. -/ def factor782 : List Letter := factor780 ++ factor781
/-- Word of length 137. -/ def factor783 : List Letter := factor340 ++ factor424
/-- Word of length 138. -/ def factor784 : List Letter := factor344 ++ factor520
/-- Word of length 275. -/ def factor785 : List Letter := factor783 ++ factor784
/-- Word of length 137. -/ def factor786 : List Letter := factor348 ++ factor429
/-- Word of length 138. -/ def factor787 : List Letter := factor352 ++ factor527
/-- Word of length 275. -/ def factor788 : List Letter := factor786 ++ factor787
/-- Word of length 137. -/ def factor789 : List Letter := factor356 ++ factor434
/-- Word of length 138. -/ def factor790 : List Letter := factor360 ++ factor534
/-- Word of length 275. -/ def factor791 : List Letter := factor789 ++ factor790
/-- Word of length 137. -/ def factor792 : List Letter := factor364 ++ factor441
/-- Word of length 138. -/ def factor793 : List Letter := factor368 ++ factor542
/-- Word of length 275. -/ def factor794 : List Letter := factor792 ++ factor793
/-- Word of length 68. -/ def factor795 : List Letter := factor371 ++ factor166
/-- Word of length 137. -/ def factor796 : List Letter := factor795 ++ factor450
/-- Word of length 138. -/ def factor797 : List Letter := factor376 ++ factor550
/-- Word of length 275. -/ def factor798 : List Letter := factor796 ++ factor797
/-- Word of length 68. -/ def factor799 : List Letter := factor379 ++ factor184
/-- Word of length 137. -/ def factor800 : List Letter := factor799 ++ factor459
/-- Word of length 138. -/ def factor801 : List Letter := factor383 ++ factor558
/-- Word of length 275. -/ def factor802 : List Letter := factor800 ++ factor801
/-- Word of length 68. -/ def factor803 : List Letter := factor386 ++ factor201
/-- Word of length 137. -/ def factor804 : List Letter := factor803 ++ factor467
/-- Word of length 138. -/ def factor805 : List Letter := factor390 ++ factor566
/-- Word of length 275. -/ def factor806 : List Letter := factor804 ++ factor805
/-- Word of length 68. -/ def factor807 : List Letter := factor393 ++ factor217
/-- Word of length 137. -/ def factor808 : List Letter := factor807 ++ factor475
/-- Word of length 138. -/ def factor809 : List Letter := factor397 ++ factor574
/-- Word of length 275. -/ def factor810 : List Letter := factor808 ++ factor809
/-- Word of length 68. -/ def factor811 : List Letter := factor400 ++ factor231
/-- Word of length 137. -/ def factor812 : List Letter := factor811 ++ factor483
/-- Word of length 138. -/ def factor813 : List Letter := factor403 ++ factor582
/-- Word of length 275. -/ def factor814 : List Letter := factor812 ++ factor813
/-- Word of length 68. -/ def factor815 : List Letter := factor406 ++ factor245
/-- Word of length 137. -/ def factor816 : List Letter := factor815 ++ factor491
/-- Word of length 138. -/ def factor817 : List Letter := factor409 ++ factor590
/-- Word of length 275. -/ def factor818 : List Letter := factor816 ++ factor817
/-- Word of length 68. -/ def factor819 : List Letter := factor13 ++ factor6
/-- Word of length 137. -/ def factor820 : List Letter := factor819 ++ factor499
/-- Word of length 138. -/ def factor821 : List Letter := factor414 ++ factor597
/-- Word of length 275. -/ def factor822 : List Letter := factor820 ++ factor821
/-- Word of length 68. -/ def factor823 : List Letter := factor59 ++ factor53
/-- Word of length 137. -/ def factor824 : List Letter := factor823 ++ factor506
/-- Word of length 138. -/ def factor825 : List Letter := factor419 ++ factor604
/-- Word of length 275. -/ def factor826 : List Letter := factor824 ++ factor825
/-- Word of length 68. -/ def factor827 : List Letter := factor88 ++ factor84
/-- Word of length 137. -/ def factor828 : List Letter := factor827 ++ factor513
/-- Word of length 138. -/ def factor829 : List Letter := factor424 ++ factor611
/-- Word of length 275. -/ def factor830 : List Letter := factor828 ++ factor829
/-- Word of length 68. -/ def factor831 : List Letter := factor111 ++ factor109
/-- Word of length 137. -/ def factor832 : List Letter := factor831 ++ factor520
/-- Word of length 138. -/ def factor833 : List Letter := factor429 ++ factor618
/-- Word of length 275. -/ def factor834 : List Letter := factor832 ++ factor833
/-- Word of length 68. -/ def factor835 : List Letter := factor128 ++ factor126
/-- Word of length 137. -/ def factor836 : List Letter := factor835 ++ factor527
/-- Word of length 138. -/ def factor837 : List Letter := factor434 ++ factor625
/-- Word of length 275. -/ def factor838 : List Letter := factor836 ++ factor837
/-- Word of length 68. -/ def factor839 : List Letter := factor144 ++ factor142
/-- Word of length 137. -/ def factor840 : List Letter := factor839 ++ factor534
/-- Word of length 138. -/ def factor841 : List Letter := factor535 ++ factor632
/-- Word of length 275. -/ def factor842 : List Letter := factor840 ++ factor841
/-- Word of length 68. -/ def factor843 : List Letter := factor161 ++ factor159
/-- Word of length 137. -/ def factor844 : List Letter := factor843 ++ factor542
/-- Word of length 138. -/ def factor845 : List Letter := factor543 ++ factor639
/-- Word of length 275. -/ def factor846 : List Letter := factor844 ++ factor845
/-- Word of length 68. -/ def factor847 : List Letter := factor179 ++ factor177
/-- Word of length 137. -/ def factor848 : List Letter := factor847 ++ factor550
/-- Word of length 138. -/ def factor849 : List Letter := factor551 ++ factor646
/-- Word of length 275. -/ def factor850 : List Letter := factor848 ++ factor849
/-- Word of length 68. -/ def factor851 : List Letter := factor196 ++ factor194
/-- Word of length 137. -/ def factor852 : List Letter := factor851 ++ factor558
/-- Word of length 138. -/ def factor853 : List Letter := factor559 ++ factor653
/-- Word of length 275. -/ def factor854 : List Letter := factor852 ++ factor853
/-- Word of length 68. -/ def factor855 : List Letter := factor212 ++ factor210
/-- Word of length 137. -/ def factor856 : List Letter := factor855 ++ factor566
/-- Word of length 138. -/ def factor857 : List Letter := factor567 ++ factor660
/-- Word of length 275. -/ def factor858 : List Letter := factor856 ++ factor857
/-- Word of length 68. -/ def factor859 : List Letter := factor6 ++ factor226
/-- Word of length 137. -/ def factor860 : List Letter := factor859 ++ factor574
/-- Word of length 138. -/ def factor861 : List Letter := factor575 ++ factor46
/-- Word of length 275. -/ def factor862 : List Letter := factor860 ++ factor861
/-- Word of length 68. -/ def factor863 : List Letter := factor53 ++ factor240
/-- Word of length 137. -/ def factor864 : List Letter := factor863 ++ factor582
/-- Word of length 138. -/ def factor865 : List Letter := factor583 ++ factor77
/-- Word of length 275. -/ def factor866 : List Letter := factor864 ++ factor865
/-- Word of length 68. -/ def factor867 : List Letter := factor84 ++ factor31
/-- Word of length 137. -/ def factor868 : List Letter := factor867 ++ factor590
/-- Word of length 138. -/ def factor869 : List Letter := factor591 ++ factor101
/-- Word of length 275. -/ def factor870 : List Letter := factor868 ++ factor869
/-- Word of length 68. -/ def factor871 : List Letter := factor109 ++ factor43
/-- Word of length 137. -/ def factor872 : List Letter := factor871 ++ factor597
/-- Word of length 138. -/ def factor873 : List Letter := factor598 ++ factor123
/-- Word of length 275. -/ def factor874 : List Letter := factor872 ++ factor873
/-- Word of length 68. -/ def factor875 : List Letter := factor126 ++ factor72
/-- Word of length 137. -/ def factor876 : List Letter := factor875 ++ factor604
/-- Word of length 138. -/ def factor877 : List Letter := factor605 ++ factor139
/-- Word of length 275. -/ def factor878 : List Letter := factor876 ++ factor877
/-- Word of length 68. -/ def factor879 : List Letter := factor142 ++ factor98
/-- Word of length 137. -/ def factor880 : List Letter := factor879 ++ factor611
/-- Word of length 138. -/ def factor881 : List Letter := factor612 ++ factor156
/-- Word of length 275. -/ def factor882 : List Letter := factor880 ++ factor881
/-- Word of length 68. -/ def factor883 : List Letter := factor159 ++ factor120
/-- Word of length 137. -/ def factor884 : List Letter := factor883 ++ factor618
/-- Word of length 138. -/ def factor885 : List Letter := factor619 ++ factor174
/-- Word of length 275. -/ def factor886 : List Letter := factor884 ++ factor885
/-- Word of length 68. -/ def factor887 : List Letter := factor177 ++ factor136
/-- Word of length 137. -/ def factor888 : List Letter := factor887 ++ factor625
/-- Word of length 138. -/ def factor889 : List Letter := factor626 ++ factor191
/-- Word of length 275. -/ def factor890 : List Letter := factor888 ++ factor889
/-- Word of length 68. -/ def factor891 : List Letter := factor194 ++ factor291
/-- Word of length 137. -/ def factor892 : List Letter := factor891 ++ factor632
/-- Word of length 138. -/ def factor893 : List Letter := factor633 ++ factor207
/-- Word of length 275. -/ def factor894 : List Letter := factor892 ++ factor893
/-- Word of length 68. -/ def factor895 : List Letter := factor210 ++ factor299
/-- Word of length 137. -/ def factor896 : List Letter := factor895 ++ factor639
/-- Word of length 138. -/ def factor897 : List Letter := factor640 ++ factor223
/-- Word of length 275. -/ def factor898 : List Letter := factor896 ++ factor897
/-- Word of length 68. -/ def factor899 : List Letter := factor226 ++ factor307
/-- Word of length 137. -/ def factor900 : List Letter := factor899 ++ factor646
/-- Word of length 138. -/ def factor901 : List Letter := factor647 ++ factor237
/-- Word of length 275. -/ def factor902 : List Letter := factor900 ++ factor901
/-- Word of length 68. -/ def factor903 : List Letter := factor240 ++ factor315
/-- Word of length 137. -/ def factor904 : List Letter := factor903 ++ factor653
/-- Word of length 138. -/ def factor905 : List Letter := factor654 ++ factor23
/-- Word of length 275. -/ def factor906 : List Letter := factor904 ++ factor905
/-- Word of length 68. -/ def factor907 : List Letter := factor31 ++ factor323
/-- Word of length 137. -/ def factor908 : List Letter := factor907 ++ factor660
/-- Word of length 275. -/ def factor909 : List Letter := factor908 ++ factor256
/-- Word of length 68. -/ def factor910 : List Letter := factor43 ++ factor331
/-- Word of length 137. -/ def factor911 : List Letter := factor910 ++ factor46
/-- Word of length 275. -/ def factor912 : List Letter := factor911 ++ factor262
/-- Word of length 68. -/ def factor913 : List Letter := factor72 ++ factor339
/-- Word of length 137. -/ def factor914 : List Letter := factor913 ++ factor77
/-- Word of length 275. -/ def factor915 : List Letter := factor914 ++ factor268
/-- Word of length 68. -/ def factor916 : List Letter := factor98 ++ factor347
/-- Word of length 137. -/ def factor917 : List Letter := factor916 ++ factor101
/-- Word of length 275. -/ def factor918 : List Letter := factor917 ++ factor275
/-- Word of length 68. -/ def factor919 : List Letter := factor120 ++ factor355
/-- Word of length 137. -/ def factor920 : List Letter := factor919 ++ factor123
/-- Word of length 275. -/ def factor921 : List Letter := factor920 ++ factor282
/-- Word of length 68. -/ def factor922 : List Letter := factor136 ++ factor363
/-- Word of length 137. -/ def factor923 : List Letter := factor922 ++ factor139
/-- Word of length 275. -/ def factor924 : List Letter := factor923 ++ factor289
/-- Word of length 68. -/ def factor925 : List Letter := factor166 ++ factor371
/-- Word of length 137. -/ def factor926 : List Letter := factor925 ++ factor156
/-- Word of length 275. -/ def factor927 : List Letter := factor926 ++ factor297
/-- Word of length 68. -/ def factor928 : List Letter := factor184 ++ factor379
/-- Word of length 137. -/ def factor929 : List Letter := factor928 ++ factor174
/-- Word of length 275. -/ def factor930 : List Letter := factor929 ++ factor305
/-- Word of length 68. -/ def factor931 : List Letter := factor201 ++ factor386
/-- Word of length 137. -/ def factor932 : List Letter := factor931 ++ factor191
/-- Word of length 275. -/ def factor933 : List Letter := factor932 ++ factor313
/-- Word of length 68. -/ def factor934 : List Letter := factor217 ++ factor393
/-- Word of length 137. -/ def factor935 : List Letter := factor934 ++ factor207
/-- Word of length 275. -/ def factor936 : List Letter := factor935 ++ factor321
/-- Word of length 68. -/ def factor937 : List Letter := factor231 ++ factor400
/-- Word of length 137. -/ def factor938 : List Letter := factor937 ++ factor223
/-- Word of length 275. -/ def factor939 : List Letter := factor938 ++ factor329
/-- Word of length 68. -/ def factor940 : List Letter := factor245 ++ factor406
/-- Word of length 137. -/ def factor941 : List Letter := factor940 ++ factor237
/-- Word of length 275. -/ def factor942 : List Letter := factor941 ++ factor337
/-- Word of length 275. -/ def factor943 : List Letter := factor24 ++ factor345
/-- Word of length 275. -/ def factor944 : List Letter := factor63 ++ factor353
/-- Word of length 275. -/ def factor945 : List Letter := factor92 ++ factor361
/-- Word of length 275. -/ def factor946 : List Letter := factor115 ++ factor369
/-- Word of length 275. -/ def factor947 : List Letter := factor132 ++ factor377
/-- Word of length 275. -/ def factor948 : List Letter := factor148 ++ factor384
/-- Word of length 275. -/ def factor949 : List Letter := factor165 ++ factor391
/-- Word of length 275. -/ def factor950 : List Letter := factor183 ++ factor398
/-- Word of length 275. -/ def factor951 : List Letter := factor200 ++ factor404
/-- Word of length 275. -/ def factor952 : List Letter := factor216 ++ factor410
/-- Word of length 275. -/ def factor953 : List Letter := factor230 ++ factor415
/-- Word of length 275. -/ def factor954 : List Letter := factor244 ++ factor420
/-- Word of length 275. -/ def factor955 : List Letter := factor253 ++ factor425
/-- Word of length 275. -/ def factor956 : List Letter := factor259 ++ factor430
/-- Word of length 275. -/ def factor957 : List Letter := factor265 ++ factor435
/-- Word of length 275. -/ def factor958 : List Letter := factor271 ++ factor442
/-- Word of length 275. -/ def factor959 : List Letter := factor278 ++ factor451
/-- Word of length 275. -/ def factor960 : List Letter := factor285 ++ factor460
/-- Word of length 275. -/ def factor961 : List Letter := factor293 ++ factor468
/-- Word of length 275. -/ def factor962 : List Letter := factor301 ++ factor476
/-- Word of length 275. -/ def factor963 : List Letter := factor309 ++ factor484
/-- Word of length 275. -/ def factor964 : List Letter := factor317 ++ factor492
/-- Word of length 275. -/ def factor965 : List Letter := factor325 ++ factor500
/-- Word of length 275. -/ def factor966 : List Letter := factor333 ++ factor507
/-- Word of length 275. -/ def factor967 : List Letter := factor341 ++ factor514
/-- Word of length 275. -/ def factor968 : List Letter := factor349 ++ factor521
/-- Word of length 275. -/ def factor969 : List Letter := factor357 ++ factor528
/-- Word of length 138. -/ def factor970 : List Letter := factor534 ++ factor446
/-- Word of length 275. -/ def factor971 : List Letter := factor365 ++ factor970
/-- Word of length 138. -/ def factor972 : List Letter := factor542 ++ factor455
/-- Word of length 275. -/ def factor973 : List Letter := factor373 ++ factor972
/-- Word of length 138. -/ def factor974 : List Letter := factor550 ++ factor464
/-- Word of length 275. -/ def factor975 : List Letter := factor381 ++ factor974
/-- Word of length 138. -/ def factor976 : List Letter := factor558 ++ factor472
/-- Word of length 275. -/ def factor977 : List Letter := factor388 ++ factor976
/-- Word of length 138. -/ def factor978 : List Letter := factor566 ++ factor480
/-- Word of length 275. -/ def factor979 : List Letter := factor395 ++ factor978
/-- Word of length 138. -/ def factor980 : List Letter := factor574 ++ factor488
/-- Word of length 275. -/ def factor981 : List Letter := factor402 ++ factor980
/-- Word of length 138. -/ def factor982 : List Letter := factor582 ++ factor496
/-- Word of length 275. -/ def factor983 : List Letter := factor408 ++ factor982
/-- Word of length 138. -/ def factor984 : List Letter := factor590 ++ factor503
/-- Word of length 275. -/ def factor985 : List Letter := factor413 ++ factor984
/-- Word of length 138. -/ def factor986 : List Letter := factor597 ++ factor510
/-- Word of length 275. -/ def factor987 : List Letter := factor418 ++ factor986
/-- Word of length 138. -/ def factor988 : List Letter := factor604 ++ factor517
/-- Word of length 275. -/ def factor989 : List Letter := factor423 ++ factor988
/-- Word of length 138. -/ def factor990 : List Letter := factor611 ++ factor524
/-- Word of length 275. -/ def factor991 : List Letter := factor428 ++ factor990
/-- Word of length 138. -/ def factor992 : List Letter := factor618 ++ factor531
/-- Word of length 275. -/ def factor993 : List Letter := factor433 ++ factor992
/-- Word of length 138. -/ def factor994 : List Letter := factor625 ++ factor539
/-- Word of length 275. -/ def factor995 : List Letter := factor438 ++ factor994
/-- Word of length 137. -/ def factor996 : List Letter := factor444 ++ factor535
/-- Word of length 138. -/ def factor997 : List Letter := factor632 ++ factor547
/-- Word of length 275. -/ def factor998 : List Letter := factor996 ++ factor997
/-- Word of length 137. -/ def factor999 : List Letter := factor453 ++ factor543
/-- Word of length 138. -/ def factor1000 : List Letter := factor639 ++ factor555
/-- Word of length 275. -/ def factor1001 : List Letter := factor999 ++ factor1000
/-- Word of length 137. -/ def factor1002 : List Letter := factor462 ++ factor551
/-- Word of length 138. -/ def factor1003 : List Letter := factor646 ++ factor563
/-- Word of length 275. -/ def factor1004 : List Letter := factor1002 ++ factor1003
/-- Word of length 137. -/ def factor1005 : List Letter := factor470 ++ factor559
/-- Word of length 138. -/ def factor1006 : List Letter := factor653 ++ factor571
/-- Word of length 275. -/ def factor1007 : List Letter := factor1005 ++ factor1006
/-- Word of length 137. -/ def factor1008 : List Letter := factor478 ++ factor567
/-- Word of length 138. -/ def factor1009 : List Letter := factor660 ++ factor579
/-- Word of length 275. -/ def factor1010 : List Letter := factor1008 ++ factor1009
/-- Word of length 137. -/ def factor1011 : List Letter := factor486 ++ factor575
/-- Word of length 138. -/ def factor1012 : List Letter := factor46 ++ factor587
/-- Word of length 275. -/ def factor1013 : List Letter := factor1011 ++ factor1012
/-- Word of length 137. -/ def factor1014 : List Letter := factor494 ++ factor583
/-- Word of length 138. -/ def factor1015 : List Letter := factor77 ++ factor595
/-- Word of length 275. -/ def factor1016 : List Letter := factor1014 ++ factor1015
/-- Word of length 137. -/ def factor1017 : List Letter := factor502 ++ factor591
/-- Word of length 138. -/ def factor1018 : List Letter := factor101 ++ factor602
/-- Word of length 275. -/ def factor1019 : List Letter := factor1017 ++ factor1018
/-- Word of length 137. -/ def factor1020 : List Letter := factor509 ++ factor598
/-- Word of length 138. -/ def factor1021 : List Letter := factor123 ++ factor609
/-- Word of length 275. -/ def factor1022 : List Letter := factor1020 ++ factor1021
/-- Word of length 137. -/ def factor1023 : List Letter := factor516 ++ factor605
/-- Word of length 138. -/ def factor1024 : List Letter := factor139 ++ factor616
/-- Word of length 275. -/ def factor1025 : List Letter := factor1023 ++ factor1024
/-- Word of length 137. -/ def factor1026 : List Letter := factor523 ++ factor612
/-- Word of length 138. -/ def factor1027 : List Letter := factor156 ++ factor623
/-- Word of length 275. -/ def factor1028 : List Letter := factor1026 ++ factor1027
/-- Word of length 137. -/ def factor1029 : List Letter := factor530 ++ factor619
/-- Word of length 138. -/ def factor1030 : List Letter := factor174 ++ factor630
/-- Word of length 275. -/ def factor1031 : List Letter := factor1029 ++ factor1030
/-- Word of length 137. -/ def factor1032 : List Letter := factor538 ++ factor626
/-- Word of length 138. -/ def factor1033 : List Letter := factor191 ++ factor637
/-- Word of length 275. -/ def factor1034 : List Letter := factor1032 ++ factor1033
/-- Word of length 137. -/ def factor1035 : List Letter := factor546 ++ factor633
/-- Word of length 138. -/ def factor1036 : List Letter := factor207 ++ factor644
/-- Word of length 275. -/ def factor1037 : List Letter := factor1035 ++ factor1036
/-- Word of length 137. -/ def factor1038 : List Letter := factor554 ++ factor640
/-- Word of length 138. -/ def factor1039 : List Letter := factor223 ++ factor651
/-- Word of length 275. -/ def factor1040 : List Letter := factor1038 ++ factor1039
/-- Word of length 137. -/ def factor1041 : List Letter := factor562 ++ factor647
/-- Word of length 138. -/ def factor1042 : List Letter := factor237 ++ factor658
/-- Word of length 275. -/ def factor1043 : List Letter := factor1041 ++ factor1042
/-- Word of length 137. -/ def factor1044 : List Letter := factor570 ++ factor654
/-- Word of length 138. -/ def factor1045 : List Letter := factor23 ++ factor38
/-- Word of length 275. -/ def factor1046 : List Letter := factor1044 ++ factor1045
/-- Word of length 137. -/ def factor1047 : List Letter := factor578 ++ factor255
/-- Word of length 138. -/ def factor1048 : List Letter := factor62 ++ factor69
/-- Word of length 275. -/ def factor1049 : List Letter := factor1047 ++ factor1048
/-- Word of length 137. -/ def factor1050 : List Letter := factor586 ++ factor261
/-- Word of length 138. -/ def factor1051 : List Letter := factor91 ++ factor95
/-- Word of length 275. -/ def factor1052 : List Letter := factor1050 ++ factor1051
/-- Word of length 137. -/ def factor1053 : List Letter := factor594 ++ factor267
/-- Word of length 138. -/ def factor1054 : List Letter := factor114 ++ factor118
/-- Word of length 275. -/ def factor1055 : List Letter := factor1053 ++ factor1054
/-- Word of length 137. -/ def factor1056 : List Letter := factor601 ++ factor274
/-- Word of length 138. -/ def factor1057 : List Letter := factor131 ++ factor135
/-- Word of length 275. -/ def factor1058 : List Letter := factor1056 ++ factor1057
/-- Word of length 137. -/ def factor1059 : List Letter := factor608 ++ factor281
/-- Word of length 138. -/ def factor1060 : List Letter := factor147 ++ factor151
/-- Word of length 275. -/ def factor1061 : List Letter := factor1059 ++ factor1060
/-- Word of length 137. -/ def factor1062 : List Letter := factor615 ++ factor288
/-- Word of length 138. -/ def factor1063 : List Letter := factor164 ++ factor169
/-- Word of length 275. -/ def factor1064 : List Letter := factor1062 ++ factor1063
/-- Word of length 137. -/ def factor1065 : List Letter := factor622 ++ factor296
/-- Word of length 138. -/ def factor1066 : List Letter := factor182 ++ factor187
/-- Word of length 275. -/ def factor1067 : List Letter := factor1065 ++ factor1066
/-- Word of length 137. -/ def factor1068 : List Letter := factor629 ++ factor304
/-- Word of length 138. -/ def factor1069 : List Letter := factor199 ++ factor203
/-- Word of length 275. -/ def factor1070 : List Letter := factor1068 ++ factor1069
/-- Word of length 137. -/ def factor1071 : List Letter := factor636 ++ factor312
/-- Word of length 138. -/ def factor1072 : List Letter := factor215 ++ factor219
/-- Word of length 275. -/ def factor1073 : List Letter := factor1071 ++ factor1072
/-- Word of length 137. -/ def factor1074 : List Letter := factor643 ++ factor320
/-- Word of length 138. -/ def factor1075 : List Letter := factor229 ++ factor233
/-- Word of length 275. -/ def factor1076 : List Letter := factor1074 ++ factor1075
/-- Word of length 137. -/ def factor1077 : List Letter := factor650 ++ factor328
/-- Word of length 138. -/ def factor1078 : List Letter := factor243 ++ factor247
/-- Word of length 275. -/ def factor1079 : List Letter := factor1077 ++ factor1078
/-- Word of length 137. -/ def factor1080 : List Letter := factor657 ++ factor336
/-- Word of length 138. -/ def factor1081 : List Letter := factor252 ++ factor255
/-- Word of length 275. -/ def factor1082 : List Letter := factor1080 ++ factor1081
/-- Word of length 137. -/ def factor1083 : List Letter := factor663 ++ factor344
/-- Word of length 138. -/ def factor1084 : List Letter := factor255 ++ factor261
/-- Word of length 275. -/ def factor1085 : List Letter := factor1083 ++ factor1084
/-- Word of length 137. -/ def factor1086 : List Letter := factor667 ++ factor352
/-- Word of length 138. -/ def factor1087 : List Letter := factor261 ++ factor267
/-- Word of length 275. -/ def factor1088 : List Letter := factor1086 ++ factor1087
/-- Word of length 137. -/ def factor1089 : List Letter := factor671 ++ factor360
/-- Word of length 138. -/ def factor1090 : List Letter := factor267 ++ factor274
/-- Word of length 275. -/ def factor1091 : List Letter := factor1089 ++ factor1090
/-- Word of length 137. -/ def factor1092 : List Letter := factor675 ++ factor368
/-- Word of length 138. -/ def factor1093 : List Letter := factor274 ++ factor281
/-- Word of length 275. -/ def factor1094 : List Letter := factor1092 ++ factor1093
/-- Word of length 137. -/ def factor1095 : List Letter := factor679 ++ factor376
/-- Word of length 138. -/ def factor1096 : List Letter := factor281 ++ factor288
/-- Word of length 275. -/ def factor1097 : List Letter := factor1095 ++ factor1096
/-- Word of length 137. -/ def factor1098 : List Letter := factor683 ++ factor383
/-- Word of length 138. -/ def factor1099 : List Letter := factor288 ++ factor296
/-- Word of length 275. -/ def factor1100 : List Letter := factor1098 ++ factor1099
/-- Word of length 137. -/ def factor1101 : List Letter := factor687 ++ factor390
/-- Word of length 138. -/ def factor1102 : List Letter := factor296 ++ factor304
/-- Word of length 275. -/ def factor1103 : List Letter := factor1101 ++ factor1102
/-- Word of length 137. -/ def factor1104 : List Letter := factor691 ++ factor397
/-- Word of length 138. -/ def factor1105 : List Letter := factor304 ++ factor312
/-- Word of length 275. -/ def factor1106 : List Letter := factor1104 ++ factor1105
/-- Word of length 137. -/ def factor1107 : List Letter := factor695 ++ factor403
/-- Word of length 138. -/ def factor1108 : List Letter := factor312 ++ factor320
/-- Word of length 275. -/ def factor1109 : List Letter := factor1107 ++ factor1108
/-- Word of length 137. -/ def factor1110 : List Letter := factor699 ++ factor409
/-- Word of length 138. -/ def factor1111 : List Letter := factor320 ++ factor328
/-- Word of length 275. -/ def factor1112 : List Letter := factor1110 ++ factor1111
/-- Word of length 137. -/ def factor1113 : List Letter := factor703 ++ factor414
/-- Word of length 138. -/ def factor1114 : List Letter := factor328 ++ factor336
/-- Word of length 275. -/ def factor1115 : List Letter := factor1113 ++ factor1114
/-- Word of length 137. -/ def factor1116 : List Letter := factor707 ++ factor419
/-- Word of length 138. -/ def factor1117 : List Letter := factor336 ++ factor344
/-- Word of length 275. -/ def factor1118 : List Letter := factor1116 ++ factor1117
/-- Word of length 137. -/ def factor1119 : List Letter := factor14 ++ factor424
/-- Word of length 138. -/ def factor1120 : List Letter := factor344 ++ factor352
/-- Word of length 275. -/ def factor1121 : List Letter := factor1119 ++ factor1120
/-- Word of length 137. -/ def factor1122 : List Letter := factor60 ++ factor429
/-- Word of length 138. -/ def factor1123 : List Letter := factor352 ++ factor360
/-- Word of length 275. -/ def factor1124 : List Letter := factor1122 ++ factor1123
/-- Word of length 137. -/ def factor1125 : List Letter := factor89 ++ factor434
/-- Word of length 138. -/ def factor1126 : List Letter := factor360 ++ factor368
/-- Word of length 275. -/ def factor1127 : List Letter := factor1125 ++ factor1126
/-- Word of length 137. -/ def factor1128 : List Letter := factor112 ++ factor441
/-- Word of length 138. -/ def factor1129 : List Letter := factor368 ++ factor376
/-- Word of length 275. -/ def factor1130 : List Letter := factor1128 ++ factor1129
/-- Word of length 137. -/ def factor1131 : List Letter := factor129 ++ factor450
/-- Word of length 138. -/ def factor1132 : List Letter := factor376 ++ factor383
/-- Word of length 275. -/ def factor1133 : List Letter := factor1131 ++ factor1132
/-- Word of length 137. -/ def factor1134 : List Letter := factor145 ++ factor459
/-- Word of length 138. -/ def factor1135 : List Letter := factor383 ++ factor390
/-- Word of length 275. -/ def factor1136 : List Letter := factor1134 ++ factor1135
/-- Word of length 137. -/ def factor1137 : List Letter := factor162 ++ factor467
/-- Word of length 138. -/ def factor1138 : List Letter := factor390 ++ factor397
/-- Word of length 275. -/ def factor1139 : List Letter := factor1137 ++ factor1138
/-- Word of length 137. -/ def factor1140 : List Letter := factor180 ++ factor475
/-- Word of length 138. -/ def factor1141 : List Letter := factor397 ++ factor403
/-- Word of length 275. -/ def factor1142 : List Letter := factor1140 ++ factor1141
/-- Word of length 137. -/ def factor1143 : List Letter := factor197 ++ factor483
/-- Word of length 138. -/ def factor1144 : List Letter := factor403 ++ factor409
/-- Word of length 275. -/ def factor1145 : List Letter := factor1143 ++ factor1144
/-- Word of length 137. -/ def factor1146 : List Letter := factor213 ++ factor491
/-- Word of length 138. -/ def factor1147 : List Letter := factor409 ++ factor414
/-- Word of length 275. -/ def factor1148 : List Letter := factor1146 ++ factor1147
/-- Word of length 137. -/ def factor1149 : List Letter := factor227 ++ factor499
/-- Word of length 138. -/ def factor1150 : List Letter := factor414 ++ factor419
/-- Word of length 275. -/ def factor1151 : List Letter := factor1149 ++ factor1150
/-- Word of length 137. -/ def factor1152 : List Letter := factor241 ++ factor506
/-- Word of length 138. -/ def factor1153 : List Letter := factor419 ++ factor424
/-- Word of length 275. -/ def factor1154 : List Letter := factor1152 ++ factor1153
/-- Word of length 137. -/ def factor1155 : List Letter := factor250 ++ factor513
/-- Word of length 138. -/ def factor1156 : List Letter := factor424 ++ factor429
/-- Word of length 275. -/ def factor1157 : List Letter := factor1155 ++ factor1156
/-- Word of length 137. -/ def factor1158 : List Letter := factor258 ++ factor520
/-- Word of length 138. -/ def factor1159 : List Letter := factor429 ++ factor434
/-- Word of length 275. -/ def factor1160 : List Letter := factor1158 ++ factor1159
/-- Word of length 137. -/ def factor1161 : List Letter := factor264 ++ factor527
/-- Word of length 138. -/ def factor1162 : List Letter := factor434 ++ factor441
/-- Word of length 275. -/ def factor1163 : List Letter := factor1161 ++ factor1162
/-- Word of length 137. -/ def factor1164 : List Letter := factor270 ++ factor534
/-- Word of length 138. -/ def factor1165 : List Letter := factor446 ++ factor450
/-- Word of length 275. -/ def factor1166 : List Letter := factor1164 ++ factor1165
/-- Word of length 137. -/ def factor1167 : List Letter := factor277 ++ factor542
/-- Word of length 138. -/ def factor1168 : List Letter := factor455 ++ factor459
/-- Word of length 275. -/ def factor1169 : List Letter := factor1167 ++ factor1168
/-- Word of length 137. -/ def factor1170 : List Letter := factor284 ++ factor550
/-- Word of length 138. -/ def factor1171 : List Letter := factor464 ++ factor467
/-- Word of length 275. -/ def factor1172 : List Letter := factor1170 ++ factor1171
/-- Word of length 137. -/ def factor1173 : List Letter := factor292 ++ factor558
/-- Word of length 138. -/ def factor1174 : List Letter := factor472 ++ factor475
/-- Word of length 275. -/ def factor1175 : List Letter := factor1173 ++ factor1174
/-- Word of length 137. -/ def factor1176 : List Letter := factor300 ++ factor566
/-- Word of length 138. -/ def factor1177 : List Letter := factor480 ++ factor483
/-- Word of length 275. -/ def factor1178 : List Letter := factor1176 ++ factor1177
/-- Word of length 137. -/ def factor1179 : List Letter := factor308 ++ factor574
/-- Word of length 138. -/ def factor1180 : List Letter := factor488 ++ factor491
/-- Word of length 275. -/ def factor1181 : List Letter := factor1179 ++ factor1180
/-- Word of length 137. -/ def factor1182 : List Letter := factor316 ++ factor582
/-- Word of length 138. -/ def factor1183 : List Letter := factor496 ++ factor499
/-- Word of length 275. -/ def factor1184 : List Letter := factor1182 ++ factor1183
/-- Word of length 137. -/ def factor1185 : List Letter := factor324 ++ factor590
/-- Word of length 138. -/ def factor1186 : List Letter := factor503 ++ factor506
/-- Word of length 275. -/ def factor1187 : List Letter := factor1185 ++ factor1186
/-- Word of length 137. -/ def factor1188 : List Letter := factor332 ++ factor597
/-- Word of length 138. -/ def factor1189 : List Letter := factor510 ++ factor513
/-- Word of length 275. -/ def factor1190 : List Letter := factor1188 ++ factor1189
/-- Word of length 137. -/ def factor1191 : List Letter := factor340 ++ factor604
/-- Word of length 138. -/ def factor1192 : List Letter := factor517 ++ factor520
/-- Word of length 275. -/ def factor1193 : List Letter := factor1191 ++ factor1192
/-- Word of length 137. -/ def factor1194 : List Letter := factor348 ++ factor611
/-- Word of length 138. -/ def factor1195 : List Letter := factor524 ++ factor527
/-- Word of length 275. -/ def factor1196 : List Letter := factor1194 ++ factor1195
/-- Word of length 137. -/ def factor1197 : List Letter := factor356 ++ factor618
/-- Word of length 138. -/ def factor1198 : List Letter := factor531 ++ factor534
/-- Word of length 275. -/ def factor1199 : List Letter := factor1197 ++ factor1198
/-- Word of length 137. -/ def factor1200 : List Letter := factor364 ++ factor625
/-- Word of length 138. -/ def factor1201 : List Letter := factor539 ++ factor542
/-- Word of length 275. -/ def factor1202 : List Letter := factor1200 ++ factor1201
/-- Word of length 68. -/ def factor1203 : List Letter := factor371 ++ factor291
/-- Word of length 137. -/ def factor1204 : List Letter := factor1203 ++ factor632
/-- Word of length 138. -/ def factor1205 : List Letter := factor547 ++ factor550
/-- Word of length 275. -/ def factor1206 : List Letter := factor1204 ++ factor1205
/-- Word of length 68. -/ def factor1207 : List Letter := factor379 ++ factor299
/-- Word of length 137. -/ def factor1208 : List Letter := factor1207 ++ factor639
/-- Word of length 138. -/ def factor1209 : List Letter := factor555 ++ factor558
/-- Word of length 275. -/ def factor1210 : List Letter := factor1208 ++ factor1209
/-- Word of length 68. -/ def factor1211 : List Letter := factor386 ++ factor307
/-- Word of length 137. -/ def factor1212 : List Letter := factor1211 ++ factor646
/-- Word of length 138. -/ def factor1213 : List Letter := factor563 ++ factor566
/-- Word of length 275. -/ def factor1214 : List Letter := factor1212 ++ factor1213
/-- Word of length 68. -/ def factor1215 : List Letter := factor393 ++ factor315
/-- Word of length 137. -/ def factor1216 : List Letter := factor1215 ++ factor653
/-- Word of length 138. -/ def factor1217 : List Letter := factor571 ++ factor574
/-- Word of length 275. -/ def factor1218 : List Letter := factor1216 ++ factor1217
/-- Word of length 68. -/ def factor1219 : List Letter := factor400 ++ factor323
/-- Word of length 137. -/ def factor1220 : List Letter := factor1219 ++ factor660
/-- Word of length 138. -/ def factor1221 : List Letter := factor579 ++ factor582
/-- Word of length 275. -/ def factor1222 : List Letter := factor1220 ++ factor1221
/-- Word of length 68. -/ def factor1223 : List Letter := factor406 ++ factor331
/-- Word of length 137. -/ def factor1224 : List Letter := factor1223 ++ factor46
/-- Word of length 138. -/ def factor1225 : List Letter := factor587 ++ factor590
/-- Word of length 275. -/ def factor1226 : List Letter := factor1224 ++ factor1225
/-- Word of length 68. -/ def factor1227 : List Letter := factor13 ++ factor339
/-- Word of length 137. -/ def factor1228 : List Letter := factor1227 ++ factor77
/-- Word of length 138. -/ def factor1229 : List Letter := factor595 ++ factor597
/-- Word of length 275. -/ def factor1230 : List Letter := factor1228 ++ factor1229
/-- Word of length 68. -/ def factor1231 : List Letter := factor59 ++ factor347
/-- Word of length 137. -/ def factor1232 : List Letter := factor1231 ++ factor101
/-- Word of length 138. -/ def factor1233 : List Letter := factor602 ++ factor604
/-- Word of length 275. -/ def factor1234 : List Letter := factor1232 ++ factor1233
/-- Word of length 68. -/ def factor1235 : List Letter := factor88 ++ factor355
/-- Word of length 137. -/ def factor1236 : List Letter := factor1235 ++ factor123
/-- Word of length 138. -/ def factor1237 : List Letter := factor609 ++ factor611
/-- Word of length 275. -/ def factor1238 : List Letter := factor1236 ++ factor1237
/-- Word of length 68. -/ def factor1239 : List Letter := factor111 ++ factor363
/-- Word of length 137. -/ def factor1240 : List Letter := factor1239 ++ factor139
/-- Word of length 138. -/ def factor1241 : List Letter := factor616 ++ factor618
/-- Word of length 275. -/ def factor1242 : List Letter := factor1240 ++ factor1241
/-- Word of length 68. -/ def factor1243 : List Letter := factor128 ++ factor371
/-- Word of length 137. -/ def factor1244 : List Letter := factor1243 ++ factor156
/-- Word of length 138. -/ def factor1245 : List Letter := factor623 ++ factor625
/-- Word of length 275. -/ def factor1246 : List Letter := factor1244 ++ factor1245
/-- Word of length 68. -/ def factor1247 : List Letter := factor144 ++ factor379
/-- Word of length 137. -/ def factor1248 : List Letter := factor1247 ++ factor174
/-- Word of length 138. -/ def factor1249 : List Letter := factor630 ++ factor632
/-- Word of length 275. -/ def factor1250 : List Letter := factor1248 ++ factor1249
/-- Word of length 68. -/ def factor1251 : List Letter := factor161 ++ factor386
/-- Word of length 137. -/ def factor1252 : List Letter := factor1251 ++ factor191
/-- Word of length 138. -/ def factor1253 : List Letter := factor637 ++ factor639
/-- Word of length 275. -/ def factor1254 : List Letter := factor1252 ++ factor1253
/-- Word of length 68. -/ def factor1255 : List Letter := factor179 ++ factor393
/-- Word of length 137. -/ def factor1256 : List Letter := factor1255 ++ factor207
/-- Word of length 138. -/ def factor1257 : List Letter := factor644 ++ factor646
/-- Word of length 275. -/ def factor1258 : List Letter := factor1256 ++ factor1257
/-- Word of length 68. -/ def factor1259 : List Letter := factor196 ++ factor400
/-- Word of length 137. -/ def factor1260 : List Letter := factor1259 ++ factor223
/-- Word of length 138. -/ def factor1261 : List Letter := factor651 ++ factor653
/-- Word of length 275. -/ def factor1262 : List Letter := factor1260 ++ factor1261
/-- Word of length 68. -/ def factor1263 : List Letter := factor212 ++ factor406
/-- Word of length 137. -/ def factor1264 : List Letter := factor1263 ++ factor237
/-- Word of length 138. -/ def factor1265 : List Letter := factor658 ++ factor660
/-- Word of length 275. -/ def factor1266 : List Letter := factor1264 ++ factor1265
/-- Word of length 138. -/ def factor1267 : List Letter := factor534 ++ factor441
/-- Word of length 275. -/ def factor1268 : List Letter := factor532 ++ factor1267
/-- Word of length 138. -/ def factor1269 : List Letter := factor542 ++ factor450
/-- Word of length 275. -/ def factor1270 : List Letter := factor540 ++ factor1269
/-- Word of length 138. -/ def factor1271 : List Letter := factor550 ++ factor459
/-- Word of length 275. -/ def factor1272 : List Letter := factor548 ++ factor1271
/-- Word of length 138. -/ def factor1273 : List Letter := factor558 ++ factor467
/-- Word of length 275. -/ def factor1274 : List Letter := factor556 ++ factor1273
/-- Word of length 138. -/ def factor1275 : List Letter := factor566 ++ factor475
/-- Word of length 275. -/ def factor1276 : List Letter := factor564 ++ factor1275
/-- Word of length 138. -/ def factor1277 : List Letter := factor574 ++ factor483
/-- Word of length 275. -/ def factor1278 : List Letter := factor572 ++ factor1277
/-- Word of length 138. -/ def factor1279 : List Letter := factor582 ++ factor491
/-- Word of length 275. -/ def factor1280 : List Letter := factor580 ++ factor1279
/-- Word of length 138. -/ def factor1281 : List Letter := factor590 ++ factor499
/-- Word of length 275. -/ def factor1282 : List Letter := factor588 ++ factor1281
/-- Word of length 138. -/ def factor1283 : List Letter := factor597 ++ factor506
/-- Word of length 275. -/ def factor1284 : List Letter := factor596 ++ factor1283
/-- Word of length 138. -/ def factor1285 : List Letter := factor604 ++ factor513
/-- Word of length 275. -/ def factor1286 : List Letter := factor603 ++ factor1285
/-- Word of length 138. -/ def factor1287 : List Letter := factor611 ++ factor520
/-- Word of length 275. -/ def factor1288 : List Letter := factor610 ++ factor1287
/-- Word of length 138. -/ def factor1289 : List Letter := factor618 ++ factor527
/-- Word of length 275. -/ def factor1290 : List Letter := factor617 ++ factor1289
/-- Word of length 138. -/ def factor1291 : List Letter := factor625 ++ factor534
/-- Word of length 275. -/ def factor1292 : List Letter := factor624 ++ factor1291
/-- Word of length 138. -/ def factor1293 : List Letter := factor632 ++ factor542
/-- Word of length 275. -/ def factor1294 : List Letter := factor631 ++ factor1293
/-- Word of length 138. -/ def factor1295 : List Letter := factor639 ++ factor550
/-- Word of length 275. -/ def factor1296 : List Letter := factor638 ++ factor1295
/-- Word of length 138. -/ def factor1297 : List Letter := factor646 ++ factor558
/-- Word of length 275. -/ def factor1298 : List Letter := factor645 ++ factor1297
/-- Word of length 138. -/ def factor1299 : List Letter := factor653 ++ factor566
/-- Word of length 275. -/ def factor1300 : List Letter := factor652 ++ factor1299
/-- Word of length 138. -/ def factor1301 : List Letter := factor660 ++ factor574
/-- Word of length 275. -/ def factor1302 : List Letter := factor659 ++ factor1301
/-- Word of length 138. -/ def factor1303 : List Letter := factor46 ++ factor582
/-- Word of length 275. -/ def factor1304 : List Letter := factor664 ++ factor1303
/-- Word of length 138. -/ def factor1305 : List Letter := factor77 ++ factor590
/-- Word of length 275. -/ def factor1306 : List Letter := factor668 ++ factor1305
/-- Word of length 138. -/ def factor1307 : List Letter := factor101 ++ factor597
/-- Word of length 275. -/ def factor1308 : List Letter := factor672 ++ factor1307
/-- Word of length 138. -/ def factor1309 : List Letter := factor123 ++ factor604
/-- Word of length 275. -/ def factor1310 : List Letter := factor676 ++ factor1309
/-- Word of length 138. -/ def factor1311 : List Letter := factor139 ++ factor611
/-- Word of length 275. -/ def factor1312 : List Letter := factor680 ++ factor1311
/-- Word of length 138. -/ def factor1313 : List Letter := factor156 ++ factor618
/-- Word of length 275. -/ def factor1314 : List Letter := factor684 ++ factor1313
/-- Word of length 138. -/ def factor1315 : List Letter := factor174 ++ factor625
/-- Word of length 275. -/ def factor1316 : List Letter := factor688 ++ factor1315
/-- Word of length 138. -/ def factor1317 : List Letter := factor191 ++ factor632
/-- Word of length 275. -/ def factor1318 : List Letter := factor692 ++ factor1317
/-- Word of length 138. -/ def factor1319 : List Letter := factor207 ++ factor639
/-- Word of length 275. -/ def factor1320 : List Letter := factor696 ++ factor1319
/-- Word of length 138. -/ def factor1321 : List Letter := factor223 ++ factor646
/-- Word of length 275. -/ def factor1322 : List Letter := factor700 ++ factor1321
/-- Word of length 138. -/ def factor1323 : List Letter := factor237 ++ factor653
/-- Word of length 275. -/ def factor1324 : List Letter := factor704 ++ factor1323
/-- Word of length 138. -/ def factor1325 : List Letter := factor23 ++ factor660
/-- Word of length 275. -/ def factor1326 : List Letter := factor708 ++ factor1325
/-- Word of length 138. -/ def factor1327 : List Letter := factor62 ++ factor46
/-- Word of length 275. -/ def factor1328 : List Letter := factor711 ++ factor1327
/-- Word of length 138. -/ def factor1329 : List Letter := factor91 ++ factor77
/-- Word of length 275. -/ def factor1330 : List Letter := factor714 ++ factor1329
/-- Word of length 138. -/ def factor1331 : List Letter := factor114 ++ factor101
/-- Word of length 275. -/ def factor1332 : List Letter := factor717 ++ factor1331
/-- Word of length 138. -/ def factor1333 : List Letter := factor131 ++ factor123
/-- Word of length 275. -/ def factor1334 : List Letter := factor720 ++ factor1333
/-- Word of length 138. -/ def factor1335 : List Letter := factor147 ++ factor139
/-- Word of length 275. -/ def factor1336 : List Letter := factor723 ++ factor1335
/-- Word of length 138. -/ def factor1337 : List Letter := factor164 ++ factor156
/-- Word of length 275. -/ def factor1338 : List Letter := factor726 ++ factor1337
/-- Word of length 138. -/ def factor1339 : List Letter := factor182 ++ factor174
/-- Word of length 275. -/ def factor1340 : List Letter := factor729 ++ factor1339
/-- Word of length 138. -/ def factor1341 : List Letter := factor199 ++ factor191
/-- Word of length 275. -/ def factor1342 : List Letter := factor732 ++ factor1341
/-- Word of length 138. -/ def factor1343 : List Letter := factor215 ++ factor207
/-- Word of length 275. -/ def factor1344 : List Letter := factor735 ++ factor1343
/-- Word of length 138. -/ def factor1345 : List Letter := factor229 ++ factor223
/-- Word of length 275. -/ def factor1346 : List Letter := factor738 ++ factor1345
/-- Word of length 138. -/ def factor1347 : List Letter := factor243 ++ factor237
/-- Word of length 275. -/ def factor1348 : List Letter := factor741 ++ factor1347
/-- Word of length 138. -/ def factor1349 : List Letter := factor252 ++ factor23
/-- Word of length 275. -/ def factor1350 : List Letter := factor744 ++ factor1349
/-- Word of length 275. -/ def factor1351 : List Letter := factor747 ++ factor256
/-- Word of length 275. -/ def factor1352 : List Letter := factor750 ++ factor262
/-- Word of length 275. -/ def factor1353 : List Letter := factor753 ++ factor268
/-- Word of length 275. -/ def factor1354 : List Letter := factor756 ++ factor275
/-- Word of length 275. -/ def factor1355 : List Letter := factor759 ++ factor282
/-- Word of length 275. -/ def factor1356 : List Letter := factor762 ++ factor289
/-- Word of length 275. -/ def factor1357 : List Letter := factor765 ++ factor297
/-- Word of length 275. -/ def factor1358 : List Letter := factor768 ++ factor305
/-- Word of length 275. -/ def factor1359 : List Letter := factor771 ++ factor313
/-- Word of length 275. -/ def factor1360 : List Letter := factor774 ++ factor321
/-- Word of length 275. -/ def factor1361 : List Letter := factor777 ++ factor329
/-- Word of length 275. -/ def factor1362 : List Letter := factor780 ++ factor337
/-- Word of length 275. -/ def factor1363 : List Letter := factor783 ++ factor345
/-- Word of length 275. -/ def factor1364 : List Letter := factor786 ++ factor353
/-- Word of length 275. -/ def factor1365 : List Letter := factor789 ++ factor361
/-- Word of length 275. -/ def factor1366 : List Letter := factor792 ++ factor369
/-- Word of length 275. -/ def factor1367 : List Letter := factor796 ++ factor377
/-- Word of length 275. -/ def factor1368 : List Letter := factor800 ++ factor384
/-- Word of length 275. -/ def factor1369 : List Letter := factor804 ++ factor391
/-- Word of length 275. -/ def factor1370 : List Letter := factor808 ++ factor398
/-- Word of length 275. -/ def factor1371 : List Letter := factor812 ++ factor404
/-- Word of length 275. -/ def factor1372 : List Letter := factor816 ++ factor410
/-- Word of length 275. -/ def factor1373 : List Letter := factor820 ++ factor415
/-- Word of length 275. -/ def factor1374 : List Letter := factor824 ++ factor420
/-- Word of length 275. -/ def factor1375 : List Letter := factor828 ++ factor425
/-- Word of length 275. -/ def factor1376 : List Letter := factor832 ++ factor430
/-- Word of length 275. -/ def factor1377 : List Letter := factor836 ++ factor435
/-- Word of length 275. -/ def factor1378 : List Letter := factor840 ++ factor442
/-- Word of length 275. -/ def factor1379 : List Letter := factor844 ++ factor451
/-- Word of length 275. -/ def factor1380 : List Letter := factor848 ++ factor460
/-- Word of length 275. -/ def factor1381 : List Letter := factor852 ++ factor468
/-- Word of length 275. -/ def factor1382 : List Letter := factor856 ++ factor476
/-- Word of length 275. -/ def factor1383 : List Letter := factor860 ++ factor484
/-- Word of length 275. -/ def factor1384 : List Letter := factor864 ++ factor492
/-- Word of length 275. -/ def factor1385 : List Letter := factor868 ++ factor500
/-- Word of length 275. -/ def factor1386 : List Letter := factor872 ++ factor507
/-- Word of length 275. -/ def factor1387 : List Letter := factor876 ++ factor514
/-- Word of length 275. -/ def factor1388 : List Letter := factor880 ++ factor521
/-- Word of length 275. -/ def factor1389 : List Letter := factor884 ++ factor528
/-- Word of length 275. -/ def factor1390 : List Letter := factor888 ++ factor970
/-- Word of length 275. -/ def factor1391 : List Letter := factor892 ++ factor972
/-- Word of length 275. -/ def factor1392 : List Letter := factor896 ++ factor974
/-- Word of length 275. -/ def factor1393 : List Letter := factor900 ++ factor976
/-- Word of length 275. -/ def factor1394 : List Letter := factor904 ++ factor978
/-- Word of length 275. -/ def factor1395 : List Letter := factor908 ++ factor980
/-- Word of length 275. -/ def factor1396 : List Letter := factor911 ++ factor982
/-- Word of length 275. -/ def factor1397 : List Letter := factor914 ++ factor984
/-- Word of length 275. -/ def factor1398 : List Letter := factor917 ++ factor986
/-- Word of length 275. -/ def factor1399 : List Letter := factor920 ++ factor988
/-- Word of length 275. -/ def factor1400 : List Letter := factor923 ++ factor990
/-- Word of length 275. -/ def factor1401 : List Letter := factor926 ++ factor992
/-- Word of length 275. -/ def factor1402 : List Letter := factor929 ++ factor994
/-- Word of length 275. -/ def factor1403 : List Letter := factor932 ++ factor997
/-- Word of length 275. -/ def factor1404 : List Letter := factor935 ++ factor1000
/-- Word of length 275. -/ def factor1405 : List Letter := factor938 ++ factor1003
/-- Word of length 275. -/ def factor1406 : List Letter := factor941 ++ factor1006
/-- Word of length 275. -/ def factor1407 : List Letter := factor24 ++ factor1009
/-- Word of length 275. -/ def factor1408 : List Letter := factor63 ++ factor1012
/-- Word of length 275. -/ def factor1409 : List Letter := factor92 ++ factor1015
/-- Word of length 275. -/ def factor1410 : List Letter := factor115 ++ factor1018
/-- Word of length 275. -/ def factor1411 : List Letter := factor132 ++ factor1021
/-- Word of length 275. -/ def factor1412 : List Letter := factor148 ++ factor1024
/-- Word of length 275. -/ def factor1413 : List Letter := factor165 ++ factor1027
/-- Word of length 275. -/ def factor1414 : List Letter := factor183 ++ factor1030
/-- Word of length 275. -/ def factor1415 : List Letter := factor200 ++ factor1033
/-- Word of length 275. -/ def factor1416 : List Letter := factor216 ++ factor1036
/-- Word of length 275. -/ def factor1417 : List Letter := factor230 ++ factor1039
/-- Word of length 275. -/ def factor1418 : List Letter := factor244 ++ factor1042
/-- Word of length 275. -/ def factor1419 : List Letter := factor253 ++ factor1045
/-- Word of length 275. -/ def factor1420 : List Letter := factor259 ++ factor1048
/-- Word of length 275. -/ def factor1421 : List Letter := factor265 ++ factor1051
/-- Word of length 275. -/ def factor1422 : List Letter := factor271 ++ factor1054
/-- Word of length 275. -/ def factor1423 : List Letter := factor278 ++ factor1057
/-- Word of length 275. -/ def factor1424 : List Letter := factor285 ++ factor1060
/-- Word of length 275. -/ def factor1425 : List Letter := factor293 ++ factor1063
/-- Word of length 275. -/ def factor1426 : List Letter := factor301 ++ factor1066
/-- Word of length 275. -/ def factor1427 : List Letter := factor309 ++ factor1069
/-- Word of length 275. -/ def factor1428 : List Letter := factor317 ++ factor1072
/-- Word of length 275. -/ def factor1429 : List Letter := factor325 ++ factor1075
/-- Word of length 275. -/ def factor1430 : List Letter := factor333 ++ factor1078
/-- Word of length 275. -/ def factor1431 : List Letter := factor341 ++ factor1081
/-- Word of length 275. -/ def factor1432 : List Letter := factor349 ++ factor1084
/-- Word of length 275. -/ def factor1433 : List Letter := factor357 ++ factor1087
/-- Word of length 275. -/ def factor1434 : List Letter := factor365 ++ factor1090
/-- Word of length 275. -/ def factor1435 : List Letter := factor373 ++ factor1093
/-- Word of length 275. -/ def factor1436 : List Letter := factor381 ++ factor1096
/-- Word of length 275. -/ def factor1437 : List Letter := factor388 ++ factor1099
/-- Word of length 275. -/ def factor1438 : List Letter := factor395 ++ factor1102
/-- Word of length 275. -/ def factor1439 : List Letter := factor402 ++ factor1105
/-- Word of length 275. -/ def factor1440 : List Letter := factor408 ++ factor1108
/-- Word of length 275. -/ def factor1441 : List Letter := factor413 ++ factor1111
/-- Word of length 275. -/ def factor1442 : List Letter := factor418 ++ factor1114
/-- Word of length 275. -/ def factor1443 : List Letter := factor423 ++ factor1117
/-- Word of length 275. -/ def factor1444 : List Letter := factor428 ++ factor1120
/-- Word of length 275. -/ def factor1445 : List Letter := factor433 ++ factor1123
/-- Word of length 275. -/ def factor1446 : List Letter := factor438 ++ factor1126
/-- Word of length 137. -/ def factor1447 : List Letter := factor444 ++ factor441
/-- Word of length 275. -/ def factor1448 : List Letter := factor1447 ++ factor1129
/-- Word of length 137. -/ def factor1449 : List Letter := factor453 ++ factor450
/-- Word of length 275. -/ def factor1450 : List Letter := factor1449 ++ factor1132
/-- Word of length 137. -/ def factor1451 : List Letter := factor462 ++ factor459
/-- Word of length 275. -/ def factor1452 : List Letter := factor1451 ++ factor1135
/-- Word of length 137. -/ def factor1453 : List Letter := factor470 ++ factor467
/-- Word of length 275. -/ def factor1454 : List Letter := factor1453 ++ factor1138
/-- Word of length 137. -/ def factor1455 : List Letter := factor478 ++ factor475
/-- Word of length 275. -/ def factor1456 : List Letter := factor1455 ++ factor1141
/-- Word of length 137. -/ def factor1457 : List Letter := factor486 ++ factor483
/-- Word of length 275. -/ def factor1458 : List Letter := factor1457 ++ factor1144
/-- Word of length 137. -/ def factor1459 : List Letter := factor494 ++ factor491
/-- Word of length 275. -/ def factor1460 : List Letter := factor1459 ++ factor1147
/-- Word of length 137. -/ def factor1461 : List Letter := factor502 ++ factor499
/-- Word of length 275. -/ def factor1462 : List Letter := factor1461 ++ factor1150
/-- Word of length 137. -/ def factor1463 : List Letter := factor509 ++ factor506
/-- Word of length 275. -/ def factor1464 : List Letter := factor1463 ++ factor1153
/-- Word of length 137. -/ def factor1465 : List Letter := factor516 ++ factor513
/-- Word of length 275. -/ def factor1466 : List Letter := factor1465 ++ factor1156
/-- Word of length 137. -/ def factor1467 : List Letter := factor523 ++ factor520
/-- Word of length 275. -/ def factor1468 : List Letter := factor1467 ++ factor1159
/-- Word of length 137. -/ def factor1469 : List Letter := factor530 ++ factor527
/-- Word of length 275. -/ def factor1470 : List Letter := factor1469 ++ factor1162
/-- Word of length 137. -/ def factor1471 : List Letter := factor538 ++ factor534
/-- Word of length 275. -/ def factor1472 : List Letter := factor1471 ++ factor1165
/-- Word of length 137. -/ def factor1473 : List Letter := factor546 ++ factor542
/-- Word of length 275. -/ def factor1474 : List Letter := factor1473 ++ factor1168
/-- Word of length 137. -/ def factor1475 : List Letter := factor554 ++ factor550
/-- Word of length 275. -/ def factor1476 : List Letter := factor1475 ++ factor1171
/-- Word of length 137. -/ def factor1477 : List Letter := factor562 ++ factor558
/-- Word of length 275. -/ def factor1478 : List Letter := factor1477 ++ factor1174
/-- Word of length 137. -/ def factor1479 : List Letter := factor570 ++ factor566
/-- Word of length 275. -/ def factor1480 : List Letter := factor1479 ++ factor1177
/-- Word of length 137. -/ def factor1481 : List Letter := factor578 ++ factor574
/-- Word of length 275. -/ def factor1482 : List Letter := factor1481 ++ factor1180
/-- Word of length 137. -/ def factor1483 : List Letter := factor586 ++ factor582
/-- Word of length 275. -/ def factor1484 : List Letter := factor1483 ++ factor1183
/-- Word of length 137. -/ def factor1485 : List Letter := factor594 ++ factor590
/-- Word of length 275. -/ def factor1486 : List Letter := factor1485 ++ factor1186
/-- Word of length 137. -/ def factor1487 : List Letter := factor601 ++ factor597
/-- Word of length 275. -/ def factor1488 : List Letter := factor1487 ++ factor1189
/-- Word of length 137. -/ def factor1489 : List Letter := factor608 ++ factor604
/-- Word of length 275. -/ def factor1490 : List Letter := factor1489 ++ factor1192
/-- Word of length 137. -/ def factor1491 : List Letter := factor615 ++ factor611
/-- Word of length 275. -/ def factor1492 : List Letter := factor1491 ++ factor1195
/-- Word of length 137. -/ def factor1493 : List Letter := factor622 ++ factor618
/-- Word of length 275. -/ def factor1494 : List Letter := factor1493 ++ factor1198
/-- Word of length 137. -/ def factor1495 : List Letter := factor629 ++ factor625
/-- Word of length 275. -/ def factor1496 : List Letter := factor1495 ++ factor1201
/-- Word of length 137. -/ def factor1497 : List Letter := factor636 ++ factor632
/-- Word of length 275. -/ def factor1498 : List Letter := factor1497 ++ factor1205
/-- Word of length 137. -/ def factor1499 : List Letter := factor643 ++ factor639
/-- Word of length 275. -/ def factor1500 : List Letter := factor1499 ++ factor1209
/-- Word of length 137. -/ def factor1501 : List Letter := factor650 ++ factor646
/-- Word of length 275. -/ def factor1502 : List Letter := factor1501 ++ factor1213
/-- Word of length 137. -/ def factor1503 : List Letter := factor657 ++ factor653
/-- Word of length 275. -/ def factor1504 : List Letter := factor1503 ++ factor1217
/-- Word of length 137. -/ def factor1505 : List Letter := factor663 ++ factor660
/-- Word of length 275. -/ def factor1506 : List Letter := factor1505 ++ factor1221
/-- Word of length 137. -/ def factor1507 : List Letter := factor667 ++ factor46
/-- Word of length 275. -/ def factor1508 : List Letter := factor1507 ++ factor1225
/-- Word of length 137. -/ def factor1509 : List Letter := factor671 ++ factor77
/-- Word of length 275. -/ def factor1510 : List Letter := factor1509 ++ factor1229
/-- Word of length 137. -/ def factor1511 : List Letter := factor675 ++ factor101
/-- Word of length 275. -/ def factor1512 : List Letter := factor1511 ++ factor1233
/-- Word of length 137. -/ def factor1513 : List Letter := factor679 ++ factor123
/-- Word of length 275. -/ def factor1514 : List Letter := factor1513 ++ factor1237
/-- Word of length 137. -/ def factor1515 : List Letter := factor683 ++ factor139
/-- Word of length 275. -/ def factor1516 : List Letter := factor1515 ++ factor1241
/-- Word of length 137. -/ def factor1517 : List Letter := factor687 ++ factor156
/-- Word of length 275. -/ def factor1518 : List Letter := factor1517 ++ factor1245
/-- Word of length 137. -/ def factor1519 : List Letter := factor691 ++ factor174
/-- Word of length 275. -/ def factor1520 : List Letter := factor1519 ++ factor1249
/-- Word of length 137. -/ def factor1521 : List Letter := factor695 ++ factor191
/-- Word of length 275. -/ def factor1522 : List Letter := factor1521 ++ factor1253
/-- Word of length 137. -/ def factor1523 : List Letter := factor699 ++ factor207
/-- Word of length 275. -/ def factor1524 : List Letter := factor1523 ++ factor1257
/-- Word of length 137. -/ def factor1525 : List Letter := factor703 ++ factor223
/-- Word of length 275. -/ def factor1526 : List Letter := factor1525 ++ factor1261
/-- Word of length 137. -/ def factor1527 : List Letter := factor707 ++ factor237
/-- Word of length 275. -/ def factor1528 : List Letter := factor1527 ++ factor1265
/-- Word of length 275. -/ def factor1529 : List Letter := factor532 ++ factor970
/-- Word of length 275. -/ def factor1530 : List Letter := factor540 ++ factor972
/-- Word of length 275. -/ def factor1531 : List Letter := factor548 ++ factor974
/-- Word of length 275. -/ def factor1532 : List Letter := factor556 ++ factor976
/-- Word of length 275. -/ def factor1533 : List Letter := factor564 ++ factor978
/-- Word of length 275. -/ def factor1534 : List Letter := factor572 ++ factor980
/-- Word of length 275. -/ def factor1535 : List Letter := factor580 ++ factor982
/-- Word of length 275. -/ def factor1536 : List Letter := factor588 ++ factor984
/-- Word of length 275. -/ def factor1537 : List Letter := factor596 ++ factor986
/-- Word of length 275. -/ def factor1538 : List Letter := factor603 ++ factor988
/-- Word of length 275. -/ def factor1539 : List Letter := factor610 ++ factor990
/-- Word of length 275. -/ def factor1540 : List Letter := factor617 ++ factor992
/-- Word of length 275. -/ def factor1541 : List Letter := factor624 ++ factor994
/-- Word of length 275. -/ def factor1542 : List Letter := factor631 ++ factor997
/-- Word of length 275. -/ def factor1543 : List Letter := factor638 ++ factor1000
/-- Word of length 275. -/ def factor1544 : List Letter := factor645 ++ factor1003
/-- Word of length 275. -/ def factor1545 : List Letter := factor652 ++ factor1006
/-- Word of length 275. -/ def factor1546 : List Letter := factor659 ++ factor1009
/-- Word of length 275. -/ def factor1547 : List Letter := factor664 ++ factor1012
/-- Word of length 275. -/ def factor1548 : List Letter := factor668 ++ factor1015
/-- Word of length 275. -/ def factor1549 : List Letter := factor672 ++ factor1018
/-- Word of length 275. -/ def factor1550 : List Letter := factor676 ++ factor1021
/-- Word of length 275. -/ def factor1551 : List Letter := factor680 ++ factor1024
/-- Word of length 275. -/ def factor1552 : List Letter := factor684 ++ factor1027
/-- Word of length 275. -/ def factor1553 : List Letter := factor688 ++ factor1030
/-- Word of length 275. -/ def factor1554 : List Letter := factor692 ++ factor1033
/-- Word of length 275. -/ def factor1555 : List Letter := factor696 ++ factor1036
/-- Word of length 275. -/ def factor1556 : List Letter := factor700 ++ factor1039
/-- Word of length 275. -/ def factor1557 : List Letter := factor704 ++ factor1042
/-- Word of length 275. -/ def factor1558 : List Letter := factor708 ++ factor1045
/-- Word of length 275. -/ def factor1559 : List Letter := factor711 ++ factor1048
/-- Word of length 275. -/ def factor1560 : List Letter := factor714 ++ factor1051
/-- Word of length 275. -/ def factor1561 : List Letter := factor717 ++ factor1054
/-- Word of length 275. -/ def factor1562 : List Letter := factor720 ++ factor1057
/-- Word of length 275. -/ def factor1563 : List Letter := factor723 ++ factor1060
/-- Word of length 275. -/ def factor1564 : List Letter := factor726 ++ factor1063
/-- Word of length 275. -/ def factor1565 : List Letter := factor729 ++ factor1066
/-- Word of length 275. -/ def factor1566 : List Letter := factor732 ++ factor1069
/-- Word of length 275. -/ def factor1567 : List Letter := factor735 ++ factor1072
/-- Word of length 275. -/ def factor1568 : List Letter := factor738 ++ factor1075
/-- Word of length 275. -/ def factor1569 : List Letter := factor741 ++ factor1078
/-- Word of length 275. -/ def factor1570 : List Letter := factor744 ++ factor1081
/-- Word of length 275. -/ def factor1571 : List Letter := factor747 ++ factor1084
/-- Word of length 275. -/ def factor1572 : List Letter := factor750 ++ factor1087
/-- Word of length 275. -/ def factor1573 : List Letter := factor753 ++ factor1090
/-- Word of length 275. -/ def factor1574 : List Letter := factor756 ++ factor1093
/-- Word of length 275. -/ def factor1575 : List Letter := factor759 ++ factor1096
/-- Word of length 275. -/ def factor1576 : List Letter := factor762 ++ factor1099
/-- Word of length 275. -/ def factor1577 : List Letter := factor765 ++ factor1102
/-- Word of length 275. -/ def factor1578 : List Letter := factor768 ++ factor1105
/-- Word of length 275. -/ def factor1579 : List Letter := factor771 ++ factor1108
/-- Word of length 275. -/ def factor1580 : List Letter := factor774 ++ factor1111
/-- Word of length 275. -/ def factor1581 : List Letter := factor777 ++ factor1114
/-- Word of length 275. -/ def factor1582 : List Letter := factor780 ++ factor1117
/-- Word of length 275. -/ def factor1583 : List Letter := factor783 ++ factor1120
/-- Word of length 275. -/ def factor1584 : List Letter := factor786 ++ factor1123
/-- Word of length 275. -/ def factor1585 : List Letter := factor789 ++ factor1126
/-- Word of length 275. -/ def factor1586 : List Letter := factor792 ++ factor1129
/-- Word of length 275. -/ def factor1587 : List Letter := factor796 ++ factor1132
/-- Word of length 275. -/ def factor1588 : List Letter := factor800 ++ factor1135
/-- Word of length 275. -/ def factor1589 : List Letter := factor804 ++ factor1138
/-- Word of length 275. -/ def factor1590 : List Letter := factor808 ++ factor1141
/-- Word of length 275. -/ def factor1591 : List Letter := factor812 ++ factor1144
/-- Word of length 275. -/ def factor1592 : List Letter := factor816 ++ factor1147
/-- Word of length 275. -/ def factor1593 : List Letter := factor820 ++ factor1150
/-- Word of length 275. -/ def factor1594 : List Letter := factor824 ++ factor1153
/-- Word of length 275. -/ def factor1595 : List Letter := factor828 ++ factor1156
/-- Word of length 275. -/ def factor1596 : List Letter := factor832 ++ factor1159
/-- Word of length 275. -/ def factor1597 : List Letter := factor836 ++ factor1162
/-- Word of length 275. -/ def factor1598 : List Letter := factor840 ++ factor1165
/-- Word of length 275. -/ def factor1599 : List Letter := factor844 ++ factor1168
/-- Word of length 275. -/ def factor1600 : List Letter := factor848 ++ factor1171
/-- Word of length 275. -/ def factor1601 : List Letter := factor852 ++ factor1174
/-- Word of length 275. -/ def factor1602 : List Letter := factor856 ++ factor1177
/-- Word of length 275. -/ def factor1603 : List Letter := factor860 ++ factor1180
/-- Word of length 275. -/ def factor1604 : List Letter := factor864 ++ factor1183
/-- Word of length 275. -/ def factor1605 : List Letter := factor868 ++ factor1186
/-- Word of length 275. -/ def factor1606 : List Letter := factor872 ++ factor1189
/-- Word of length 275. -/ def factor1607 : List Letter := factor876 ++ factor1192
/-- Word of length 275. -/ def factor1608 : List Letter := factor880 ++ factor1195
/-- Word of length 275. -/ def factor1609 : List Letter := factor884 ++ factor1198
/-- Word of length 275. -/ def factor1610 : List Letter := factor888 ++ factor1201
/-- Word of length 275. -/ def factor1611 : List Letter := factor892 ++ factor1205
/-- Word of length 275. -/ def factor1612 : List Letter := factor896 ++ factor1209
/-- Word of length 275. -/ def factor1613 : List Letter := factor900 ++ factor1213
/-- Word of length 275. -/ def factor1614 : List Letter := factor904 ++ factor1217
/-- Word of length 275. -/ def factor1615 : List Letter := factor908 ++ factor1221
/-- Word of length 275. -/ def factor1616 : List Letter := factor911 ++ factor1225
/-- Word of length 275. -/ def factor1617 : List Letter := factor914 ++ factor1229
/-- Word of length 275. -/ def factor1618 : List Letter := factor917 ++ factor1233
/-- Word of length 275. -/ def factor1619 : List Letter := factor920 ++ factor1237
/-- Word of length 275. -/ def factor1620 : List Letter := factor923 ++ factor1241
/-- Word of length 275. -/ def factor1621 : List Letter := factor926 ++ factor1245
/-- Word of length 275. -/ def factor1622 : List Letter := factor929 ++ factor1249
/-- Word of length 275. -/ def factor1623 : List Letter := factor932 ++ factor1253
/-- Word of length 275. -/ def factor1624 : List Letter := factor935 ++ factor1257
/-- Word of length 275. -/ def factor1625 : List Letter := factor938 ++ factor1261
/-- Word of length 275. -/ def factor1626 : List Letter := factor941 ++ factor1265

/-- Windows 0–7. -/ def windowAtFrom0To8 (i : Nat) : List Letter :=
  ([factor48, factor79, factor103, factor125, factor141, factor158, factor176, factor193] : List
    (List Letter)).getD (i - 0) ([])
/-- Windows 8–16. -/ def windowAtFrom8To17 (i : Nat) : List Letter :=
  ([factor209, factor225, factor239, factor249, factor257, factor263, factor269, factor276,
    factor283] : List (List Letter)).getD (i - 8) ([])
/-- Windows 0–16. -/ def windowAtFrom0To17 (i : Nat) : List Letter :=
  if i < 8 then windowAtFrom0To8 i else windowAtFrom8To17 i
/-- Windows 17–24. -/ def windowAtFrom17To25 (i : Nat) : List Letter :=
  ([factor290, factor298, factor306, factor314, factor322, factor330, factor338, factor346] :
    List (List Letter)).getD (i - 17) ([])
/-- Windows 25–33. -/ def windowAtFrom25To34 (i : Nat) : List Letter :=
  ([factor354, factor362, factor370, factor378, factor385, factor392, factor399, factor405,
    factor411] : List (List Letter)).getD (i - 25) ([])
/-- Windows 17–33. -/ def windowAtFrom17To34 (i : Nat) : List Letter :=
  if i < 25 then windowAtFrom17To25 i else windowAtFrom25To34 i
/-- Windows 0–33. -/ def windowAtFrom0To34 (i : Nat) : List Letter :=
  if i < 17 then windowAtFrom0To17 i else windowAtFrom17To34 i
/-- Windows 34–41. -/ def windowAtFrom34To42 (i : Nat) : List Letter :=
  ([factor416, factor421, factor426, factor431, factor436, factor443, factor452, factor461] :
    List (List Letter)).getD (i - 34) ([])
/-- Windows 42–50. -/ def windowAtFrom42To51 (i : Nat) : List Letter :=
  ([factor469, factor477, factor485, factor493, factor501, factor508, factor515, factor522,
    factor529] : List (List Letter)).getD (i - 42) ([])
/-- Windows 34–50. -/ def windowAtFrom34To51 (i : Nat) : List Letter :=
  if i < 42 then windowAtFrom34To42 i else windowAtFrom42To51 i
/-- Windows 51–58. -/ def windowAtFrom51To59 (i : Nat) : List Letter :=
  ([factor537, factor545, factor553, factor561, factor569, factor577, factor585, factor593] :
    List (List Letter)).getD (i - 51) ([])
/-- Windows 59–67. -/ def windowAtFrom59To68 (i : Nat) : List Letter :=
  ([factor600, factor607, factor614, factor621, factor628, factor635, factor642, factor649,
    factor656] : List (List Letter)).getD (i - 59) ([])
/-- Windows 51–67. -/ def windowAtFrom51To68 (i : Nat) : List Letter :=
  if i < 59 then windowAtFrom51To59 i else windowAtFrom59To68 i
/-- Windows 34–67. -/ def windowAtFrom34To68 (i : Nat) : List Letter :=
  if i < 51 then windowAtFrom34To51 i else windowAtFrom51To68 i
/-- Windows 0–67. -/ def windowAtFrom0To68 (i : Nat) : List Letter :=
  if i < 34 then windowAtFrom0To34 i else windowAtFrom34To68 i
/-- Windows 68–75. -/ def windowAtFrom68To76 (i : Nat) : List Letter :=
  ([factor662, factor666, factor670, factor674, factor678, factor682, factor686, factor690] :
    List (List Letter)).getD (i - 68) ([])
/-- Windows 76–84. -/ def windowAtFrom76To85 (i : Nat) : List Letter :=
  ([factor694, factor698, factor702, factor706, factor710, factor713, factor716, factor719,
    factor722] : List (List Letter)).getD (i - 76) ([])
/-- Windows 68–84. -/ def windowAtFrom68To85 (i : Nat) : List Letter :=
  if i < 76 then windowAtFrom68To76 i else windowAtFrom76To85 i
/-- Windows 85–92. -/ def windowAtFrom85To93 (i : Nat) : List Letter :=
  ([factor725, factor728, factor731, factor734, factor737, factor740, factor743, factor746] :
    List (List Letter)).getD (i - 85) ([])
/-- Windows 93–101. -/ def windowAtFrom93To102 (i : Nat) : List Letter :=
  ([factor749, factor752, factor755, factor758, factor761, factor764, factor767, factor770,
    factor773] : List (List Letter)).getD (i - 93) ([])
/-- Windows 85–101. -/ def windowAtFrom85To102 (i : Nat) : List Letter :=
  if i < 93 then windowAtFrom85To93 i else windowAtFrom93To102 i
/-- Windows 68–101. -/ def windowAtFrom68To102 (i : Nat) : List Letter :=
  if i < 85 then windowAtFrom68To85 i else windowAtFrom85To102 i
/-- Windows 102–109. -/ def windowAtFrom102To110 (i : Nat) : List Letter :=
  ([factor776, factor779, factor782, factor785, factor788, factor791, factor794, factor798] :
    List (List Letter)).getD (i - 102) ([])
/-- Windows 110–118. -/ def windowAtFrom110To119 (i : Nat) : List Letter :=
  ([factor802, factor806, factor810, factor814, factor818, factor822, factor826, factor830,
    factor834] : List (List Letter)).getD (i - 110) ([])
/-- Windows 102–118. -/ def windowAtFrom102To119 (i : Nat) : List Letter :=
  if i < 110 then windowAtFrom102To110 i else windowAtFrom110To119 i
/-- Windows 119–127. -/ def windowAtFrom119To128 (i : Nat) : List Letter :=
  ([factor838, factor842, factor846, factor850, factor854, factor858, factor862, factor866,
    factor870] : List (List Letter)).getD (i - 119) ([])
/-- Windows 128–136. -/ def windowAtFrom128To137 (i : Nat) : List Letter :=
  ([factor874, factor878, factor882, factor886, factor890, factor894, factor898, factor902,
    factor906] : List (List Letter)).getD (i - 128) ([])
/-- Windows 119–136. -/ def windowAtFrom119To137 (i : Nat) : List Letter :=
  if i < 128 then windowAtFrom119To128 i else windowAtFrom128To137 i
/-- Windows 102–136. -/ def windowAtFrom102To137 (i : Nat) : List Letter :=
  if i < 119 then windowAtFrom102To119 i else windowAtFrom119To137 i
/-- Windows 68–136. -/ def windowAtFrom68To137 (i : Nat) : List Letter :=
  if i < 102 then windowAtFrom68To102 i else windowAtFrom102To137 i
/-- Windows 0–136. -/ def windowAtFrom0To137 (i : Nat) : List Letter :=
  if i < 68 then windowAtFrom0To68 i else windowAtFrom68To137 i
/-- Windows 137–144. -/ def windowAtFrom137To145 (i : Nat) : List Letter :=
  ([factor909, factor912, factor915, factor918, factor921, factor924, factor927, factor930] :
    List (List Letter)).getD (i - 137) ([])
/-- Windows 145–153. -/ def windowAtFrom145To154 (i : Nat) : List Letter :=
  ([factor933, factor936, factor939, factor942, factor943, factor944, factor945, factor946,
    factor947] : List (List Letter)).getD (i - 145) ([])
/-- Windows 137–153. -/ def windowAtFrom137To154 (i : Nat) : List Letter :=
  if i < 145 then windowAtFrom137To145 i else windowAtFrom145To154 i
/-- Windows 154–161. -/ def windowAtFrom154To162 (i : Nat) : List Letter :=
  ([factor948, factor949, factor950, factor951, factor952, factor953, factor954, factor955] :
    List (List Letter)).getD (i - 154) ([])
/-- Windows 162–170. -/ def windowAtFrom162To171 (i : Nat) : List Letter :=
  ([factor956, factor957, factor958, factor959, factor960, factor961, factor962, factor963,
    factor964] : List (List Letter)).getD (i - 162) ([])
/-- Windows 154–170. -/ def windowAtFrom154To171 (i : Nat) : List Letter :=
  if i < 162 then windowAtFrom154To162 i else windowAtFrom162To171 i
/-- Windows 137–170. -/ def windowAtFrom137To171 (i : Nat) : List Letter :=
  if i < 154 then windowAtFrom137To154 i else windowAtFrom154To171 i
/-- Windows 171–178. -/ def windowAtFrom171To179 (i : Nat) : List Letter :=
  ([factor965, factor966, factor967, factor968, factor969, factor971, factor973, factor975] :
    List (List Letter)).getD (i - 171) ([])
/-- Windows 179–187. -/ def windowAtFrom179To188 (i : Nat) : List Letter :=
  ([factor977, factor979, factor981, factor983, factor985, factor987, factor989, factor991,
    factor993] : List (List Letter)).getD (i - 179) ([])
/-- Windows 171–187. -/ def windowAtFrom171To188 (i : Nat) : List Letter :=
  if i < 179 then windowAtFrom171To179 i else windowAtFrom179To188 i
/-- Windows 188–196. -/ def windowAtFrom188To197 (i : Nat) : List Letter :=
  ([factor995, factor998, factor1001, factor1004, factor1007, factor1010, factor1013,
    factor1016, factor1019] : List (List Letter)).getD (i - 188) ([])
/-- Windows 197–205. -/ def windowAtFrom197To206 (i : Nat) : List Letter :=
  ([factor1022, factor1025, factor1028, factor1031, factor1034, factor1037, factor1040,
    factor1043, factor1046] : List (List Letter)).getD (i - 197) ([])
/-- Windows 188–205. -/ def windowAtFrom188To206 (i : Nat) : List Letter :=
  if i < 197 then windowAtFrom188To197 i else windowAtFrom197To206 i
/-- Windows 171–205. -/ def windowAtFrom171To206 (i : Nat) : List Letter :=
  if i < 188 then windowAtFrom171To188 i else windowAtFrom188To206 i
/-- Windows 137–205. -/ def windowAtFrom137To206 (i : Nat) : List Letter :=
  if i < 171 then windowAtFrom137To171 i else windowAtFrom171To206 i
/-- Windows 206–213. -/ def windowAtFrom206To214 (i : Nat) : List Letter :=
  ([factor1049, factor1052, factor1055, factor1058, factor1061, factor1064, factor1067,
    factor1070] : List (List Letter)).getD (i - 206) ([])
/-- Windows 214–222. -/ def windowAtFrom214To223 (i : Nat) : List Letter :=
  ([factor1073, factor1076, factor1079, factor1082, factor1085, factor1088, factor1091,
    factor1094, factor1097] : List (List Letter)).getD (i - 214) ([])
/-- Windows 206–222. -/ def windowAtFrom206To223 (i : Nat) : List Letter :=
  if i < 214 then windowAtFrom206To214 i else windowAtFrom214To223 i
/-- Windows 223–230. -/ def windowAtFrom223To231 (i : Nat) : List Letter :=
  ([factor1100, factor1103, factor1106, factor1109, factor1112, factor1115, factor1118,
    factor1121] : List (List Letter)).getD (i - 223) ([])
/-- Windows 231–239. -/ def windowAtFrom231To240 (i : Nat) : List Letter :=
  ([factor1124, factor1127, factor1130, factor1133, factor1136, factor1139, factor1142,
    factor1145, factor1148] : List (List Letter)).getD (i - 231) ([])
/-- Windows 223–239. -/ def windowAtFrom223To240 (i : Nat) : List Letter :=
  if i < 231 then windowAtFrom223To231 i else windowAtFrom231To240 i
/-- Windows 206–239. -/ def windowAtFrom206To240 (i : Nat) : List Letter :=
  if i < 223 then windowAtFrom206To223 i else windowAtFrom223To240 i
/-- Windows 240–247. -/ def windowAtFrom240To248 (i : Nat) : List Letter :=
  ([factor1151, factor1154, factor1157, factor1160, factor1163, factor1166, factor1169,
    factor1172] : List (List Letter)).getD (i - 240) ([])
/-- Windows 248–256. -/ def windowAtFrom248To257 (i : Nat) : List Letter :=
  ([factor1175, factor1178, factor1181, factor1184, factor1187, factor1190, factor1193,
    factor1196, factor1199] : List (List Letter)).getD (i - 248) ([])
/-- Windows 240–256. -/ def windowAtFrom240To257 (i : Nat) : List Letter :=
  if i < 248 then windowAtFrom240To248 i else windowAtFrom248To257 i
/-- Windows 257–265. -/ def windowAtFrom257To266 (i : Nat) : List Letter :=
  ([factor1202, factor1206, factor1210, factor1214, factor1218, factor1222, factor1226,
    factor1230, factor1234] : List (List Letter)).getD (i - 257) ([])
/-- Windows 266–274. -/ def windowAtFrom266To275 (i : Nat) : List Letter :=
  ([factor1238, factor1242, factor1246, factor1250, factor1254, factor1258, factor1262,
    factor1266, factor1268] : List (List Letter)).getD (i - 266) ([])
/-- Windows 257–274. -/ def windowAtFrom257To275 (i : Nat) : List Letter :=
  if i < 266 then windowAtFrom257To266 i else windowAtFrom266To275 i
/-- Windows 240–274. -/ def windowAtFrom240To275 (i : Nat) : List Letter :=
  if i < 257 then windowAtFrom240To257 i else windowAtFrom257To275 i
/-- Windows 206–274. -/ def windowAtFrom206To275 (i : Nat) : List Letter :=
  if i < 240 then windowAtFrom206To240 i else windowAtFrom240To275 i
/-- Windows 137–274. -/ def windowAtFrom137To275 (i : Nat) : List Letter :=
  if i < 206 then windowAtFrom137To206 i else windowAtFrom206To275 i
/-- Windows 0–274. -/ def windowAtFrom0To275 (i : Nat) : List Letter :=
  if i < 137 then windowAtFrom0To137 i else windowAtFrom137To275 i
/-- Windows 275–282. -/ def windowAtFrom275To283 (i : Nat) : List Letter :=
  ([factor1270, factor1272, factor1274, factor1276, factor1278, factor1280, factor1282,
    factor1284] : List (List Letter)).getD (i - 275) ([])
/-- Windows 283–291. -/ def windowAtFrom283To292 (i : Nat) : List Letter :=
  ([factor1286, factor1288, factor1290, factor1292, factor1294, factor1296, factor1298,
    factor1300, factor1302] : List (List Letter)).getD (i - 283) ([])
/-- Windows 275–291. -/ def windowAtFrom275To292 (i : Nat) : List Letter :=
  if i < 283 then windowAtFrom275To283 i else windowAtFrom283To292 i
/-- Windows 292–299. -/ def windowAtFrom292To300 (i : Nat) : List Letter :=
  ([factor1304, factor1306, factor1308, factor1310, factor1312, factor1314, factor1316,
    factor1318] : List (List Letter)).getD (i - 292) ([])
/-- Windows 300–308. -/ def windowAtFrom300To309 (i : Nat) : List Letter :=
  ([factor1320, factor1322, factor1324, factor1326, factor1328, factor1330, factor1332,
    factor1334, factor1336] : List (List Letter)).getD (i - 300) ([])
/-- Windows 292–308. -/ def windowAtFrom292To309 (i : Nat) : List Letter :=
  if i < 300 then windowAtFrom292To300 i else windowAtFrom300To309 i
/-- Windows 275–308. -/ def windowAtFrom275To309 (i : Nat) : List Letter :=
  if i < 292 then windowAtFrom275To292 i else windowAtFrom292To309 i
/-- Windows 309–316. -/ def windowAtFrom309To317 (i : Nat) : List Letter :=
  ([factor1338, factor1340, factor1342, factor1344, factor1346, factor1348, factor1350,
    factor1351] : List (List Letter)).getD (i - 309) ([])
/-- Windows 317–325. -/ def windowAtFrom317To326 (i : Nat) : List Letter :=
  ([factor1352, factor1353, factor1354, factor1355, factor1356, factor1357, factor1358,
    factor1359, factor1360] : List (List Letter)).getD (i - 317) ([])
/-- Windows 309–325. -/ def windowAtFrom309To326 (i : Nat) : List Letter :=
  if i < 317 then windowAtFrom309To317 i else windowAtFrom317To326 i
/-- Windows 326–334. -/ def windowAtFrom326To335 (i : Nat) : List Letter :=
  ([factor1361, factor1362, factor1363, factor1364, factor1365, factor1366, factor1367,
    factor1368, factor1369] : List (List Letter)).getD (i - 326) ([])
/-- Windows 335–343. -/ def windowAtFrom335To344 (i : Nat) : List Letter :=
  ([factor1370, factor1371, factor1372, factor1373, factor1374, factor1375, factor1376,
    factor1377, factor1378] : List (List Letter)).getD (i - 335) ([])
/-- Windows 326–343. -/ def windowAtFrom326To344 (i : Nat) : List Letter :=
  if i < 335 then windowAtFrom326To335 i else windowAtFrom335To344 i
/-- Windows 309–343. -/ def windowAtFrom309To344 (i : Nat) : List Letter :=
  if i < 326 then windowAtFrom309To326 i else windowAtFrom326To344 i
/-- Windows 275–343. -/ def windowAtFrom275To344 (i : Nat) : List Letter :=
  if i < 309 then windowAtFrom275To309 i else windowAtFrom309To344 i
/-- Windows 344–351. -/ def windowAtFrom344To352 (i : Nat) : List Letter :=
  ([factor1379, factor1380, factor1381, factor1382, factor1383, factor1384, factor1385,
    factor1386] : List (List Letter)).getD (i - 344) ([])
/-- Windows 352–360. -/ def windowAtFrom352To361 (i : Nat) : List Letter :=
  ([factor1387, factor1388, factor1389, factor1390, factor1391, factor1392, factor1393,
    factor1394, factor1395] : List (List Letter)).getD (i - 352) ([])
/-- Windows 344–360. -/ def windowAtFrom344To361 (i : Nat) : List Letter :=
  if i < 352 then windowAtFrom344To352 i else windowAtFrom352To361 i
/-- Windows 361–368. -/ def windowAtFrom361To369 (i : Nat) : List Letter :=
  ([factor1396, factor1397, factor1398, factor1399, factor1400, factor1401, factor1402,
    factor1403] : List (List Letter)).getD (i - 361) ([])
/-- Windows 369–377. -/ def windowAtFrom369To378 (i : Nat) : List Letter :=
  ([factor1404, factor1405, factor1406, factor1407, factor1408, factor1409, factor1410,
    factor1411, factor1412] : List (List Letter)).getD (i - 369) ([])
/-- Windows 361–377. -/ def windowAtFrom361To378 (i : Nat) : List Letter :=
  if i < 369 then windowAtFrom361To369 i else windowAtFrom369To378 i
/-- Windows 344–377. -/ def windowAtFrom344To378 (i : Nat) : List Letter :=
  if i < 361 then windowAtFrom344To361 i else windowAtFrom361To378 i
/-- Windows 378–385. -/ def windowAtFrom378To386 (i : Nat) : List Letter :=
  ([factor1413, factor1414, factor1415, factor1416, factor1417, factor1418, factor1419,
    factor1420] : List (List Letter)).getD (i - 378) ([])
/-- Windows 386–394. -/ def windowAtFrom386To395 (i : Nat) : List Letter :=
  ([factor1421, factor1422, factor1423, factor1424, factor1425, factor1426, factor1427,
    factor1428, factor1429] : List (List Letter)).getD (i - 386) ([])
/-- Windows 378–394. -/ def windowAtFrom378To395 (i : Nat) : List Letter :=
  if i < 386 then windowAtFrom378To386 i else windowAtFrom386To395 i
/-- Windows 395–403. -/ def windowAtFrom395To404 (i : Nat) : List Letter :=
  ([factor1430, factor1431, factor1432, factor1433, factor1434, factor1435, factor1436,
    factor1437, factor1438] : List (List Letter)).getD (i - 395) ([])
/-- Windows 404–412. -/ def windowAtFrom404To413 (i : Nat) : List Letter :=
  ([factor1439, factor1440, factor1441, factor1442, factor1443, factor1444, factor1445,
    factor1446, factor1448] : List (List Letter)).getD (i - 404) ([])
/-- Windows 395–412. -/ def windowAtFrom395To413 (i : Nat) : List Letter :=
  if i < 404 then windowAtFrom395To404 i else windowAtFrom404To413 i
/-- Windows 378–412. -/ def windowAtFrom378To413 (i : Nat) : List Letter :=
  if i < 395 then windowAtFrom378To395 i else windowAtFrom395To413 i
/-- Windows 344–412. -/ def windowAtFrom344To413 (i : Nat) : List Letter :=
  if i < 378 then windowAtFrom344To378 i else windowAtFrom378To413 i
/-- Windows 275–412. -/ def windowAtFrom275To413 (i : Nat) : List Letter :=
  if i < 344 then windowAtFrom275To344 i else windowAtFrom344To413 i
/-- Windows 413–420. -/ def windowAtFrom413To421 (i : Nat) : List Letter :=
  ([factor1450, factor1452, factor1454, factor1456, factor1458, factor1460, factor1462,
    factor1464] : List (List Letter)).getD (i - 413) ([])
/-- Windows 421–429. -/ def windowAtFrom421To430 (i : Nat) : List Letter :=
  ([factor1466, factor1468, factor1470, factor1472, factor1474, factor1476, factor1478,
    factor1480, factor1482] : List (List Letter)).getD (i - 421) ([])
/-- Windows 413–429. -/ def windowAtFrom413To430 (i : Nat) : List Letter :=
  if i < 421 then windowAtFrom413To421 i else windowAtFrom421To430 i
/-- Windows 430–437. -/ def windowAtFrom430To438 (i : Nat) : List Letter :=
  ([factor1484, factor1486, factor1488, factor1490, factor1492, factor1494, factor1496,
    factor1498] : List (List Letter)).getD (i - 430) ([])
/-- Windows 438–446. -/ def windowAtFrom438To447 (i : Nat) : List Letter :=
  ([factor1500, factor1502, factor1504, factor1506, factor1508, factor1510, factor1512,
    factor1514, factor1516] : List (List Letter)).getD (i - 438) ([])
/-- Windows 430–446. -/ def windowAtFrom430To447 (i : Nat) : List Letter :=
  if i < 438 then windowAtFrom430To438 i else windowAtFrom438To447 i
/-- Windows 413–446. -/ def windowAtFrom413To447 (i : Nat) : List Letter :=
  if i < 430 then windowAtFrom413To430 i else windowAtFrom430To447 i
/-- Windows 447–454. -/ def windowAtFrom447To455 (i : Nat) : List Letter :=
  ([factor1518, factor1520, factor1522, factor1524, factor1526, factor1528, factor1529,
    factor1530] : List (List Letter)).getD (i - 447) ([])
/-- Windows 455–463. -/ def windowAtFrom455To464 (i : Nat) : List Letter :=
  ([factor1531, factor1532, factor1533, factor1534, factor1535, factor1536, factor1537,
    factor1538, factor1539] : List (List Letter)).getD (i - 455) ([])
/-- Windows 447–463. -/ def windowAtFrom447To464 (i : Nat) : List Letter :=
  if i < 455 then windowAtFrom447To455 i else windowAtFrom455To464 i
/-- Windows 464–472. -/ def windowAtFrom464To473 (i : Nat) : List Letter :=
  ([factor1540, factor1541, factor1542, factor1543, factor1544, factor1545, factor1546,
    factor1547, factor1548] : List (List Letter)).getD (i - 464) ([])
/-- Windows 473–481. -/ def windowAtFrom473To482 (i : Nat) : List Letter :=
  ([factor1549, factor1550, factor1551, factor1552, factor1553, factor1554, factor1555,
    factor1556, factor1557] : List (List Letter)).getD (i - 473) ([])
/-- Windows 464–481. -/ def windowAtFrom464To482 (i : Nat) : List Letter :=
  if i < 473 then windowAtFrom464To473 i else windowAtFrom473To482 i
/-- Windows 447–481. -/ def windowAtFrom447To482 (i : Nat) : List Letter :=
  if i < 464 then windowAtFrom447To464 i else windowAtFrom464To482 i
/-- Windows 413–481. -/ def windowAtFrom413To482 (i : Nat) : List Letter :=
  if i < 447 then windowAtFrom413To447 i else windowAtFrom447To482 i
/-- Windows 482–489. -/ def windowAtFrom482To490 (i : Nat) : List Letter :=
  ([factor1558, factor1559, factor1560, factor1561, factor1562, factor1563, factor1564,
    factor1565] : List (List Letter)).getD (i - 482) ([])
/-- Windows 490–498. -/ def windowAtFrom490To499 (i : Nat) : List Letter :=
  ([factor1566, factor1567, factor1568, factor1569, factor1570, factor1571, factor1572,
    factor1573, factor1574] : List (List Letter)).getD (i - 490) ([])
/-- Windows 482–498. -/ def windowAtFrom482To499 (i : Nat) : List Letter :=
  if i < 490 then windowAtFrom482To490 i else windowAtFrom490To499 i
/-- Windows 499–506. -/ def windowAtFrom499To507 (i : Nat) : List Letter :=
  ([factor1575, factor1576, factor1577, factor1578, factor1579, factor1580, factor1581,
    factor1582] : List (List Letter)).getD (i - 499) ([])
/-- Windows 507–515. -/ def windowAtFrom507To516 (i : Nat) : List Letter :=
  ([factor1583, factor1584, factor1585, factor1586, factor1587, factor1588, factor1589,
    factor1590, factor1591] : List (List Letter)).getD (i - 507) ([])
/-- Windows 499–515. -/ def windowAtFrom499To516 (i : Nat) : List Letter :=
  if i < 507 then windowAtFrom499To507 i else windowAtFrom507To516 i
/-- Windows 482–515. -/ def windowAtFrom482To516 (i : Nat) : List Letter :=
  if i < 499 then windowAtFrom482To499 i else windowAtFrom499To516 i
/-- Windows 516–523. -/ def windowAtFrom516To524 (i : Nat) : List Letter :=
  ([factor1592, factor1593, factor1594, factor1595, factor1596, factor1597, factor1598,
    factor1599] : List (List Letter)).getD (i - 516) ([])
/-- Windows 524–532. -/ def windowAtFrom524To533 (i : Nat) : List Letter :=
  ([factor1600, factor1601, factor1602, factor1603, factor1604, factor1605, factor1606,
    factor1607, factor1608] : List (List Letter)).getD (i - 524) ([])
/-- Windows 516–532. -/ def windowAtFrom516To533 (i : Nat) : List Letter :=
  if i < 524 then windowAtFrom516To524 i else windowAtFrom524To533 i
/-- Windows 533–541. -/ def windowAtFrom533To542 (i : Nat) : List Letter :=
  ([factor1609, factor1610, factor1611, factor1612, factor1613, factor1614, factor1615,
    factor1616, factor1617] : List (List Letter)).getD (i - 533) ([])
/-- Windows 542–550. -/ def windowAtFrom542To551 (i : Nat) : List Letter :=
  ([factor1618, factor1619, factor1620, factor1621, factor1622, factor1623, factor1624,
    factor1625, factor1626] : List (List Letter)).getD (i - 542) ([])
/-- Windows 533–550. -/ def windowAtFrom533To551 (i : Nat) : List Letter :=
  if i < 542 then windowAtFrom533To542 i else windowAtFrom542To551 i
/-- Windows 516–550. -/ def windowAtFrom516To551 (i : Nat) : List Letter :=
  if i < 533 then windowAtFrom516To533 i else windowAtFrom533To551 i
/-- Windows 482–550. -/ def windowAtFrom482To551 (i : Nat) : List Letter :=
  if i < 516 then windowAtFrom482To516 i else windowAtFrom516To551 i
/-- Windows 413–550. -/ def windowAtFrom413To551 (i : Nat) : List Letter :=
  if i < 482 then windowAtFrom413To482 i else windowAtFrom482To551 i
/-- Windows 275–550. -/ def windowAtFrom275To551 (i : Nat) : List Letter :=
  if i < 413 then windowAtFrom275To413 i else windowAtFrom413To551 i
/-- Windows 0–550. -/ def windowAtFrom0To551 (i : Nat) : List Letter :=
  if i < 275 then windowAtFrom0To275 i else windowAtFrom275To551 i
/-- Look up the window indexed by a raw state. -/
def windowAt := windowAtFrom0To551

/-- Edges 0–7. -/ def rawAtFrom0To8 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
    (some 9, some 10), (some 11, some 12), (some 13, some 14)] : List (Option (Fin 551) × Option
    (Fin 551))).getD (i - 0) ((none, none))
/-- Edges 8–16. -/ def rawAtFrom8To17 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 15, some 16), (some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some
    23), (some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, none)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 8) ((none, none))
/-- Edges 0–16. -/ def rawAtFrom0To17 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 8 then rawAtFrom0To8 i else rawAtFrom8To17 i
/-- Edges 17–24. -/ def rawAtFrom17To25 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 31, some 32), (some 33, some 34), (some 35, some 36), (some 37, some 38), (some 39,
    some 40), (some 41, some 42), (some 43, none), (some 44, some 45)] : List (Option (Fin 551)
    × Option (Fin 551))).getD (i - 17) ((none, none))
/-- Edges 25–33. -/ def rawAtFrom25To34 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 46, some 47), (some 48, some 49), (some 50, none), (some 51, some 52), (some 53, some
    54), (some 55, some 56), (some 57, some 58), (some 59, some 60), (some 61, some 62)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 25) ((none, none))
/-- Edges 17–33. -/ def rawAtFrom17To34 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 25 then rawAtFrom17To25 i else rawAtFrom25To34 i
/-- Edges 0–33. -/ def rawAtFrom0To34 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 17 then rawAtFrom0To17 i else rawAtFrom17To34 i
/-- Edges 34–41. -/ def rawAtFrom34To42 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 63, none), (some 64, some 65), (some 66, some 67), (some 68, some 69), (some 70, some
    71), (some 72, some 73), (some 74, none), (some 75, some 76)] : List (Option (Fin 551) ×
    Option (Fin 551))).getD (i - 34) ((none, none))
/-- Edges 42–50. -/ def rawAtFrom42To51 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 77, some 78), (some 79, some 80), (some 81, some 82), (some 83, some 84), (some 85,
    some 86), (some 87, none), (some 88, some 89), (some 90, some 91), (some 92, some 93)] :
    List (Option (Fin 551) × Option (Fin 551))).getD (i - 42) ((none, none))
/-- Edges 34–50. -/ def rawAtFrom34To51 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 42 then rawAtFrom34To42 i else rawAtFrom42To51 i
/-- Edges 51–58. -/ def rawAtFrom51To59 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 94, some 95), (some 96, some 97), (some 98, some 99), (some 100, none), (some 101,
    some 102), (some 103, some 104), (some 105, some 106), (some 107, some 108)] : List (Option
    (Fin 551) × Option (Fin 551))).getD (i - 51) ((none, none))
/-- Edges 59–67. -/ def rawAtFrom59To68 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 109, some 110), (some 111, none), (some 112, some 113), (some 114, some 115), (some
    116, some 117), (some 118, some 119), (some 120, some 121), (some 122, some 123), (some 124,
    none)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 59) ((none, none))
/-- Edges 51–67. -/ def rawAtFrom51To68 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 59 then rawAtFrom51To59 i else rawAtFrom59To68 i
/-- Edges 34–67. -/ def rawAtFrom34To68 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 51 then rawAtFrom34To51 i else rawAtFrom51To68 i
/-- Edges 0–67. -/ def rawAtFrom0To68 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 34 then rawAtFrom0To34 i else rawAtFrom34To68 i
/-- Edges 68–75. -/ def rawAtFrom68To76 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 125, some 126), (some 127, some 128), (some 129, some 130), (some 131, none), (some
    132, some 133), (some 134, some 135), (some 136, some 137), (some 138, some 139)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 68) ((none, none))
/-- Edges 76–84. -/ def rawAtFrom76To85 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 140, some 141), (some 142, some 143), (some 144, none), (some 145, some 146), (some
    147, some 148), (some 149, some 150), (some 151, some 152), (some 153, some 154), (some 155,
    none)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 76) ((none, none))
/-- Edges 68–84. -/ def rawAtFrom68To85 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 76 then rawAtFrom68To76 i else rawAtFrom76To85 i
/-- Edges 85–92. -/ def rawAtFrom85To93 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 156, some 157), (some 158, some 159), (some 160, some 161), (some 162, some 163),
    (some 164, some 165), (some 166, some 167), (some 168, none), (some 169, some 170)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 85) ((none, none))
/-- Edges 93–101. -/ def rawAtFrom93To102 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 171, some 172), (some 173, some 174), (some 175, some 176), (some 177, some 178),
    (some 179, none), (some 180, some 181), (some 182, some 183), (some 184, some 185), (some
    186, some 187)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 93) ((none, none))
/-- Edges 85–101. -/ def rawAtFrom85To102 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 93 then rawAtFrom85To93 i else rawAtFrom93To102 i
/-- Edges 68–101. -/ def rawAtFrom68To102 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 85 then rawAtFrom68To85 i else rawAtFrom85To102 i
/-- Edges 102–109. -/ def rawAtFrom102To110 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 188, some 189), (some 190, some 191), (some 192, none), (some 193, some 194), (some
    195, some 196), (some 197, some 198), (some 199, none), (some 200, some 201)] : List (Option
    (Fin 551) × Option (Fin 551))).getD (i - 102) ((none, none))
/-- Edges 110–118. -/ def rawAtFrom110To119 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 202, some 203), (some 204, some 205), (some 206, some 207), (some 208, some 209),
    (some 210, some 211), (some 212, none), (some 213, some 214), (some 215, some 216), (some
    217, some 218)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 110) ((none, none))
/-- Edges 102–118. -/ def rawAtFrom102To119 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 110 then rawAtFrom102To110 i else rawAtFrom110To119 i
/-- Edges 119–127. -/ def rawAtFrom119To128 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 219, some 220), (some 221, some 222), (some 223, none), (some 224, some 225), (some
    226, some 227), (some 228, some 229), (some 230, some 231), (some 232, some 233), (some 234,
    some 235)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 119) ((none, none))
/-- Edges 128–136. -/ def rawAtFrom128To137 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 236, none), (some 237, some 238), (some 239, some 240), (some 241, some 242), (some
    243, some 244), (some 245, some 246), (some 247, some 248), (some 249, none), (some 250,
    some 251)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 128) ((none, none))
/-- Edges 119–136. -/ def rawAtFrom119To137 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 128 then rawAtFrom119To128 i else rawAtFrom128To137 i
/-- Edges 102–136. -/ def rawAtFrom102To137 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 119 then rawAtFrom102To119 i else rawAtFrom119To137 i
/-- Edges 68–136. -/ def rawAtFrom68To137 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 102 then rawAtFrom68To102 i else rawAtFrom102To137 i
/-- Edges 0–136. -/ def rawAtFrom0To137 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 68 then rawAtFrom0To68 i else rawAtFrom68To137 i
/-- Edges 137–144. -/ def rawAtFrom137To145 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 252, some 253), (some 254, some 255), (some 256, some 257), (some 258, some 259),
    (some 260, none), (some 261, some 262), (some 263, some 264), (some 265, some 266)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 137) ((none, none))
/-- Edges 145–153. -/ def rawAtFrom145To154 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 267, some 268), (some 269, some 270), (some 271, some 272), (some 273, none), (some 0,
    some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 145) ((none, none))
/-- Edges 137–153. -/ def rawAtFrom137To154 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 145 then rawAtFrom137To145 i else rawAtFrom145To154 i
/-- Edges 154–161. -/ def rawAtFrom154To162 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16), (some 17,
    some 18), (some 19, none), (some 20, some 21), (some 22, some 23)] : List (Option (Fin 551)
    × Option (Fin 551))).getD (i - 154) ((none, none))
/-- Edges 162–170. -/ def rawAtFrom162To171 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 24, some 25), (some 26, some 27), (some 28, some 29), (some 30, none), (some 31, some
    32), (some 33, some 34), (some 35, some 36), (some 37, some 38), (some 39, some 40)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 162) ((none, none))
/-- Edges 154–170. -/ def rawAtFrom154To171 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 162 then rawAtFrom154To162 i else rawAtFrom162To171 i
/-- Edges 137–170. -/ def rawAtFrom137To171 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 154 then rawAtFrom137To154 i else rawAtFrom154To171 i
/-- Edges 171–178. -/ def rawAtFrom171To179 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 41, some 42), (some 43, none), (some 44, some 45), (some 46, some 47), (some 48, some
    49), (some 50, none), (some 274, some 275), (some 276, some 277)] : List (Option (Fin 551) ×
    Option (Fin 551))).getD (i - 171) ((none, none))
/-- Edges 179–187. -/ def rawAtFrom179To188 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 278, some 279), (some 280, some 281), (some 282, some 283), (some 284, some 285),
    (some 286, none), (some 287, some 288), (some 289, some 290), (some 291, some 292), (some
    293, some 294)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 179) ((none, none))
/-- Edges 171–187. -/ def rawAtFrom171To188 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 179 then rawAtFrom171To179 i else rawAtFrom179To188 i
/-- Edges 188–196. -/ def rawAtFrom188To197 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 295, some 296), (some 297, none), (some 298, some 299), (some 300, some 301), (some
    302, some 303), (some 304, some 305), (some 306, some 307), (some 308, some 309), (some 310,
    none)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 188) ((none, none))
/-- Edges 197–205. -/ def rawAtFrom197To206 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 311, some 312), (some 313, some 314), (some 315, some 316), (some 317, some 318),
    (some 319, some 320), (some 321, some 322), (some 323, none), (some 324, some 325), (some
    326, some 327)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 197) ((none, none))
/-- Edges 188–205. -/ def rawAtFrom188To206 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 197 then rawAtFrom188To197 i else rawAtFrom197To206 i
/-- Edges 171–205. -/ def rawAtFrom171To206 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 188 then rawAtFrom171To188 i else rawAtFrom188To206 i
/-- Edges 137–205. -/ def rawAtFrom137To206 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 171 then rawAtFrom137To171 i else rawAtFrom171To206 i
/-- Edges 206–213. -/ def rawAtFrom206To214 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 328, some 329), (some 330, some 331), (some 332, some 333), (some 334, none), (some
    335, some 336), (some 337, some 338), (some 339, some 340), (some 341, some 342)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 206) ((none, none))
/-- Edges 214–222. -/ def rawAtFrom214To223 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 343, some 344), (some 345, some 346), (some 347, none), (some 348, some 349), (some
    350, some 351), (some 352, some 353), (some 354, none), (some 355, some 356), (some 357,
    some 358)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 214) ((none, none))
/-- Edges 206–222. -/ def rawAtFrom206To223 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 214 then rawAtFrom206To214 i else rawAtFrom214To223 i
/-- Edges 223–230. -/ def rawAtFrom223To231 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 359, some 360), (some 361, some 362), (some 363, some 364), (some 365, some 366),
    (some 367, none), (some 368, some 369), (some 370, some 371), (some 372, some 373)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 223) ((none, none))
/-- Edges 231–239. -/ def rawAtFrom231To240 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 374, some 375), (some 376, some 377), (some 378, none), (some 379, some 380), (some
    381, some 382), (some 383, some 384), (some 385, some 386), (some 387, some 388), (some 389,
    some 390)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 231) ((none, none))
/-- Edges 223–239. -/ def rawAtFrom223To240 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 231 then rawAtFrom223To231 i else rawAtFrom231To240 i
/-- Edges 206–239. -/ def rawAtFrom206To240 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 223 then rawAtFrom206To223 i else rawAtFrom223To240 i
/-- Edges 240–247. -/ def rawAtFrom240To248 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 391, none), (some 392, some 393), (some 394, some 395), (some 396, some 397), (some
    398, some 399), (some 400, some 401), (some 402, none), (some 403, some 404)] : List (Option
    (Fin 551) × Option (Fin 551))).getD (i - 240) ((none, none))
/-- Edges 248–256. -/ def rawAtFrom248To257 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 405, some 406), (some 407, some 408), (some 409, some 410), (some 411, some 412),
    (some 413, some 414), (some 415, none), (some 416, some 417), (some 418, some 419), (some
    420, some 421)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 248) ((none, none))
/-- Edges 240–256. -/ def rawAtFrom240To257 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 248 then rawAtFrom240To248 i else rawAtFrom248To257 i
/-- Edges 257–265. -/ def rawAtFrom257To266 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 422, none), (some 423, some 424), (some 425, some 426), (some 427, some 428), (some
    429, some 430), (some 431, some 432), (some 433, some 434), (some 435, none), (some 436,
    some 437)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 257) ((none, none))
/-- Edges 266–274. -/ def rawAtFrom266To275 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 438, some 439), (some 440, some 441), (some 442, some 443), (some 444, some 445),
    (some 446, none), (some 447, some 448), (some 449, some 450), (some 451, some 452), (some
    94, some 95)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 266) ((none, none))
/-- Edges 257–274. -/ def rawAtFrom257To275 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 266 then rawAtFrom257To266 i else rawAtFrom266To275 i
/-- Edges 240–274. -/ def rawAtFrom240To275 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 257 then rawAtFrom240To257 i else rawAtFrom257To275 i
/-- Edges 206–274. -/ def rawAtFrom206To275 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 240 then rawAtFrom206To240 i else rawAtFrom240To275 i
/-- Edges 137–274. -/ def rawAtFrom137To275 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 206 then rawAtFrom137To206 i else rawAtFrom206To275 i
/-- Edges 0–274. -/ def rawAtFrom0To275 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 137 then rawAtFrom0To137 i else rawAtFrom137To275 i
/-- Edges 275–282. -/ def rawAtFrom275To283 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 96, some 97), (some 98, some 99), (some 100, none), (some 101, some 102), (some 103,
    some 104), (some 105, some 106), (some 107, some 108), (some 109, some 110)] : List (Option
    (Fin 551) × Option (Fin 551))).getD (i - 275) ((none, none))
/-- Edges 283–291. -/ def rawAtFrom283To292 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 111, none), (some 112, some 113), (some 114, some 115), (some 116, some 117), (some
    118, some 119), (some 120, some 121), (some 122, some 123), (some 124, none), (some 125,
    some 126)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 283) ((none, none))
/-- Edges 275–291. -/ def rawAtFrom275To292 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 283 then rawAtFrom275To283 i else rawAtFrom283To292 i
/-- Edges 292–299. -/ def rawAtFrom292To300 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 127, some 128), (some 129, some 130), (some 131, none), (some 132, some 133), (some
    134, some 135), (some 136, some 137), (some 138, some 139), (some 140, some 141)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 292) ((none, none))
/-- Edges 300–308. -/ def rawAtFrom300To309 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 142, some 143), (some 144, none), (some 145, some 146), (some 147, some 148), (some
    149, some 150), (some 151, some 152), (some 153, some 154), (some 155, none), (some 156,
    some 157)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 300) ((none, none))
/-- Edges 292–308. -/ def rawAtFrom292To309 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 300 then rawAtFrom292To300 i else rawAtFrom300To309 i
/-- Edges 275–308. -/ def rawAtFrom275To309 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 292 then rawAtFrom275To292 i else rawAtFrom292To309 i
/-- Edges 309–316. -/ def rawAtFrom309To317 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 158, some 159), (some 160, some 161), (some 162, some 163), (some 164, some 165),
    (some 166, some 167), (some 168, none), (some 169, some 170), (some 171, some 172)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 309) ((none, none))
/-- Edges 317–325. -/ def rawAtFrom317To326 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 173, some 174), (some 175, some 176), (some 177, some 178), (some 179, none), (some
    180, some 181), (some 182, some 183), (some 184, some 185), (some 186, some 187), (some 188,
    some 189)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 317) ((none, none))
/-- Edges 309–325. -/ def rawAtFrom309To326 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 317 then rawAtFrom309To317 i else rawAtFrom317To326 i
/-- Edges 326–334. -/ def rawAtFrom326To335 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 190, some 191), (some 192, none), (some 193, some 194), (some 195, some 196), (some
    197, some 198), (some 199, none), (some 200, some 201), (some 202, some 203), (some 204,
    some 205)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 326) ((none, none))
/-- Edges 335–343. -/ def rawAtFrom335To344 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 206, some 207), (some 208, some 209), (some 210, some 211), (some 212, none), (some
    213, some 214), (some 215, some 216), (some 217, some 218), (some 219, some 220), (some 221,
    some 222)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 335) ((none, none))
/-- Edges 326–343. -/ def rawAtFrom326To344 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 335 then rawAtFrom326To335 i else rawAtFrom335To344 i
/-- Edges 309–343. -/ def rawAtFrom309To344 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 326 then rawAtFrom309To326 i else rawAtFrom326To344 i
/-- Edges 275–343. -/ def rawAtFrom275To344 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 309 then rawAtFrom275To309 i else rawAtFrom309To344 i
/-- Edges 344–351. -/ def rawAtFrom344To352 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 223, none), (some 224, some 225), (some 226, some 227), (some 228, some 229), (some
    230, some 231), (some 232, some 233), (some 234, some 235), (some 236, none)] : List (Option
    (Fin 551) × Option (Fin 551))).getD (i - 344) ((none, none))
/-- Edges 352–360. -/ def rawAtFrom352To361 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 237, some 238), (some 239, some 240), (some 241, some 242), (some 243, some 244),
    (some 245, some 246), (some 247, some 248), (some 249, none), (some 250, some 251), (some
    252, some 253)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 352) ((none, none))
/-- Edges 344–360. -/ def rawAtFrom344To361 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 352 then rawAtFrom344To352 i else rawAtFrom352To361 i
/-- Edges 361–368. -/ def rawAtFrom361To369 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 254, some 255), (some 256, some 257), (some 258, some 259), (some 260, none), (some
    261, some 262), (some 263, some 264), (some 265, some 266), (some 267, some 268)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 361) ((none, none))
/-- Edges 369–377. -/ def rawAtFrom369To378 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 269, some 270), (some 271, some 272), (some 273, none), (some 0, some 1), (some 2,
    some 3), (some 4, some 5), (some 6, none), (some 7, some 8), (some 9, some 10)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 369) ((none, none))
/-- Edges 361–377. -/ def rawAtFrom361To378 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 369 then rawAtFrom361To369 i else rawAtFrom369To378 i
/-- Edges 344–377. -/ def rawAtFrom344To378 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 361 then rawAtFrom344To361 i else rawAtFrom361To378 i
/-- Edges 378–385. -/ def rawAtFrom378To386 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 11, some 12), (some 13, some 14), (some 15, some 16), (some 17, some 18), (some 19,
    none), (some 20, some 21), (some 22, some 23), (some 24, some 25)] : List (Option (Fin 551)
    × Option (Fin 551))).getD (i - 378) ((none, none))
/-- Edges 386–394. -/ def rawAtFrom386To395 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 26, some 27), (some 28, some 29), (some 30, none), (some 31, some 32), (some 33, some
    34), (some 35, some 36), (some 37, some 38), (some 39, some 40), (some 41, some 42)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 386) ((none, none))
/-- Edges 378–394. -/ def rawAtFrom378To395 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 386 then rawAtFrom378To386 i else rawAtFrom386To395 i
/-- Edges 395–403. -/ def rawAtFrom395To404 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 43, none), (some 44, some 45), (some 46, some 47), (some 48, some 49), (some 50,
    none), (some 453, some 454), (some 455, some 456), (some 457, some 458), (some 459, some
    460)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 395) ((none, none))
/-- Edges 404–412. -/ def rawAtFrom404To413 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 461, some 462), (some 463, some 464), (some 465, none), (some 466, some 467), (some
    468, some 469), (some 470, some 471), (some 472, some 473), (some 474, some 475), (some 476,
    none)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 404) ((none, none))
/-- Edges 395–412. -/ def rawAtFrom395To413 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 404 then rawAtFrom395To404 i else rawAtFrom404To413 i
/-- Edges 378–412. -/ def rawAtFrom378To413 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 395 then rawAtFrom378To395 i else rawAtFrom395To413 i
/-- Edges 344–412. -/ def rawAtFrom344To413 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 378 then rawAtFrom344To378 i else rawAtFrom378To413 i
/-- Edges 275–412. -/ def rawAtFrom275To413 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 344 then rawAtFrom275To344 i else rawAtFrom344To413 i
/-- Edges 413–420. -/ def rawAtFrom413To421 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 477, some 478), (some 479, some 480), (some 481, some 482), (some 483, some 484),
    (some 485, some 486), (some 487, some 488), (some 489, none), (some 490, some 491)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 413) ((none, none))
/-- Edges 421–429. -/ def rawAtFrom421To430 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 492, some 493), (some 494, some 495), (some 496, some 497), (some 498, some 499),
    (some 500, some 501), (some 502, none), (some 503, some 504), (some 505, some 506), (some
    507, some 508)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 421) ((none, none))
/-- Edges 413–429. -/ def rawAtFrom413To430 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 421 then rawAtFrom413To421 i else rawAtFrom421To430 i
/-- Edges 430–437. -/ def rawAtFrom430To438 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 509, some 510), (some 511, some 512), (some 513, none), (some 514, some 515), (some
    516, some 517), (some 518, some 519), (some 520, some 521), (some 522, some 523)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 430) ((none, none))
/-- Edges 438–446. -/ def rawAtFrom438To447 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 524, some 525), (some 526, none), (some 527, some 528), (some 529, some 530), (some
    531, some 532), (some 533, none), (some 534, some 535), (some 536, some 537), (some 538,
    some 539)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 438) ((none, none))
/-- Edges 430–446. -/ def rawAtFrom430To447 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 438 then rawAtFrom430To438 i else rawAtFrom438To447 i
/-- Edges 413–446. -/ def rawAtFrom413To447 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 430 then rawAtFrom413To430 i else rawAtFrom430To447 i
/-- Edges 447–454. -/ def rawAtFrom447To455 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 540, some 541), (some 542, some 543), (some 544, some 545), (some 546, none), (some
    547, some 548), (some 549, some 550), (some 94, some 95), (some 96, some 97)] : List (Option
    (Fin 551) × Option (Fin 551))).getD (i - 447) ((none, none))
/-- Edges 455–463. -/ def rawAtFrom455To464 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 98, some 99), (some 100, none), (some 101, some 102), (some 103, some 104), (some 105,
    some 106), (some 107, some 108), (some 109, some 110), (some 111, none), (some 112, some
    113)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 455) ((none, none))
/-- Edges 447–463. -/ def rawAtFrom447To464 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 455 then rawAtFrom447To455 i else rawAtFrom455To464 i
/-- Edges 464–472. -/ def rawAtFrom464To473 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 114, some 115), (some 116, some 117), (some 118, some 119), (some 120, some 121),
    (some 122, some 123), (some 124, none), (some 125, some 126), (some 127, some 128), (some
    129, some 130)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 464) ((none, none))
/-- Edges 473–481. -/ def rawAtFrom473To482 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 131, none), (some 132, some 133), (some 134, some 135), (some 136, some 137), (some
    138, some 139), (some 140, some 141), (some 142, some 143), (some 144, none), (some 145,
    some 146)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 473) ((none, none))
/-- Edges 464–481. -/ def rawAtFrom464To482 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 473 then rawAtFrom464To473 i else rawAtFrom473To482 i
/-- Edges 447–481. -/ def rawAtFrom447To482 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 464 then rawAtFrom447To464 i else rawAtFrom464To482 i
/-- Edges 413–481. -/ def rawAtFrom413To482 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 447 then rawAtFrom413To447 i else rawAtFrom447To482 i
/-- Edges 482–489. -/ def rawAtFrom482To490 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 147, some 148), (some 149, some 150), (some 151, some 152), (some 153, some 154),
    (some 155, none), (some 156, some 157), (some 158, some 159), (some 160, some 161)] : List
    (Option (Fin 551) × Option (Fin 551))).getD (i - 482) ((none, none))
/-- Edges 490–498. -/ def rawAtFrom490To499 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 162, some 163), (some 164, some 165), (some 166, some 167), (some 168, none), (some
    169, some 170), (some 171, some 172), (some 173, some 174), (some 175, some 176), (some 177,
    some 178)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 490) ((none, none))
/-- Edges 482–498. -/ def rawAtFrom482To499 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 490 then rawAtFrom482To490 i else rawAtFrom490To499 i
/-- Edges 499–506. -/ def rawAtFrom499To507 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 179, none), (some 180, some 181), (some 182, some 183), (some 184, some 185), (some
    186, some 187), (some 188, some 189), (some 190, some 191), (some 192, none)] : List (Option
    (Fin 551) × Option (Fin 551))).getD (i - 499) ((none, none))
/-- Edges 507–515. -/ def rawAtFrom507To516 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 193, some 194), (some 195, some 196), (some 197, some 198), (some 199, none), (some
    200, some 201), (some 202, some 203), (some 204, some 205), (some 206, some 207), (some 208,
    some 209)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 507) ((none, none))
/-- Edges 499–515. -/ def rawAtFrom499To516 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 507 then rawAtFrom499To507 i else rawAtFrom507To516 i
/-- Edges 482–515. -/ def rawAtFrom482To516 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 499 then rawAtFrom482To499 i else rawAtFrom499To516 i
/-- Edges 516–523. -/ def rawAtFrom516To524 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 210, some 211), (some 212, none), (some 213, some 214), (some 215, some 216), (some
    217, some 218), (some 219, some 220), (some 221, some 222), (some 223, none)] : List (Option
    (Fin 551) × Option (Fin 551))).getD (i - 516) ((none, none))
/-- Edges 524–532. -/ def rawAtFrom524To533 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 224, some 225), (some 226, some 227), (some 228, some 229), (some 230, some 231),
    (some 232, some 233), (some 234, some 235), (some 236, none), (some 237, some 238), (some
    239, some 240)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 524) ((none, none))
/-- Edges 516–532. -/ def rawAtFrom516To533 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 524 then rawAtFrom516To524 i else rawAtFrom524To533 i
/-- Edges 533–541. -/ def rawAtFrom533To542 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 241, some 242), (some 243, some 244), (some 245, some 246), (some 247, some 248),
    (some 249, none), (some 250, some 251), (some 252, some 253), (some 254, some 255), (some
    256, some 257)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 533) ((none, none))
/-- Edges 542–550. -/ def rawAtFrom542To551 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  ([(some 258, some 259), (some 260, none), (some 261, some 262), (some 263, some 264), (some
    265, some 266), (some 267, some 268), (some 269, some 270), (some 271, some 272), (some 273,
    none)] : List (Option (Fin 551) × Option (Fin 551))).getD (i - 542) ((none, none))
/-- Edges 533–550. -/ def rawAtFrom533To551 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 542 then rawAtFrom533To542 i else rawAtFrom542To551 i
/-- Edges 516–550. -/ def rawAtFrom516To551 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 533 then rawAtFrom516To533 i else rawAtFrom533To551 i
/-- Edges 482–550. -/ def rawAtFrom482To551 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 516 then rawAtFrom482To516 i else rawAtFrom516To551 i
/-- Edges 413–550. -/ def rawAtFrom413To551 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 482 then rawAtFrom413To482 i else rawAtFrom482To551 i
/-- Edges 275–550. -/ def rawAtFrom275To551 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 413 then rawAtFrom275To413 i else rawAtFrom413To551 i
/-- Edges 0–550. -/ def rawAtFrom0To551 (i : Nat) : Option (Fin 551) × Option (Fin 551) :=
  if i < 275 then rawAtFrom0To275 i else rawAtFrom275To551 i
/-- Look up the two partial transitions at a raw state. -/
def rawAt := rawAtFrom0To551

/-- Steps 0–5. -/ def rowAtFrom0To6 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 7),
    (some 2, some 8)] : List (Option (Fin 106) × Option (Fin 106))).getD (i - 0) ((none, none))
/-- Steps 6–12. -/ def rowAtFrom6To13 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 9, some 10), (some 11, some 12), (some 13, none), (some 0, some 14), (some 15, some
    16), (some 17, some 18), (some 19, none)] : List (Option (Fin 106) × Option (Fin 106))).getD
    (i - 6) ((none, none))
/-- Steps 0–12. -/ def rowAtFrom0To13 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 6 then rowAtFrom0To6 i else rowAtFrom6To13 i
/-- Steps 13–18. -/ def rowAtFrom13To19 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 20, some 21), (some 22, some 3), (some 23, some 18), (some 24, none), (some 0, some
    25), (some 2, some 26)] : List (Option (Fin 106) × Option (Fin 106))).getD (i - 13) ((none,
    none))
/-- Steps 19–25. -/ def rowAtFrom19To26 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 9, some 27), (some 0, some 28), (some 29, some 30), (some 31, some 32), (some 0, some
    33), (some 20, some 34), (some 35, some 36)] : List (Option (Fin 106) × Option (Fin
    106))).getD (i - 19) ((none, none))
/-- Steps 13–25. -/ def rowAtFrom13To26 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 19 then rowAtFrom13To19 i else rowAtFrom19To26 i
/-- Steps 0–25. -/ def rowAtFrom0To26 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 13 then rowAtFrom0To13 i else rowAtFrom13To26 i
/-- Steps 26–31. -/ def rowAtFrom26To32 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 37, none), (some 38, some 39), (some 40, some 3), (some 41, some 18), (some 42, none),
    (some 0, some 43)] : List (Option (Fin 106) × Option (Fin 106))).getD (i - 26) ((none,
    none))
/-- Steps 32–38. -/ def rowAtFrom32To39 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 44, some 26), (some 45, some 46), (some 47, some 48), (some 49, some 50), (some 51,
    none), (some 52, some 53), (some 54, some 50)] : List (Option (Fin 106) × Option (Fin
    106))).getD (i - 32) ((none, none))
/-- Steps 26–38. -/ def rowAtFrom26To39 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 32 then rowAtFrom26To32 i else rowAtFrom32To39 i
/-- Steps 39–45. -/ def rowAtFrom39To46 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 55, none), (some 56, some 57), (some 58, some 59), (some 52, some 60), (some 61, some
    12), (some 62, some 5), (some 63, some 64)] : List (Option (Fin 106) × Option (Fin
    106))).getD (i - 39) ((none, none))
/-- Steps 46–52. -/ def rowAtFrom46To53 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 65, none), (some 66, some 50), (some 67, none), (some 68, some 69), (some 70, some
    71), (some 72, some 73), (some 74, some 75)] : List (Option (Fin 106) × Option (Fin
    106))).getD (i - 46) ((none, none))
/-- Steps 39–52. -/ def rowAtFrom39To53 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 46 then rowAtFrom39To46 i else rowAtFrom46To53 i
/-- Steps 26–52. -/ def rowAtFrom26To53 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 39 then rowAtFrom26To39 i else rowAtFrom39To53 i
/-- Steps 0–52. -/ def rowAtFrom0To53 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 26 then rowAtFrom0To26 i else rowAtFrom26To53 i
/-- Steps 53–58. -/ def rowAtFrom53To59 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 76, some 77), (some 68, some 78), (some 79, some 80), (some 74, some 81), (some 82,
    some 71), (some 0, some 83)] : List (Option (Fin 106) × Option (Fin 106))).getD (i - 53)
    ((none, none))
/-- Steps 59–65. -/ def rowAtFrom59To66 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 45, some 84), (some 85, some 86), (some 87, some 88), (some 58, some 89), (some 90,
    some 91), (some 92, some 93), (some 94, some 95)] : List (Option (Fin 106) × Option (Fin
    106))).getD (i - 59) ((none, none))
/-- Steps 53–65. -/ def rowAtFrom53To66 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 59 then rowAtFrom53To59 i else rowAtFrom59To66 i
/-- Steps 66–71. -/ def rowAtFrom66To72 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 90, some 96), (some 97, some 98), (some 0, some 1), (some 35, some 36), (some 4, some
    5), (some 37, none)] : List (Option (Fin 106) × Option (Fin 106))).getD (i - 66) ((none,
    none))
/-- Steps 72–78. -/ def rowAtFrom72To79 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 0, some 14), (some 38, some 39), (some 0, some 1), (some 40, some 3), (some 41, some
    18), (some 42, none), (some 45, some 46)] : List (Option (Fin 106) × Option (Fin 106))).getD
    (i - 72) ((none, none))
/-- Steps 66–78. -/ def rowAtFrom66To79 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 72 then rowAtFrom66To72 i else rowAtFrom72To79 i
/-- Steps 53–78. -/ def rowAtFrom53To79 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 66 then rowAtFrom53To66 i else rowAtFrom66To79 i
/-- Steps 79–84. -/ def rowAtFrom79To85 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 0, some 28), (some 47, some 48), (some 61, some 12), (some 62, some 5), (some 2, some
    3), (some 65, none)] : List (Option (Fin 106) × Option (Fin 106))).getD (i - 79) ((none,
    none))
/-- Steps 85–91. -/ def rowAtFrom85To92 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 66, some 50), (some 67, none), (some 74, some 69), (some 99, some 71), (some 11, some
    100), (some 0, some 83), (some 35, some 101)] : List (Option (Fin 106) × Option (Fin
    106))).getD (i - 85) ((none, none))
/-- Steps 79–91. -/ def rowAtFrom79To92 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 85 then rowAtFrom79To85 i else rowAtFrom85To92 i
/-- Steps 92–98. -/ def rowAtFrom92To99 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 4, some 102), (some 103, none), (some 0, some 104), (some 38, some 105), (some 45,
    some 84), (some 74, some 75), (some 85, some 86)] : List (Option (Fin 106) × Option (Fin
    106))).getD (i - 92) ((none, none))
/-- Steps 99–105. -/ def rowAtFrom99To106 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  ([(some 4, some 5), (some 19, none), (some 51, none), (some 2, some 8), (some 52, some 53),
    (some 22, some 3), (some 55, none)] : List (Option (Fin 106) × Option (Fin 106))).getD (i -
    99) ((none, none))
/-- Steps 92–105. -/ def rowAtFrom92To106 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 99 then rowAtFrom92To99 i else rowAtFrom99To106 i
/-- Steps 79–105. -/ def rowAtFrom79To106 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 92 then rowAtFrom79To92 i else rowAtFrom92To106 i
/-- Steps 53–105. -/ def rowAtFrom53To106 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 79 then rowAtFrom53To79 i else rowAtFrom79To106 i
/-- Steps 0–105. -/ def rowAtFrom0To106 (i : Nat) : Option (Fin 106) × Option (Fin 106) :=
  if i < 53 then rowAtFrom0To53 i else rowAtFrom53To106 i
/-- Look up the two partial transitions at a live state. -/
def rowAt := rowAtFrom0To106

/-- Initials 0–7. -/ def firstAtFrom0To8 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 0) (a)
/-- Initials 8–16. -/ def firstAtFrom8To17 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, b, a, c] : List (Letter)).getD (i - 8) (a)
/-- Initials 0–16. -/ def firstAtFrom0To17 (i : Nat) : Letter :=
  if i < 8 then firstAtFrom0To8 i else firstAtFrom8To17 i
/-- Initials 17–24. -/ def firstAtFrom17To25 (i : Nat) : Letter :=
  ([a, b, a, a, b, a, c, a] : List (Letter)).getD (i - 17) (a)
/-- Initials 25–33. -/ def firstAtFrom25To34 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, a, b, a] : List (Letter)).getD (i - 25) (a)
/-- Initials 17–33. -/ def firstAtFrom17To34 (i : Nat) : Letter :=
  if i < 25 then firstAtFrom17To25 i else firstAtFrom25To34 i
/-- Initials 0–33. -/ def firstAtFrom0To34 (i : Nat) : Letter :=
  if i < 17 then firstAtFrom0To17 i else firstAtFrom17To34 i
/-- Initials 34–41. -/ def firstAtFrom34To42 (i : Nat) : Letter :=
  ([c, a, b, a, b, a, c, a] : List (Letter)).getD (i - 34) (a)
/-- Initials 42–50. -/ def firstAtFrom42To51 (i : Nat) : Letter :=
  ([b, a, a, b, a, c, a, b, a] : List (Letter)).getD (i - 42) (a)
/-- Initials 34–50. -/ def firstAtFrom34To51 (i : Nat) : Letter :=
  if i < 42 then firstAtFrom34To42 i else firstAtFrom42To51 i
/-- Initials 51–58. -/ def firstAtFrom51To59 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, b] : List (Letter)).getD (i - 51) (a)
/-- Initials 59–67. -/ def firstAtFrom59To68 (i : Nat) : Letter :=
  ([a, c, a, b, a, a, b, a, c] : List (Letter)).getD (i - 59) (a)
/-- Initials 51–67. -/ def firstAtFrom51To68 (i : Nat) : Letter :=
  if i < 59 then firstAtFrom51To59 i else firstAtFrom59To68 i
/-- Initials 34–67. -/ def firstAtFrom34To68 (i : Nat) : Letter :=
  if i < 51 then firstAtFrom34To51 i else firstAtFrom51To68 i
/-- Initials 0–67. -/ def firstAtFrom0To68 (i : Nat) : Letter :=
  if i < 34 then firstAtFrom0To34 i else firstAtFrom34To68 i
/-- Initials 68–75. -/ def firstAtFrom68To76 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 68) (a)
/-- Initials 76–84. -/ def firstAtFrom76To85 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, b, a, c] : List (Letter)).getD (i - 76) (a)
/-- Initials 68–84. -/ def firstAtFrom68To85 (i : Nat) : Letter :=
  if i < 76 then firstAtFrom68To76 i else firstAtFrom76To85 i
/-- Initials 85–92. -/ def firstAtFrom85To93 (i : Nat) : Letter :=
  ([a, b, a, a, b, a, c, a] : List (Letter)).getD (i - 85) (a)
/-- Initials 93–101. -/ def firstAtFrom93To102 (i : Nat) : Letter :=
  ([b, a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 93) (a)
/-- Initials 85–101. -/ def firstAtFrom85To102 (i : Nat) : Letter :=
  if i < 93 then firstAtFrom85To93 i else firstAtFrom93To102 i
/-- Initials 68–101. -/ def firstAtFrom68To102 (i : Nat) : Letter :=
  if i < 85 then firstAtFrom68To85 i else firstAtFrom85To102 i
/-- Initials 102–109. -/ def firstAtFrom102To110 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, c, a] : List (Letter)).getD (i - 102) (a)
/-- Initials 110–118. -/ def firstAtFrom110To119 (i : Nat) : Letter :=
  ([b, a, a, b, a, c, a, b, a] : List (Letter)).getD (i - 110) (a)
/-- Initials 102–118. -/ def firstAtFrom102To119 (i : Nat) : Letter :=
  if i < 110 then firstAtFrom102To110 i else firstAtFrom110To119 i
/-- Initials 119–127. -/ def firstAtFrom119To128 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, a, b, a] : List (Letter)).getD (i - 119) (a)
/-- Initials 128–136. -/ def firstAtFrom128To137 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c, a] : List (Letter)).getD (i - 128) (a)
/-- Initials 119–136. -/ def firstAtFrom119To137 (i : Nat) : Letter :=
  if i < 128 then firstAtFrom119To128 i else firstAtFrom128To137 i
/-- Initials 102–136. -/ def firstAtFrom102To137 (i : Nat) : Letter :=
  if i < 119 then firstAtFrom102To119 i else firstAtFrom119To137 i
/-- Initials 68–136. -/ def firstAtFrom68To137 (i : Nat) : Letter :=
  if i < 102 then firstAtFrom68To102 i else firstAtFrom102To137 i
/-- Initials 0–136. -/ def firstAtFrom0To137 (i : Nat) : Letter :=
  if i < 68 then firstAtFrom0To68 i else firstAtFrom68To137 i
/-- Initials 137–144. -/ def firstAtFrom137To145 (i : Nat) : Letter :=
  ([b, a, b, a, c, a, b, a] : List (Letter)).getD (i - 137) (a)
/-- Initials 145–153. -/ def firstAtFrom145To154 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, c, a] : List (Letter)).getD (i - 145) (a)
/-- Initials 137–153. -/ def firstAtFrom137To154 (i : Nat) : Letter :=
  if i < 145 then firstAtFrom137To145 i else firstAtFrom145To154 i
/-- Initials 154–161. -/ def firstAtFrom154To162 (i : Nat) : Letter :=
  ([b, a, a, b, a, c, a, b] : List (Letter)).getD (i - 154) (a)
/-- Initials 162–170. -/ def firstAtFrom162To171 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 162) (a)
/-- Initials 154–170. -/ def firstAtFrom154To171 (i : Nat) : Letter :=
  if i < 162 then firstAtFrom154To162 i else firstAtFrom162To171 i
/-- Initials 137–170. -/ def firstAtFrom137To171 (i : Nat) : Letter :=
  if i < 154 then firstAtFrom137To154 i else firstAtFrom154To171 i
/-- Initials 171–178. -/ def firstAtFrom171To179 (i : Nat) : Letter :=
  ([a, c, a, b, a, c, a, b] : List (Letter)).getD (i - 171) (a)
/-- Initials 179–187. -/ def firstAtFrom179To188 (i : Nat) : Letter :=
  ([a, a, b, a, c, a, b, a, b] : List (Letter)).getD (i - 179) (a)
/-- Initials 171–187. -/ def firstAtFrom171To188 (i : Nat) : Letter :=
  if i < 179 then firstAtFrom171To179 i else firstAtFrom179To188 i
/-- Initials 188–196. -/ def firstAtFrom188To197 (i : Nat) : Letter :=
  ([a, c, a, b, a, a, b, a, c] : List (Letter)).getD (i - 188) (a)
/-- Initials 197–205. -/ def firstAtFrom197To206 (i : Nat) : Letter :=
  ([a, b, a, a, b, a, c, a, b] : List (Letter)).getD (i - 197) (a)
/-- Initials 188–205. -/ def firstAtFrom188To206 (i : Nat) : Letter :=
  if i < 197 then firstAtFrom188To197 i else firstAtFrom197To206 i
/-- Initials 171–205. -/ def firstAtFrom171To206 (i : Nat) : Letter :=
  if i < 188 then firstAtFrom171To188 i else firstAtFrom188To206 i
/-- Initials 137–205. -/ def firstAtFrom137To206 (i : Nat) : Letter :=
  if i < 171 then firstAtFrom137To171 i else firstAtFrom171To206 i
/-- Initials 206–213. -/ def firstAtFrom206To214 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 206) (a)
/-- Initials 214–222. -/ def firstAtFrom214To223 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, c, a, b] : List (Letter)).getD (i - 214) (a)
/-- Initials 206–222. -/ def firstAtFrom206To223 (i : Nat) : Letter :=
  if i < 214 then firstAtFrom206To214 i else firstAtFrom214To223 i
/-- Initials 223–230. -/ def firstAtFrom223To231 (i : Nat) : Letter :=
  ([a, a, b, a, c, a, b, a] : List (Letter)).getD (i - 223) (a)
/-- Initials 231–239. -/ def firstAtFrom231To240 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, a, b, a] : List (Letter)).getD (i - 231) (a)
/-- Initials 223–239. -/ def firstAtFrom223To240 (i : Nat) : Letter :=
  if i < 231 then firstAtFrom223To231 i else firstAtFrom231To240 i
/-- Initials 206–239. -/ def firstAtFrom206To240 (i : Nat) : Letter :=
  if i < 223 then firstAtFrom206To223 i else firstAtFrom223To240 i
/-- Initials 240–247. -/ def firstAtFrom240To248 (i : Nat) : Letter :=
  ([c, a, b, a, b, a, c, a] : List (Letter)).getD (i - 240) (a)
/-- Initials 248–256. -/ def firstAtFrom248To257 (i : Nat) : Letter :=
  ([b, a, a, b, a, c, a, b, a] : List (Letter)).getD (i - 248) (a)
/-- Initials 240–256. -/ def firstAtFrom240To257 (i : Nat) : Letter :=
  if i < 248 then firstAtFrom240To248 i else firstAtFrom248To257 i
/-- Initials 257–265. -/ def firstAtFrom257To266 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c, a] : List (Letter)).getD (i - 257) (a)
/-- Initials 266–274. -/ def firstAtFrom266To275 (i : Nat) : Letter :=
  ([b, a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 266) (a)
/-- Initials 257–274. -/ def firstAtFrom257To275 (i : Nat) : Letter :=
  if i < 266 then firstAtFrom257To266 i else firstAtFrom266To275 i
/-- Initials 240–274. -/ def firstAtFrom240To275 (i : Nat) : Letter :=
  if i < 257 then firstAtFrom240To257 i else firstAtFrom257To275 i
/-- Initials 206–274. -/ def firstAtFrom206To275 (i : Nat) : Letter :=
  if i < 240 then firstAtFrom206To240 i else firstAtFrom240To275 i
/-- Initials 137–274. -/ def firstAtFrom137To275 (i : Nat) : Letter :=
  if i < 206 then firstAtFrom137To206 i else firstAtFrom206To275 i
/-- Initials 0–274. -/ def firstAtFrom0To275 (i : Nat) : Letter :=
  if i < 137 then firstAtFrom0To137 i else firstAtFrom137To275 i
/-- Initials 275–282. -/ def firstAtFrom275To283 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, b, a] : List (Letter)).getD (i - 275) (a)
/-- Initials 283–291. -/ def firstAtFrom283To292 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c, a] : List (Letter)).getD (i - 283) (a)
/-- Initials 275–291. -/ def firstAtFrom275To292 (i : Nat) : Letter :=
  if i < 283 then firstAtFrom275To283 i else firstAtFrom283To292 i
/-- Initials 292–299. -/ def firstAtFrom292To300 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 292) (a)
/-- Initials 300–308. -/ def firstAtFrom300To309 (i : Nat) : Letter :=
  ([a, c, a, b, a, b, a, c, a] : List (Letter)).getD (i - 300) (a)
/-- Initials 292–308. -/ def firstAtFrom292To309 (i : Nat) : Letter :=
  if i < 300 then firstAtFrom292To300 i else firstAtFrom300To309 i
/-- Initials 275–308. -/ def firstAtFrom275To309 (i : Nat) : Letter :=
  if i < 292 then firstAtFrom275To292 i else firstAtFrom292To309 i
/-- Initials 309–316. -/ def firstAtFrom309To317 (i : Nat) : Letter :=
  ([b, a, a, b, a, c, a, b] : List (Letter)).getD (i - 309) (a)
/-- Initials 317–325. -/ def firstAtFrom317To326 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 317) (a)
/-- Initials 309–325. -/ def firstAtFrom309To326 (i : Nat) : Letter :=
  if i < 317 then firstAtFrom309To317 i else firstAtFrom317To326 i
/-- Initials 326–334. -/ def firstAtFrom326To335 (i : Nat) : Letter :=
  ([a, c, a, b, a, c, a, b, a] : List (Letter)).getD (i - 326) (a)
/-- Initials 335–343. -/ def firstAtFrom335To344 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, b, a] : List (Letter)).getD (i - 335) (a)
/-- Initials 326–343. -/ def firstAtFrom326To344 (i : Nat) : Letter :=
  if i < 335 then firstAtFrom326To335 i else firstAtFrom335To344 i
/-- Initials 309–343. -/ def firstAtFrom309To344 (i : Nat) : Letter :=
  if i < 326 then firstAtFrom309To326 i else firstAtFrom326To344 i
/-- Initials 275–343. -/ def firstAtFrom275To344 (i : Nat) : Letter :=
  if i < 309 then firstAtFrom275To309 i else firstAtFrom309To344 i
/-- Initials 344–351. -/ def firstAtFrom344To352 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c] : List (Letter)).getD (i - 344) (a)
/-- Initials 352–360. -/ def firstAtFrom352To361 (i : Nat) : Letter :=
  ([a, b, a, a, b, a, c, a, b] : List (Letter)).getD (i - 352) (a)
/-- Initials 344–360. -/ def firstAtFrom344To361 (i : Nat) : Letter :=
  if i < 352 then firstAtFrom344To352 i else firstAtFrom352To361 i
/-- Initials 361–368. -/ def firstAtFrom361To369 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 361) (a)
/-- Initials 369–377. -/ def firstAtFrom369To378 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, c, a, b] : List (Letter)).getD (i - 369) (a)
/-- Initials 361–377. -/ def firstAtFrom361To378 (i : Nat) : Letter :=
  if i < 369 then firstAtFrom361To369 i else firstAtFrom369To378 i
/-- Initials 344–377. -/ def firstAtFrom344To378 (i : Nat) : Letter :=
  if i < 361 then firstAtFrom344To361 i else firstAtFrom361To378 i
/-- Initials 378–385. -/ def firstAtFrom378To386 (i : Nat) : Letter :=
  ([a, a, b, a, c, a, b, a] : List (Letter)).getD (i - 378) (a)
/-- Initials 386–394. -/ def firstAtFrom386To395 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, a, b, a] : List (Letter)).getD (i - 386) (a)
/-- Initials 378–394. -/ def firstAtFrom378To395 (i : Nat) : Letter :=
  if i < 386 then firstAtFrom378To386 i else firstAtFrom386To395 i
/-- Initials 395–403. -/ def firstAtFrom395To404 (i : Nat) : Letter :=
  ([c, a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 395) (a)
/-- Initials 404–412. -/ def firstAtFrom404To413 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, b, a, c] : List (Letter)).getD (i - 404) (a)
/-- Initials 395–412. -/ def firstAtFrom395To413 (i : Nat) : Letter :=
  if i < 404 then firstAtFrom395To404 i else firstAtFrom404To413 i
/-- Initials 378–412. -/ def firstAtFrom378To413 (i : Nat) : Letter :=
  if i < 395 then firstAtFrom378To395 i else firstAtFrom395To413 i
/-- Initials 344–412. -/ def firstAtFrom344To413 (i : Nat) : Letter :=
  if i < 378 then firstAtFrom344To378 i else firstAtFrom378To413 i
/-- Initials 275–412. -/ def firstAtFrom275To413 (i : Nat) : Letter :=
  if i < 344 then firstAtFrom275To344 i else firstAtFrom344To413 i
/-- Initials 413–420. -/ def firstAtFrom413To421 (i : Nat) : Letter :=
  ([a, b, a, a, b, a, c, a] : List (Letter)).getD (i - 413) (a)
/-- Initials 421–429. -/ def firstAtFrom421To430 (i : Nat) : Letter :=
  ([b, a, a, b, a, c, a, b, a] : List (Letter)).getD (i - 421) (a)
/-- Initials 413–429. -/ def firstAtFrom413To430 (i : Nat) : Letter :=
  if i < 421 then firstAtFrom413To421 i else firstAtFrom421To430 i
/-- Initials 430–437. -/ def firstAtFrom430To438 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 430) (a)
/-- Initials 438–446. -/ def firstAtFrom438To447 (i : Nat) : Letter :=
  ([a, c, a, b, a, c, a, b, a] : List (Letter)).getD (i - 438) (a)
/-- Initials 430–446. -/ def firstAtFrom430To447 (i : Nat) : Letter :=
  if i < 438 then firstAtFrom430To438 i else firstAtFrom438To447 i
/-- Initials 413–446. -/ def firstAtFrom413To447 (i : Nat) : Letter :=
  if i < 430 then firstAtFrom413To430 i else firstAtFrom430To447 i
/-- Initials 447–454. -/ def firstAtFrom447To455 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, b] : List (Letter)).getD (i - 447) (a)
/-- Initials 455–463. -/ def firstAtFrom455To464 (i : Nat) : Letter :=
  ([a, c, a, b, a, b, a, c, a] : List (Letter)).getD (i - 455) (a)
/-- Initials 447–463. -/ def firstAtFrom447To464 (i : Nat) : Letter :=
  if i < 455 then firstAtFrom447To455 i else firstAtFrom455To464 i
/-- Initials 464–472. -/ def firstAtFrom464To473 (i : Nat) : Letter :=
  ([b, a, a, b, a, c, a, b, a] : List (Letter)).getD (i - 464) (a)
/-- Initials 473–481. -/ def firstAtFrom473To482 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c, a] : List (Letter)).getD (i - 473) (a)
/-- Initials 464–481. -/ def firstAtFrom464To482 (i : Nat) : Letter :=
  if i < 473 then firstAtFrom464To473 i else firstAtFrom473To482 i
/-- Initials 447–481. -/ def firstAtFrom447To482 (i : Nat) : Letter :=
  if i < 464 then firstAtFrom447To464 i else firstAtFrom464To482 i
/-- Initials 413–481. -/ def firstAtFrom413To482 (i : Nat) : Letter :=
  if i < 447 then firstAtFrom413To447 i else firstAtFrom447To482 i
/-- Initials 482–489. -/ def firstAtFrom482To490 (i : Nat) : Letter :=
  ([b, a, b, a, c, a, b, a] : List (Letter)).getD (i - 482) (a)
/-- Initials 490–498. -/ def firstAtFrom490To499 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, b, a] : List (Letter)).getD (i - 490) (a)
/-- Initials 482–498. -/ def firstAtFrom482To499 (i : Nat) : Letter :=
  if i < 490 then firstAtFrom482To490 i else firstAtFrom490To499 i
/-- Initials 499–506. -/ def firstAtFrom499To507 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c] : List (Letter)).getD (i - 499) (a)
/-- Initials 507–515. -/ def firstAtFrom507To516 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 507) (a)
/-- Initials 499–515. -/ def firstAtFrom499To516 (i : Nat) : Letter :=
  if i < 507 then firstAtFrom499To507 i else firstAtFrom507To516 i
/-- Initials 482–515. -/ def firstAtFrom482To516 (i : Nat) : Letter :=
  if i < 499 then firstAtFrom482To499 i else firstAtFrom499To516 i
/-- Initials 516–523. -/ def firstAtFrom516To524 (i : Nat) : Letter :=
  ([a, c, a, b, a, b, a, c] : List (Letter)).getD (i - 516) (a)
/-- Initials 524–532. -/ def firstAtFrom524To533 (i : Nat) : Letter :=
  ([a, b, a, a, b, a, c, a, b] : List (Letter)).getD (i - 524) (a)
/-- Initials 516–532. -/ def firstAtFrom516To533 (i : Nat) : Letter :=
  if i < 524 then firstAtFrom516To524 i else firstAtFrom524To533 i
/-- Initials 533–541. -/ def firstAtFrom533To542 (i : Nat) : Letter :=
  ([a, a, b, a, c, a, b, a, b] : List (Letter)).getD (i - 533) (a)
/-- Initials 542–550. -/ def firstAtFrom542To551 (i : Nat) : Letter :=
  ([a, c, a, b, a, a, b, a, c] : List (Letter)).getD (i - 542) (a)
/-- Initials 533–550. -/ def firstAtFrom533To551 (i : Nat) : Letter :=
  if i < 542 then firstAtFrom533To542 i else firstAtFrom542To551 i
/-- Initials 516–550. -/ def firstAtFrom516To551 (i : Nat) : Letter :=
  if i < 533 then firstAtFrom516To533 i else firstAtFrom533To551 i
/-- Initials 482–550. -/ def firstAtFrom482To551 (i : Nat) : Letter :=
  if i < 516 then firstAtFrom482To516 i else firstAtFrom516To551 i
/-- Initials 413–550. -/ def firstAtFrom413To551 (i : Nat) : Letter :=
  if i < 482 then firstAtFrom413To482 i else firstAtFrom482To551 i
/-- Initials 275–550. -/ def firstAtFrom275To551 (i : Nat) : Letter :=
  if i < 413 then firstAtFrom275To413 i else firstAtFrom413To551 i
/-- Initials 0–550. -/ def firstAtFrom0To551 (i : Nat) : Letter :=
  if i < 275 then firstAtFrom0To275 i else firstAtFrom275To551 i
/-- Look up the first letter of an indexed window. -/
def firstAt := firstAtFrom0To551

/-- Outputs 0–5. -/
def outputAtFrom0To6 (i : Nat) : Letter := ([a, b, a, c, a, b] : List (Letter)).getD (i - 0) (a)
/-- Outputs 6–12. -/ def outputAtFrom6To13 (i : Nat) : Letter :=
  ([a, b, c, a, b, a, c] : List (Letter)).getD (i - 6) (a)
/-- Outputs 0–12. -/ def outputAtFrom0To13 (i : Nat) : Letter :=
  if i < 6 then outputAtFrom0To6 i else outputAtFrom6To13 i
/-- Outputs 13–18. -/ def outputAtFrom13To19 (i : Nat) : Letter :=
  ([a, b, a, c, a, b] : List (Letter)).getD (i - 13) (a)
/-- Outputs 19–25. -/ def outputAtFrom19To26 (i : Nat) : Letter :=
  ([a, a, b, a, a, a, b] : List (Letter)).getD (i - 19) (a)
/-- Outputs 13–25. -/ def outputAtFrom13To26 (i : Nat) : Letter :=
  if i < 19 then outputAtFrom13To19 i else outputAtFrom19To26 i
/-- Outputs 0–25. -/ def outputAtFrom0To26 (i : Nat) : Letter :=
  if i < 13 then outputAtFrom0To13 i else outputAtFrom13To26 i
/-- Outputs 26–31. -/ def outputAtFrom26To32 (i : Nat) : Letter :=
  ([c, b, b, a, c, a] : List (Letter)).getD (i - 26) (a)
/-- Outputs 32–38. -/ def outputAtFrom32To39 (i : Nat) : Letter :=
  ([b, b, b, a, c, a, a] : List (Letter)).getD (i - 32) (a)
/-- Outputs 26–38. -/ def outputAtFrom26To39 (i : Nat) : Letter :=
  if i < 32 then outputAtFrom26To32 i else outputAtFrom32To39 i
/-- Outputs 39–45. -/ def outputAtFrom39To46 (i : Nat) : Letter :=
  ([c, a, a, a, b, a, a] : List (Letter)).getD (i - 39) (a)
/-- Outputs 46–52. -/ def outputAtFrom46To53 (i : Nat) : Letter :=
  ([c, a, c, a, b, a, a] : List (Letter)).getD (i - 46) (a)
/-- Outputs 39–52. -/ def outputAtFrom39To53 (i : Nat) : Letter :=
  if i < 46 then outputAtFrom39To46 i else outputAtFrom46To53 i
/-- Outputs 26–52. -/ def outputAtFrom26To53 (i : Nat) : Letter :=
  if i < 39 then outputAtFrom26To39 i else outputAtFrom39To53 i
/-- Outputs 0–52. -/ def outputAtFrom0To53 (i : Nat) : Letter :=
  if i < 26 then outputAtFrom0To26 i else outputAtFrom26To53 i
/-- Outputs 53–58. -/ def outputAtFrom53To59 (i : Nat) : Letter :=
  ([b, a, a, a, b, a] : List (Letter)).getD (i - 53) (a)
/-- Outputs 59–65. -/ def outputAtFrom59To66 (i : Nat) : Letter :=
  ([b, b, a, a, a, b, a] : List (Letter)).getD (i - 59) (a)
/-- Outputs 53–65. -/ def outputAtFrom53To66 (i : Nat) : Letter :=
  if i < 59 then outputAtFrom53To59 i else outputAtFrom59To66 i
/-- Outputs 66–71. -/ def outputAtFrom66To72 (i : Nat) : Letter :=
  ([a, a, b, a, c, a] : List (Letter)).getD (i - 66) (a)
/-- Outputs 72–78. -/ def outputAtFrom72To79 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, a] : List (Letter)).getD (i - 72) (a)
/-- Outputs 66–78. -/ def outputAtFrom66To79 (i : Nat) : Letter :=
  if i < 72 then outputAtFrom66To72 i else outputAtFrom72To79 i
/-- Outputs 53–78. -/ def outputAtFrom53To79 (i : Nat) : Letter :=
  if i < 66 then outputAtFrom53To66 i else outputAtFrom66To79 i
/-- Outputs 79–84. -/ def outputAtFrom79To85 (i : Nat) : Letter :=
  ([b, a, a, b, c, b] : List (Letter)).getD (i - 79) (a)
/-- Outputs 85–91. -/ def outputAtFrom85To92 (i : Nat) : Letter :=
  ([b, a, a, b, b, b, a] : List (Letter)).getD (i - 85) (a)
/-- Outputs 79–91. -/ def outputAtFrom79To92 (i : Nat) : Letter :=
  if i < 85 then outputAtFrom79To85 i else outputAtFrom85To92 i
/-- Outputs 92–98. -/ def outputAtFrom92To99 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a] : List (Letter)).getD (i - 92) (a)
/-- Outputs 99–105. -/ def outputAtFrom99To106 (i : Nat) : Letter :=
  ([b, b, b, a, b, c, b] : List (Letter)).getD (i - 99) (a)
/-- Outputs 92–105. -/ def outputAtFrom92To106 (i : Nat) : Letter :=
  if i < 99 then outputAtFrom92To99 i else outputAtFrom99To106 i
/-- Outputs 79–105. -/ def outputAtFrom79To106 (i : Nat) : Letter :=
  if i < 92 then outputAtFrom79To92 i else outputAtFrom92To106 i
/-- Outputs 53–105. -/ def outputAtFrom53To106 (i : Nat) : Letter :=
  if i < 79 then outputAtFrom53To79 i else outputAtFrom79To106 i
/-- Outputs 0–105. -/ def outputAtFrom0To106 (i : Nat) : Letter :=
  if i < 53 then outputAtFrom0To53 i else outputAtFrom53To106 i
/-- Look up the output letter of a live state. -/
def outputAt := outputAtFrom0To106

/-- Classes 0–7. -/ def projectionFrom0To8 (i : Nat) : Fin 106 :=
  ([0, 1, 2, 3, 4, 5, 6, 0] : List (Fin 106)).getD (i - 0) (0)
/-- Classes 8–16. -/ def projectionFrom8To17 (i : Nat) : Fin 106 :=
  ([7, 2, 8, 9, 10, 0, 1, 11, 12] : List (Fin 106)).getD (i - 8) (0)
/-- Classes 0–16. -/ def projectionFrom0To17 (i : Nat) : Fin 106 :=
  if i < 8 then projectionFrom0To8 i else projectionFrom8To17 i
/-- Classes 17–24. -/ def projectionFrom17To25 (i : Nat) : Fin 106 :=
  ([4, 5, 13, 0, 14, 15, 16, 0] : List (Fin 106)).getD (i - 17) (0)
/-- Classes 25–33. -/ def projectionFrom25To34 (i : Nat) : Fin 106 :=
  ([1, 2, 3, 17, 18, 19, 0, 7, 2] : List (Fin 106)).getD (i - 25) (0)
/-- Classes 17–33. -/ def projectionFrom17To34 (i : Nat) : Fin 106 :=
  if i < 25 then projectionFrom17To25 i else projectionFrom25To34 i
/-- Classes 0–33. -/ def projectionFrom0To34 (i : Nat) : Fin 106 :=
  if i < 17 then projectionFrom0To17 i else projectionFrom17To34 i
/-- Classes 34–41. -/ def projectionFrom34To42 (i : Nat) : Fin 106 :=
  ([8, 20, 21, 0, 1, 22, 3, 23] : List (Fin 106)).getD (i - 34) (0)
/-- Classes 42–50. -/ def projectionFrom42To51 (i : Nat) : Fin 106 :=
  ([18, 24, 0, 1, 2, 3, 4, 5, 6] : List (Fin 106)).getD (i - 42) (0)
/-- Classes 34–50. -/ def projectionFrom34To51 (i : Nat) : Fin 106 :=
  if i < 42 then projectionFrom34To42 i else projectionFrom42To51 i
/-- Classes 51–58. -/ def projectionFrom51To59 (i : Nat) : Fin 106 :=
  ([0, 25, 2, 26, 9, 27, 0, 1] : List (Fin 106)).getD (i - 51) (0)
/-- Classes 59–67. -/ def projectionFrom59To68 (i : Nat) : Fin 106 :=
  ([11, 12, 4, 5, 13, 0, 28, 29, 30] : List (Fin 106)).getD (i - 59) (0)
/-- Classes 51–67. -/ def projectionFrom51To68 (i : Nat) : Fin 106 :=
  if i < 59 then projectionFrom51To59 i else projectionFrom59To68 i
/-- Classes 34–67. -/ def projectionFrom34To68 (i : Nat) : Fin 106 :=
  if i < 51 then projectionFrom34To51 i else projectionFrom51To68 i
/-- Classes 0–67. -/ def projectionFrom0To68 (i : Nat) : Fin 106 :=
  if i < 34 then projectionFrom0To34 i else projectionFrom34To68 i
/-- Classes 68–75. -/ def projectionFrom68To76 (i : Nat) : Fin 106 :=
  ([0, 1, 2, 3, 31, 32, 6, 0] : List (Fin 106)).getD (i - 68) (0)
/-- Classes 76–84. -/ def projectionFrom76To85 (i : Nat) : Fin 106 :=
  ([33, 2, 26, 20, 34, 0, 1, 2, 3] : List (Fin 106)).getD (i - 76) (0)
/-- Classes 68–84. -/ def projectionFrom68To85 (i : Nat) : Fin 106 :=
  if i < 76 then projectionFrom68To76 i else projectionFrom76To85 i
/-- Classes 85–92. -/ def projectionFrom85To93 (i : Nat) : Fin 106 :=
  ([4, 5, 6, 0, 7, 2, 8, 9] : List (Fin 106)).getD (i - 85) (0)
/-- Classes 93–101. -/ def projectionFrom93To102 (i : Nat) : Fin 106 :=
  ([10, 0, 1, 35, 36, 4, 5, 37, 0] : List (Fin 106)).getD (i - 93) (0)
/-- Classes 85–101. -/ def projectionFrom85To102 (i : Nat) : Fin 106 :=
  if i < 93 then projectionFrom85To93 i else projectionFrom93To102 i
/-- Classes 68–101. -/ def projectionFrom68To102 (i : Nat) : Fin 106 :=
  if i < 85 then projectionFrom68To85 i else projectionFrom85To102 i
/-- Classes 102–109. -/ def projectionFrom102To110 (i : Nat) : Fin 106 :=
  ([14, 38, 39, 0, 1, 2, 3, 17] : List (Fin 106)).getD (i - 102) (0)
/-- Classes 110–118. -/ def projectionFrom110To119 (i : Nat) : Fin 106 :=
  ([18, 19, 0, 7, 2, 8, 20, 21, 0] : List (Fin 106)).getD (i - 110) (0)
/-- Classes 102–118. -/ def projectionFrom102To119 (i : Nat) : Fin 106 :=
  if i < 110 then projectionFrom102To110 i else projectionFrom110To119 i
/-- Classes 119–127. -/ def projectionFrom119To128 (i : Nat) : Fin 106 :=
  ([1, 40, 3, 41, 18, 42, 0, 1, 2] : List (Fin 106)).getD (i - 119) (0)
/-- Classes 128–136. -/ def projectionFrom128To137 (i : Nat) : Fin 106 :=
  ([3, 4, 5, 6, 0, 43, 44, 26, 9] : List (Fin 106)).getD (i - 128) (0)
/-- Classes 119–136. -/ def projectionFrom119To137 (i : Nat) : Fin 106 :=
  if i < 128 then projectionFrom119To128 i else projectionFrom128To137 i
/-- Classes 102–136. -/ def projectionFrom102To137 (i : Nat) : Fin 106 :=
  if i < 119 then projectionFrom102To119 i else projectionFrom119To137 i
/-- Classes 68–136. -/ def projectionFrom68To137 (i : Nat) : Fin 106 :=
  if i < 102 then projectionFrom68To102 i else projectionFrom102To137 i
/-- Classes 0–136. -/ def projectionFrom0To137 (i : Nat) : Fin 106 :=
  if i < 68 then projectionFrom0To68 i else projectionFrom68To137 i
/-- Classes 137–144. -/ def projectionFrom137To145 (i : Nat) : Fin 106 :=
  ([10, 0, 1, 45, 46, 4, 5, 37] : List (Fin 106)).getD (i - 137) (0)
/-- Classes 145–153. -/ def projectionFrom145To154 (i : Nat) : Fin 106 :=
  ([0, 28, 47, 48, 0, 1, 2, 3, 4] : List (Fin 106)).getD (i - 145) (0)
/-- Classes 137–153. -/ def projectionFrom137To154 (i : Nat) : Fin 106 :=
  if i < 145 then projectionFrom137To145 i else projectionFrom145To154 i
/-- Classes 154–161. -/ def projectionFrom154To162 (i : Nat) : Fin 106 :=
  ([5, 6, 0, 7, 2, 8, 9, 10] : List (Fin 106)).getD (i - 154) (0)
/-- Classes 162–170. -/ def projectionFrom162To171 (i : Nat) : Fin 106 :=
  ([0, 1, 11, 12, 4, 5, 13, 0, 14] : List (Fin 106)).getD (i - 162) (0)
/-- Classes 154–170. -/ def projectionFrom154To171 (i : Nat) : Fin 106 :=
  if i < 162 then projectionFrom154To162 i else projectionFrom162To171 i
/-- Classes 137–170. -/ def projectionFrom137To171 (i : Nat) : Fin 106 :=
  if i < 154 then projectionFrom137To154 i else projectionFrom154To171 i
/-- Classes 171–178. -/ def projectionFrom171To179 (i : Nat) : Fin 106 :=
  ([15, 16, 0, 1, 2, 3, 49, 50] : List (Fin 106)).getD (i - 171) (0)
/-- Classes 179–187. -/ def projectionFrom179To188 (i : Nat) : Fin 106 :=
  ([51, 0, 7, 2, 8, 52, 53, 0, 1] : List (Fin 106)).getD (i - 179) (0)
/-- Classes 171–187. -/ def projectionFrom171To188 (i : Nat) : Fin 106 :=
  if i < 179 then projectionFrom171To179 i else projectionFrom179To188 i
/-- Classes 188–196. -/ def projectionFrom188To197 (i : Nat) : Fin 106 :=
  ([22, 3, 54, 50, 55, 0, 1, 2, 3] : List (Fin 106)).getD (i - 188) (0)
/-- Classes 197–205. -/ def projectionFrom197To206 (i : Nat) : Fin 106 :=
  ([4, 5, 6, 0, 25, 2, 26, 9, 27] : List (Fin 106)).getD (i - 197) (0)
/-- Classes 188–205. -/ def projectionFrom188To206 (i : Nat) : Fin 106 :=
  if i < 197 then projectionFrom188To197 i else projectionFrom197To206 i
/-- Classes 171–205. -/ def projectionFrom171To206 (i : Nat) : Fin 106 :=
  if i < 188 then projectionFrom171To188 i else projectionFrom188To206 i
/-- Classes 137–205. -/ def projectionFrom137To206 (i : Nat) : Fin 106 :=
  if i < 171 then projectionFrom137To171 i else projectionFrom171To206 i
/-- Classes 206–213. -/ def projectionFrom206To214 (i : Nat) : Fin 106 :=
  ([0, 1, 11, 12, 4, 5, 13, 0] : List (Fin 106)).getD (i - 206) (0)
/-- Classes 214–222. -/ def projectionFrom214To223 (i : Nat) : Fin 106 :=
  ([28, 29, 30, 0, 1, 2, 3, 56, 57] : List (Fin 106)).getD (i - 214) (0)
/-- Classes 206–222. -/ def projectionFrom206To223 (i : Nat) : Fin 106 :=
  if i < 214 then projectionFrom206To214 i else projectionFrom214To223 i
/-- Classes 223–230. -/ def projectionFrom223To231 (i : Nat) : Fin 106 :=
  ([6, 58, 59, 2, 26, 52, 60, 0] : List (Fin 106)).getD (i - 223) (0)
/-- Classes 231–239. -/ def projectionFrom231To240 (i : Nat) : Fin 106 :=
  ([1, 2, 3, 4, 5, 6, 0, 7, 2] : List (Fin 106)).getD (i - 231) (0)
/-- Classes 223–239. -/ def projectionFrom223To240 (i : Nat) : Fin 106 :=
  if i < 231 then projectionFrom223To231 i else projectionFrom231To240 i
/-- Classes 206–239. -/ def projectionFrom206To240 (i : Nat) : Fin 106 :=
  if i < 223 then projectionFrom206To223 i else projectionFrom223To240 i
/-- Classes 240–247. -/ def projectionFrom240To248 (i : Nat) : Fin 106 :=
  ([8, 9, 10, 0, 1, 61, 12, 62] : List (Fin 106)).getD (i - 240) (0)
/-- Classes 248–256. -/ def projectionFrom248To257 (i : Nat) : Fin 106 :=
  ([5, 37, 0, 14, 15, 16, 0, 1, 2] : List (Fin 106)).getD (i - 248) (0)
/-- Classes 240–256. -/ def projectionFrom240To257 (i : Nat) : Fin 106 :=
  if i < 248 then projectionFrom240To248 i else projectionFrom248To257 i
/-- Classes 257–265. -/ def projectionFrom257To266 (i : Nat) : Fin 106 :=
  ([3, 63, 64, 65, 0, 7, 2, 8, 52] : List (Fin 106)).getD (i - 257) (0)
/-- Classes 266–274. -/ def projectionFrom266To275 (i : Nat) : Fin 106 :=
  ([53, 0, 1, 40, 3, 66, 50, 67, 68] : List (Fin 106)).getD (i - 266) (0)
/-- Classes 257–274. -/ def projectionFrom257To275 (i : Nat) : Fin 106 :=
  if i < 266 then projectionFrom257To266 i else projectionFrom266To275 i
/-- Classes 240–274. -/ def projectionFrom240To275 (i : Nat) : Fin 106 :=
  if i < 257 then projectionFrom240To257 i else projectionFrom257To275 i
/-- Classes 206–274. -/ def projectionFrom206To275 (i : Nat) : Fin 106 :=
  if i < 240 then projectionFrom206To240 i else projectionFrom240To275 i
/-- Classes 137–274. -/ def projectionFrom137To275 (i : Nat) : Fin 106 :=
  if i < 206 then projectionFrom137To206 i else projectionFrom206To275 i
/-- Classes 0–274. -/ def projectionFrom0To275 (i : Nat) : Fin 106 :=
  if i < 137 then projectionFrom0To137 i else projectionFrom137To275 i
/-- Classes 275–282. -/ def projectionFrom275To283 (i : Nat) : Fin 106 :=
  ([69, 70, 71, 72, 73, 0, 1, 11] : List (Fin 106)).getD (i - 275) (0)
/-- Classes 283–291. -/ def projectionFrom283To292 (i : Nat) : Fin 106 :=
  ([12, 4, 5, 13, 74, 75, 76, 77, 0] : List (Fin 106)).getD (i - 283) (0)
/-- Classes 275–291. -/ def projectionFrom275To292 (i : Nat) : Fin 106 :=
  if i < 283 then projectionFrom275To283 i else projectionFrom283To292 i
/-- Classes 292–299. -/ def projectionFrom292To300 (i : Nat) : Fin 106 :=
  ([1, 2, 3, 31, 32, 6, 68, 78] : List (Fin 106)).getD (i - 292) (0)
/-- Classes 300–308. -/ def projectionFrom300To309 (i : Nat) : Fin 106 :=
  ([70, 71, 79, 80, 0, 1, 2, 3, 4] : List (Fin 106)).getD (i - 300) (0)
/-- Classes 292–308. -/ def projectionFrom292To309 (i : Nat) : Fin 106 :=
  if i < 300 then projectionFrom292To300 i else projectionFrom300To309 i
/-- Classes 275–308. -/ def projectionFrom275To309 (i : Nat) : Fin 106 :=
  if i < 292 then projectionFrom275To292 i else projectionFrom292To309 i
/-- Classes 309–316. -/ def projectionFrom309To317 (i : Nat) : Fin 106 :=
  ([5, 6, 0, 7, 2, 8, 9, 10] : List (Fin 106)).getD (i - 309) (0)
/-- Classes 317–325. -/ def projectionFrom317To326 (i : Nat) : Fin 106 :=
  ([0, 1, 35, 36, 4, 5, 37, 0, 14] : List (Fin 106)).getD (i - 317) (0)
/-- Classes 309–325. -/ def projectionFrom309To326 (i : Nat) : Fin 106 :=
  if i < 317 then projectionFrom309To317 i else projectionFrom317To326 i
/-- Classes 326–334. -/ def projectionFrom326To335 (i : Nat) : Fin 106 :=
  ([38, 39, 0, 1, 2, 3, 17, 18, 19] : List (Fin 106)).getD (i - 326) (0)
/-- Classes 335–343. -/ def projectionFrom335To344 (i : Nat) : Fin 106 :=
  ([0, 7, 2, 8, 20, 21, 0, 1, 40] : List (Fin 106)).getD (i - 335) (0)
/-- Classes 326–343. -/ def projectionFrom326To344 (i : Nat) : Fin 106 :=
  if i < 335 then projectionFrom326To335 i else projectionFrom335To344 i
/-- Classes 309–343. -/ def projectionFrom309To344 (i : Nat) : Fin 106 :=
  if i < 326 then projectionFrom309To326 i else projectionFrom326To344 i
/-- Classes 275–343. -/ def projectionFrom275To344 (i : Nat) : Fin 106 :=
  if i < 309 then projectionFrom275To309 i else projectionFrom309To344 i
/-- Classes 344–351. -/ def projectionFrom344To352 (i : Nat) : Fin 106 :=
  ([3, 41, 18, 42, 0, 1, 2, 3] : List (Fin 106)).getD (i - 344) (0)
/-- Classes 352–360. -/ def projectionFrom352To361 (i : Nat) : Fin 106 :=
  ([4, 5, 6, 74, 81, 82, 71, 9, 10] : List (Fin 106)).getD (i - 352) (0)
/-- Classes 344–360. -/ def projectionFrom344To361 (i : Nat) : Fin 106 :=
  if i < 352 then projectionFrom344To352 i else projectionFrom352To361 i
/-- Classes 361–368. -/ def projectionFrom361To369 (i : Nat) : Fin 106 :=
  ([0, 83, 45, 84, 4, 5, 37, 74] : List (Fin 106)).getD (i - 361) (0)
/-- Classes 369–377. -/ def projectionFrom369To378 (i : Nat) : Fin 106 :=
  ([75, 85, 86, 0, 1, 2, 3, 4, 5] : List (Fin 106)).getD (i - 369) (0)
/-- Classes 361–377. -/ def projectionFrom361To378 (i : Nat) : Fin 106 :=
  if i < 369 then projectionFrom361To369 i else projectionFrom369To378 i
/-- Classes 344–377. -/ def projectionFrom344To378 (i : Nat) : Fin 106 :=
  if i < 361 then projectionFrom344To361 i else projectionFrom361To378 i
/-- Classes 378–385. -/ def projectionFrom378To386 (i : Nat) : Fin 106 :=
  ([6, 0, 7, 2, 8, 9, 10, 0] : List (Fin 106)).getD (i - 378) (0)
/-- Classes 386–394. -/ def projectionFrom386To395 (i : Nat) : Fin 106 :=
  ([1, 11, 12, 4, 5, 13, 0, 14, 15] : List (Fin 106)).getD (i - 386) (0)
/-- Classes 378–394. -/ def projectionFrom378To395 (i : Nat) : Fin 106 :=
  if i < 386 then projectionFrom378To386 i else projectionFrom386To395 i
/-- Classes 395–403. -/ def projectionFrom395To404 (i : Nat) : Fin 106 :=
  ([16, 0, 1, 2, 3, 87, 88, 19, 58] : List (Fin 106)).getD (i - 395) (0)
/-- Classes 404–412. -/ def projectionFrom404To413 (i : Nat) : Fin 106 :=
  ([89, 2, 8, 52, 53, 0, 1, 22, 3] : List (Fin 106)).getD (i - 404) (0)
/-- Classes 395–412. -/ def projectionFrom395To413 (i : Nat) : Fin 106 :=
  if i < 404 then projectionFrom395To404 i else projectionFrom404To413 i
/-- Classes 378–412. -/ def projectionFrom378To413 (i : Nat) : Fin 106 :=
  if i < 395 then projectionFrom378To395 i else projectionFrom395To413 i
/-- Classes 344–412. -/ def projectionFrom344To413 (i : Nat) : Fin 106 :=
  if i < 378 then projectionFrom344To378 i else projectionFrom378To413 i
/-- Classes 275–412. -/ def projectionFrom275To413 (i : Nat) : Fin 106 :=
  if i < 344 then projectionFrom275To344 i else projectionFrom344To413 i
/-- Classes 413–420. -/ def projectionFrom413To421 (i : Nat) : Fin 106 :=
  ([23, 18, 24, 0, 1, 2, 3, 4] : List (Fin 106)).getD (i - 413) (0)
/-- Classes 421–429. -/ def projectionFrom421To430 (i : Nat) : Fin 106 :=
  ([5, 6, 90, 91, 92, 93, 94, 95, 0] : List (Fin 106)).getD (i - 421) (0)
/-- Classes 413–429. -/ def projectionFrom413To430 (i : Nat) : Fin 106 :=
  if i < 421 then projectionFrom413To421 i else projectionFrom421To430 i
/-- Classes 430–437. -/ def projectionFrom430To438 (i : Nat) : Fin 106 :=
  ([1, 11, 12, 4, 5, 13, 74, 75] : List (Fin 106)).getD (i - 430) (0)
/-- Classes 438–446. -/ def projectionFrom438To447 (i : Nat) : Fin 106 :=
  ([76, 77, 0, 1, 2, 3, 56, 57, 6] : List (Fin 106)).getD (i - 438) (0)
/-- Classes 430–446. -/ def projectionFrom430To447 (i : Nat) : Fin 106 :=
  if i < 438 then projectionFrom430To438 i else projectionFrom438To447 i
/-- Classes 413–446. -/ def projectionFrom413To447 (i : Nat) : Fin 106 :=
  if i < 430 then projectionFrom413To430 i else projectionFrom430To447 i
/-- Classes 447–454. -/ def projectionFrom447To455 (i : Nat) : Fin 106 :=
  ([90, 96, 70, 71, 97, 98, 74, 69] : List (Fin 106)).getD (i - 447) (0)
/-- Classes 455–463. -/ def projectionFrom455To464 (i : Nat) : Fin 106 :=
  ([99, 71, 9, 27, 0, 83, 11, 100, 4] : List (Fin 106)).getD (i - 455) (0)
/-- Classes 447–463. -/ def projectionFrom447To464 (i : Nat) : Fin 106 :=
  if i < 455 then projectionFrom447To455 i else projectionFrom455To464 i
/-- Classes 464–472. -/ def projectionFrom464To473 (i : Nat) : Fin 106 :=
  ([5, 13, 74, 75, 76, 77, 0, 1, 2] : List (Fin 106)).getD (i - 464) (0)
/-- Classes 473–481. -/ def projectionFrom473To482 (i : Nat) : Fin 106 :=
  ([3, 31, 32, 6, 0, 33, 2, 26, 20] : List (Fin 106)).getD (i - 473) (0)
/-- Classes 464–481. -/ def projectionFrom464To482 (i : Nat) : Fin 106 :=
  if i < 473 then projectionFrom464To473 i else projectionFrom473To482 i
/-- Classes 447–481. -/ def projectionFrom447To482 (i : Nat) : Fin 106 :=
  if i < 464 then projectionFrom447To464 i else projectionFrom464To482 i
/-- Classes 413–481. -/ def projectionFrom413To482 (i : Nat) : Fin 106 :=
  if i < 447 then projectionFrom413To447 i else projectionFrom447To482 i
/-- Classes 482–489. -/ def projectionFrom482To490 (i : Nat) : Fin 106 :=
  ([34, 0, 1, 2, 3, 4, 5, 6] : List (Fin 106)).getD (i - 482) (0)
/-- Classes 490–498. -/ def projectionFrom490To499 (i : Nat) : Fin 106 :=
  ([0, 7, 2, 8, 9, 10, 0, 83, 35] : List (Fin 106)).getD (i - 490) (0)
/-- Classes 482–498. -/ def projectionFrom482To499 (i : Nat) : Fin 106 :=
  if i < 490 then projectionFrom482To490 i else projectionFrom490To499 i
/-- Classes 499–506. -/ def projectionFrom499To507 (i : Nat) : Fin 106 :=
  ([101, 4, 102, 103, 0, 104, 38, 105] : List (Fin 106)).getD (i - 499) (0)
/-- Classes 507–515. -/ def projectionFrom507To516 (i : Nat) : Fin 106 :=
  ([0, 1, 2, 3, 17, 18, 19, 0, 7] : List (Fin 106)).getD (i - 507) (0)
/-- Classes 499–515. -/ def projectionFrom499To516 (i : Nat) : Fin 106 :=
  if i < 507 then projectionFrom499To507 i else projectionFrom507To516 i
/-- Classes 482–515. -/ def projectionFrom482To516 (i : Nat) : Fin 106 :=
  if i < 499 then projectionFrom482To499 i else projectionFrom499To516 i
/-- Classes 516–523. -/ def projectionFrom516To524 (i : Nat) : Fin 106 :=
  ([2, 8, 20, 21, 0, 1, 40, 3] : List (Fin 106)).getD (i - 516) (0)
/-- Classes 524–532. -/ def projectionFrom524To533 (i : Nat) : Fin 106 :=
  ([41, 18, 42, 0, 1, 2, 3, 4, 5] : List (Fin 106)).getD (i - 524) (0)
/-- Classes 516–532. -/ def projectionFrom516To533 (i : Nat) : Fin 106 :=
  if i < 524 then projectionFrom516To524 i else projectionFrom524To533 i
/-- Classes 533–541. -/ def projectionFrom533To542 (i : Nat) : Fin 106 :=
  ([6, 74, 81, 82, 71, 9, 10, 0, 83] : List (Fin 106)).getD (i - 533) (0)
/-- Classes 542–550. -/ def projectionFrom542To551 (i : Nat) : Fin 106 :=
  ([45, 84, 4, 5, 37, 74, 75, 85, 86] : List (Fin 106)).getD (i - 542) (0)
/-- Classes 533–550. -/ def projectionFrom533To551 (i : Nat) : Fin 106 :=
  if i < 542 then projectionFrom533To542 i else projectionFrom542To551 i
/-- Classes 516–550. -/ def projectionFrom516To551 (i : Nat) : Fin 106 :=
  if i < 533 then projectionFrom516To533 i else projectionFrom533To551 i
/-- Classes 482–550. -/ def projectionFrom482To551 (i : Nat) : Fin 106 :=
  if i < 516 then projectionFrom482To516 i else projectionFrom516To551 i
/-- Classes 413–550. -/ def projectionFrom413To551 (i : Nat) : Fin 106 :=
  if i < 482 then projectionFrom413To482 i else projectionFrom482To551 i
/-- Classes 275–550. -/ def projectionFrom275To551 (i : Nat) : Fin 106 :=
  if i < 413 then projectionFrom275To413 i else projectionFrom413To551 i
/-- Classes 0–550. -/ def projectionFrom0To551 (i : Nat) : Fin 106 :=
  if i < 275 then projectionFrom0To275 i else projectionFrom275To551 i
/-- Map an indexed window to its live state. -/
def projection := projectionFrom0To551

/-- Paths 0–5. -/ def accessAtFrom0To6 (i : Nat) : List Bool :=
  ([[], [true], [true, false], [true, true], [true, false, false], [true, false, true]] : List
    (List Bool)).getD (i - 0) ([])
/-- Paths 6–12. -/ def accessAtFrom6To13 (i : Nat) : List Bool :=
  ([[true, true, false], [true, false, false, true], [true, false, true, true], [true, true,
    false, false], [true, true, false, true], [true, false, false, true, false], [true, false,
    false, true, true]] : List (List Bool)).getD (i - 6) ([])
/-- Paths 0–12. -/ def accessAtFrom0To13 (i : Nat) : List Bool :=
  if i < 6 then accessAtFrom0To6 i else accessAtFrom6To13 i
/-- Paths 13–18. -/ def accessAtFrom13To19 (i : Nat) : List Bool :=
  ([[true, false, true, true, false], [true, true, false, false, true], [true, true, false,
    true, false], [true, true, false, true, true], [true, false, false, true, false, false],
    [true, false, false, true, false, true]] : List (List Bool)).getD (i - 13) ([])
/-- Paths 19–25. -/ def accessAtFrom19To26 (i : Nat) : List Bool :=
  ([[true, false, false, true, true, false], [true, false, true, true, false, false], [true,
    false, true, true, false, true], [true, true, false, false, true, false], [true, true,
    false, true, false, false], [true, true, false, true, true, false], [true, false, false,
    true, false, false, true]] : List (List Bool)).getD (i - 19) ([])
/-- Paths 13–25. -/ def accessAtFrom13To26 (i : Nat) : List Bool :=
  if i < 19 then accessAtFrom13To19 i else accessAtFrom19To26 i
/-- Paths 0–25. -/ def accessAtFrom0To26 (i : Nat) : List Bool :=
  if i < 13 then accessAtFrom0To13 i else accessAtFrom13To26 i
/-- Paths 26–31. -/ def accessAtFrom26To32 (i : Nat) : List Bool :=
  ([[true, false, false, true, false, true, true], [true, false, false, true, true, false,
    true], [true, false, true, true, false, false, true], [true, false, true, true, false, true,
    false], [true, false, true, true, false, true, true], [true, true, false, false, true,
    false, false]] : List (List Bool)).getD (i - 26) ([])
/-- Paths 32–38. -/ def accessAtFrom32To39 (i : Nat) : List Bool :=
  ([[true, true, false, false, true, false, true], [true, true, false, true, false, false,
    true], [true, true, false, true, true, false, true], [true, false, false, true, false,
    false, true, false], [true, false, false, true, false, false, true, true], [true, false,
    false, true, false, true, true, false], [true, false, false, true, true, false, true,
    false]] : List (List Bool)).getD (i - 32) ([])
/-- Paths 26–38. -/ def accessAtFrom26To39 (i : Nat) : List Bool :=
  if i < 32 then accessAtFrom26To32 i else accessAtFrom32To39 i
/-- Paths 39–45. -/ def accessAtFrom39To46 (i : Nat) : List Bool :=
  ([[true, false, false, true, true, false, true, true], [true, false, true, true, false, false,
    true, false], [true, false, true, true, false, true, false, false], [true, false, true,
    true, false, true, true, false], [true, true, false, false, true, false, false, true],
    [true, true, false, false, true, false, true, false], [true, true, false, true, false,
    false, true, false]] : List (List Bool)).getD (i - 39) ([])
/-- Paths 46–52. -/ def accessAtFrom46To53 (i : Nat) : List Bool :=
  ([[true, true, false, true, false, false, true, true], [true, true, false, true, true, false,
    true, false], [true, true, false, true, true, false, true, true], [true, false, false, true,
    false, false, true, false, false], [true, false, false, true, false, false, true, false,
    true], [true, false, false, true, false, false, true, true, false], [true, false, false,
    true, false, true, true, false, false]] : List (List Bool)).getD (i - 46) ([])
/-- Paths 39–52. -/ def accessAtFrom39To53 (i : Nat) : List Bool :=
  if i < 46 then accessAtFrom39To46 i else accessAtFrom46To53 i
/-- Paths 26–52. -/ def accessAtFrom26To53 (i : Nat) : List Bool :=
  if i < 39 then accessAtFrom26To39 i else accessAtFrom39To53 i
/-- Paths 0–52. -/ def accessAtFrom0To53 (i : Nat) : List Bool :=
  if i < 26 then accessAtFrom0To26 i else accessAtFrom26To53 i
/-- Paths 53–58. -/ def accessAtFrom53To59 (i : Nat) : List Bool :=
  ([[true, false, false, true, false, true, true, false, true], [true, false, false, true, true,
    false, true, false, false], [true, false, false, true, true, false, true, true, false],
    [true, false, true, true, false, false, true, false, false], [true, false, true, true,
    false, false, true, false, true], [true, false, true, true, false, true, false, false,
    false]] : List (List Bool)).getD (i - 53) ([])
/-- Paths 59–65. -/ def accessAtFrom59To66 (i : Nat) : List Bool :=
  ([[true, false, true, true, false, true, false, false, true], [true, false, true, true, false,
    true, true, false, true], [true, true, false, false, true, false, false, true, false],
    [true, true, false, false, true, false, true, false, false], [true, true, false, true,
    false, false, true, false, false], [true, true, false, true, false, false, true, false,
    true], [true, true, false, true, false, false, true, true, false]] : List (List Bool)).getD
    (i - 59) ([])
/-- Paths 53–65. -/ def accessAtFrom53To66 (i : Nat) : List Bool :=
  if i < 59 then accessAtFrom53To59 i else accessAtFrom59To66 i
/-- Paths 66–71. -/ def accessAtFrom66To72 (i : Nat) : List Bool :=
  ([[true, true, false, true, true, false, true, false, false], [true, true, false, true, true,
    false, true, true, false], [true, false, false, true, false, false, true, false, false,
    false], [true, false, false, true, false, false, true, false, false, true], [true, false,
    false, true, false, false, true, false, true, false], [true, false, false, true, false,
    false, true, false, true, true]] : List (List Bool)).getD (i - 66) ([])
/-- Paths 72–78. -/ def accessAtFrom72To79 (i : Nat) : List Bool :=
  ([[true, false, false, true, false, false, true, true, false, false], [true, false, false,
    true, false, false, true, true, false, true], [true, false, false, true, false, true, true,
    false, false, false], [true, false, false, true, false, true, true, false, false, true],
    [true, false, false, true, false, true, true, false, true, false], [true, false, false,
    true, false, true, true, false, true, true], [true, false, false, true, true, false, true,
    false, false, true]] : List (List Bool)).getD (i - 72) ([])
/-- Paths 66–78. -/ def accessAtFrom66To79 (i : Nat) : List Bool :=
  if i < 72 then accessAtFrom66To72 i else accessAtFrom72To79 i
/-- Paths 53–78. -/ def accessAtFrom53To79 (i : Nat) : List Bool :=
  if i < 66 then accessAtFrom53To66 i else accessAtFrom66To79 i
/-- Paths 79–84. -/ def accessAtFrom79To85 (i : Nat) : List Bool :=
  ([[true, false, false, true, true, false, true, true, false, false], [true, false, false,
    true, true, false, true, true, false, true], [true, false, true, true, false, false, true,
    false, false, true], [true, false, true, true, false, false, true, false, true, false],
    [true, false, true, true, false, true, false, false, false, true], [true, false, true, true,
    false, true, false, false, true, true]] : List (List Bool)).getD (i - 79) ([])
/-- Paths 85–91. -/ def accessAtFrom85To92 (i : Nat) : List Bool :=
  ([[true, false, true, true, false, true, true, false, true, false], [true, false, true, true,
    false, true, true, false, true, true], [true, true, false, false, true, false, false, true,
    false, false], [true, true, false, false, true, false, false, true, false, true], [true,
    true, false, false, true, false, true, false, false, true], [true, true, false, true, false,
    false, true, false, false, false], [true, true, false, true, false, false, true, false,
    false, true]] : List (List Bool)).getD (i - 85) ([])
/-- Paths 79–91. -/ def accessAtFrom79To92 (i : Nat) : List Bool :=
  if i < 85 then accessAtFrom79To85 i else accessAtFrom85To92 i
/-- Paths 92–98. -/ def accessAtFrom92To99 (i : Nat) : List Bool :=
  ([[true, true, false, true, false, false, true, false, true, false], [true, true, false, true,
    false, false, true, false, true, true], [true, true, false, true, false, false, true, true,
    false, false], [true, true, false, true, false, false, true, true, false, true], [true,
    true, false, true, true, false, true, false, false, true], [true, true, false, true, true,
    false, true, true, false, false], [true, true, false, true, true, false, true, true, false,
    true]] : List (List Bool)).getD (i - 92) ([])
/-- Paths 99–105. -/ def accessAtFrom99To106 (i : Nat) : List Bool :=
  ([[true, true, false, false, true, false, false, true, false, true, false], [true, true,
    false, false, true, false, true, false, false, true, true], [true, true, false, true, false,
    false, true, false, false, true, true], [true, true, false, true, false, false, true, false,
    true, false, true], [true, true, false, true, false, false, true, false, true, true, false],
    [true, true, false, true, false, false, true, true, false, false, true], [true, true, false,
    true, false, false, true, true, false, true, true]] : List (List Bool)).getD (i - 99) ([])
/-- Paths 92–105. -/ def accessAtFrom92To106 (i : Nat) : List Bool :=
  if i < 99 then accessAtFrom92To99 i else accessAtFrom99To106 i
/-- Paths 79–105. -/ def accessAtFrom79To106 (i : Nat) : List Bool :=
  if i < 92 then accessAtFrom79To92 i else accessAtFrom92To106 i
/-- Paths 53–105. -/ def accessAtFrom53To106 (i : Nat) : List Bool :=
  if i < 79 then accessAtFrom53To79 i else accessAtFrom79To106 i
/-- Paths 0–105. -/ def accessAtFrom0To106 (i : Nat) : List Bool :=
  if i < 53 then accessAtFrom0To53 i else accessAtFrom53To106 i
/-- Choose an access word for an indexed live state. -/
def accessAt := accessAtFrom0To106

/-- The partial machine for this shift, with the start state, transitions and output table. -/
def machine : Machine 106 where
  start := 0
  step q b := if b then (rowAt q.val).2 else (rowAt q.val).1
  output q := outputAt q.val

/-- Window data for the consistency checks, including the map to the smaller machine. -/
def data : Windows 551 106 where
  machine := machine
  start := 0
  step q b := if b then (rawAt q.val).2 else (rawAt q.val).1
  word q := windowAt q.val
  first q := firstAt q.val
  project q := projection q.val
  depth := 10

/-- Reach a live state or reach the undefined state by reading three ones. -/
def access : Option (Fin 106) → List Bool
  | none => [true, true, true]
  | some q => accessAt q.val

/-- Distinguishing suffixes used to encode each state by its responses. -/
def tests : List (List Bool) :=
  [[true, false, false, true, false, false, false], [true, true], [], [true], [false, false,
    true], [false, true, false, false, false], [true, false, false, false], [false, false, true,
    false, false, false], [false, true, false, false, true, false, false, false], [false, false,
    false, true], [false, false], [false], [true, false, true], [true, false, false, false,
    true], [false, true, false, false, false, true], [false, true]]

/-- Recover a state from the code of its responses to the test suffixes. -/
def recover (tag : Nat) : Option (Fin 106) :=
  (([(2857981597, 0), (2857981665, 1), (2858047133, 2), (2690270768, 3), (2857981598, 4),
    (2857981667, 5), (2858112670, 6), (2857998049, 7), (2958738992, 8), (2857981599, 9),
    (2857998051, 10), (2858048157, 11), (2690271792, 12), (2925223582, 13), (3126449889, 14),
    (3126483613, 15), (2958740016, 16), (2857985694, 17), (2857989859, 18), (2858116766, 19),
    (2857989791, 20), (2858268387, 21), (2925158045, 22), (2925094558, 23), (2925227678, 24),
    (2841220577, 25), (2958738736, 26), (2841220579, 27), (3126449633, 28), (3126483869, 29),
    (2958739760, 30), (2857989790, 31), (2858252003, 32), (2841482721, 33), (2841490915, 34),
    (1785354901, 35), (1617578544, 36), (1853578902, 37), (2053790357, 38), (1886046768, 39),
    (1853513365, 40), (3998836378, 41), (1853582998, 42), (2857997793, 43), (2858047389, 44),
    (1768577941, 45), (1617578800, 46), (2053790613, 47), (1886046512, 48), (2862179934, 49),
    (2866378339, 50), (2862311006, 51), (2866378335, 52), (2862462563, 53), (2929288798, 54),
    (2929421918, 55), (2866378334, 56), (2862446179, 57), (2857981661, 58), (2841482657, 59),
    (2845685091, 60), (1786403477, 61), (3931723418, 62), (3935921754, 63), (1792636515, 64),
    (3936052826, 65), (4003030618, 66), (1857777238, 67), (2857981613, 68), (2841220561, 69),
    (2858047165, 70), (2958738704, 71), (2857981615, 72), (2841220563, 73), (2857981629, 74),
    (3126449617, 75), (3126483885, 76), (2958739728, 77), (2841482705, 78), (2857989807, 79),
    (2841490899, 80), (2857997777, 81), (2858047405, 82), (2857981681, 83), (1617578784, 84),
    (2053790629, 85), (1886046480, 86), (2866374238, 87), (2862184035, 88), (2857997985, 89),
    (2857981677, 90), (2841220497, 91), (2858047101, 92), (2962933008, 93), (2857981679, 94),
    (2841220499, 95), (2841482641, 96), (2866378351, 97), (2845685075, 98), (2858047149, 99),
    (2690271776, 100), (1617578528, 101), (2857981651, 102), (1853578918, 103), (3126449905,
    104), (1886046752, 105)] : List (Nat × Fin 106)).find? (fun p => p.1 == tag)).map Prod.snd

/-- The access word and the response decoder both return the intended state. -/
abbrev tailOK (q : Option (Fin 106)) :=
  run machine (some machine.start) (access q) = q ∧ recover (signature machine q tests) = q

/-- Test the raw window indexed by a natural number reduced modulo the window count. -/
abbrev rawTest (i : Nat) := RowOK data 274 (Fin.ofNat 551 i)
/-- Test the live state indexed by a natural number reduced modulo the live count. -/
abbrev tailTest (i : Nat) := tailOK (some (Fin.ofNat 106 i))

end Tribonacci.Shift274
