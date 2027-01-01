/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.TribonacciWindows.WindowRows

/-!
# Window and state data for shift 149

The finite certificate uses shared factors and a tree of table lookups.
Its correctness is checked in the row and state intervals.
-/

@[expose] public section
namespace Tribonacci.Shift149
open Letter

/-- Word of length 9. -/ def factor0 : List Letter := [a, b, a, c, a, b, a, a, b]
/-- Word of length 9. -/ def factor1 : List Letter := [a, c, a, b, a, b, a, c, a]
/-- Word of length 18. -/ def factor2 : List Letter := factor0 ++ factor1
/-- Word of length 9. -/ def factor3 : List Letter := [b, a, a, b, a, c, a, b, a]
/-- Word of length 10. -/ def factor4 : List Letter := [c, a, b, a, a, b, a, c, a, b]
/-- Word of length 19. -/ def factor5 : List Letter := factor3 ++ factor4
/-- Word of length 37. -/ def factor6 : List Letter := factor2 ++ factor5
/-- Word of length 10. -/ def factor7 : List Letter := [a, c, a, b, a, a, b, a, c, a]
/-- Word of length 19. -/ def factor8 : List Letter := factor0 ++ factor7
/-- Word of length 9. -/ def factor9 : List Letter := [b, a, b, a, c, a, b, a, a]
/-- Word of length 10. -/ def factor10 : List Letter := [b, a, c, a, b, a, c, a, b, a]
/-- Word of length 19. -/ def factor11 : List Letter := factor9 ++ factor10
/-- Word of length 38. -/ def factor12 : List Letter := factor8 ++ factor11
/-- Word of length 75. -/ def factor13 : List Letter := factor6 ++ factor12
/-- Word of length 9. -/ def factor14 : List Letter := [a, b, a, c, a, b, a, b, a]
/-- Word of length 9. -/ def factor15 : List Letter := [c, a, b, a, a, b, a, c, a]
/-- Word of length 18. -/ def factor16 : List Letter := factor14 ++ factor15
/-- Word of length 37. -/ def factor17 : List Letter := factor16 ++ factor11
/-- Word of length 19. -/ def factor18 : List Letter := factor14 ++ factor4
/-- Word of length 9. -/ def factor19 : List Letter := [a, a, b, a, c, a, b, a, b]
/-- Word of length 19. -/ def factor20 : List Letter := factor19 ++ factor7
/-- Word of length 38. -/ def factor21 : List Letter := factor18 ++ factor20
/-- Word of length 75. -/ def factor22 : List Letter := factor17 ++ factor21
/-- Word of length 150. -/ def factor23 : List Letter := factor13 ++ factor22
/-- Word of length 9. -/ def factor24 : List Letter := [b, a, c, a, b, a, a, b, a]
/-- Word of length 9. -/ def factor25 : List Letter := [c, a, b, a, b, a, c, a, b]
/-- Word of length 18. -/ def factor26 : List Letter := factor24 ++ factor25
/-- Word of length 9. -/ def factor27 : List Letter := [a, a, b, a, c, a, b, a, c]
/-- Word of length 10. -/ def factor28 : List Letter := [a, b, a, a, b, a, c, a, b, a]
/-- Word of length 19. -/ def factor29 : List Letter := factor27 ++ factor28
/-- Word of length 37. -/ def factor30 : List Letter := factor26 ++ factor29
/-- Word of length 19. -/ def factor31 : List Letter := factor24 ++ factor4
/-- Word of length 10. -/ def factor32 : List Letter := [a, c, a, b, a, c, a, b, a, a]
/-- Word of length 19. -/ def factor33 : List Letter := factor0 ++ factor32
/-- Word of length 38. -/ def factor34 : List Letter := factor31 ++ factor33
/-- Word of length 75. -/ def factor35 : List Letter := factor30 ++ factor34
/-- Word of length 9. -/ def factor36 : List Letter := [b, a, c, a, b, a, b, a, c]
/-- Word of length 9. -/ def factor37 : List Letter := [a, b, a, a, b, a, c, a, b]
/-- Word of length 18. -/ def factor38 : List Letter := factor36 ++ factor37
/-- Word of length 37. -/ def factor39 : List Letter := factor38 ++ factor33
/-- Word of length 19. -/ def factor40 : List Letter := factor36 ++ factor28
/-- Word of length 38. -/ def factor41 : List Letter := factor40 ++ factor18
/-- Word of length 75. -/ def factor42 : List Letter := factor39 ++ factor41
/-- Word of length 150. -/ def factor43 : List Letter := factor35 ++ factor42
/-- Word of length 9. -/ def factor44 : List Letter := [a, c, a, b, a, a, b, a, c]
/-- Word of length 9. -/ def factor45 : List Letter := [a, b, a, b, a, c, a, b, a]
/-- Word of length 18. -/ def factor46 : List Letter := factor44 ++ factor45
/-- Word of length 9. -/ def factor47 : List Letter := [a, b, a, c, a, b, a, c, a]
/-- Word of length 10. -/ def factor48 : List Letter := [b, a, a, b, a, c, a, b, a, b]
/-- Word of length 19. -/ def factor49 : List Letter := factor47 ++ factor48
/-- Word of length 37. -/ def factor50 : List Letter := factor46 ++ factor49
/-- Word of length 19. -/ def factor51 : List Letter := factor44 ++ factor28
/-- Word of length 10. -/ def factor52 : List Letter := [c, a, b, a, c, a, b, a, a, b]
/-- Word of length 19. -/ def factor53 : List Letter := factor24 ++ factor52
/-- Word of length 38. -/ def factor54 : List Letter := factor51 ++ factor53
/-- Word of length 75. -/ def factor55 : List Letter := factor50 ++ factor54
/-- Word of length 18. -/ def factor56 : List Letter := factor1 ++ factor3
/-- Word of length 37. -/ def factor57 : List Letter := factor56 ++ factor53
/-- Word of length 10. -/ def factor58 : List Letter := [b, a, a, b, a, c, a, b, a, a]
/-- Word of length 19. -/ def factor59 : List Letter := factor1 ++ factor58
/-- Word of length 38. -/ def factor60 : List Letter := factor59 ++ factor40
/-- Word of length 75. -/ def factor61 : List Letter := factor57 ++ factor60
/-- Word of length 150. -/ def factor62 : List Letter := factor55 ++ factor61
/-- Word of length 18. -/ def factor63 : List Letter := factor15 ++ factor9
/-- Word of length 9. -/ def factor64 : List Letter := [b, a, c, a, b, a, c, a, b]
/-- Word of length 10. -/ def factor65 : List Letter := [a, a, b, a, c, a, b, a, b, a]
/-- Word of length 19. -/ def factor66 : List Letter := factor64 ++ factor65
/-- Word of length 37. -/ def factor67 : List Letter := factor63 ++ factor66
/-- Word of length 19. -/ def factor68 : List Letter := factor15 ++ factor48
/-- Word of length 10. -/ def factor69 : List Letter := [a, b, a, c, a, b, a, a, b, a]
/-- Word of length 19. -/ def factor70 : List Letter := factor44 ++ factor69
/-- Word of length 38. -/ def factor71 : List Letter := factor68 ++ factor70
/-- Word of length 75. -/ def factor72 : List Letter := factor67 ++ factor71
/-- Word of length 18. -/ def factor73 : List Letter := factor25 ++ factor19
/-- Word of length 37. -/ def factor74 : List Letter := factor73 ++ factor70
/-- Word of length 10. -/ def factor75 : List Letter := [a, a, b, a, c, a, b, a, a, b]
/-- Word of length 19. -/ def factor76 : List Letter := factor25 ++ factor75
/-- Word of length 10. -/ def factor77 : List Letter := [b, a, a, b, a, c, a, b, a, c]
/-- Word of length 19. -/ def factor78 : List Letter := factor1 ++ factor77
/-- Word of length 38. -/ def factor79 : List Letter := factor76 ++ factor78
/-- Word of length 75. -/ def factor80 : List Letter := factor74 ++ factor79
/-- Word of length 150. -/ def factor81 : List Letter := factor72 ++ factor80
/-- Word of length 18. -/ def factor82 : List Letter := factor37 ++ factor0
/-- Word of length 9. -/ def factor83 : List Letter := [a, c, a, b, a, c, a, b, a]
/-- Word of length 10. -/ def factor84 : List Letter := [a, b, a, c, a, b, a, b, a, c]
/-- Word of length 19. -/ def factor85 : List Letter := factor83 ++ factor84
/-- Word of length 37. -/ def factor86 : List Letter := factor82 ++ factor85
/-- Word of length 19. -/ def factor87 : List Letter := factor37 ++ factor65
/-- Word of length 10. -/ def factor88 : List Letter := [b, a, c, a, b, a, a, b, a, c]
/-- Word of length 19. -/ def factor89 : List Letter := factor15 ++ factor88
/-- Word of length 38. -/ def factor90 : List Letter := factor87 ++ factor89
/-- Word of length 75. -/ def factor91 : List Letter := factor86 ++ factor90
/-- Word of length 18. -/ def factor92 : List Letter := factor45 ++ factor14
/-- Word of length 37. -/ def factor93 : List Letter := factor92 ++ factor89
/-- Word of length 19. -/ def factor94 : List Letter := factor45 ++ factor69
/-- Word of length 10. -/ def factor95 : List Letter := [a, a, b, a, c, a, b, a, c, a]
/-- Word of length 19. -/ def factor96 : List Letter := factor25 ++ factor95
/-- Word of length 38. -/ def factor97 : List Letter := factor94 ++ factor96
/-- Word of length 75. -/ def factor98 : List Letter := factor93 ++ factor97
/-- Word of length 150. -/ def factor99 : List Letter := factor91 ++ factor98
/-- Word of length 18. -/ def factor100 : List Letter := factor3 ++ factor24
/-- Word of length 9. -/ def factor101 : List Letter := [c, a, b, a, c, a, b, a, a]
/-- Word of length 10. -/ def factor102 : List Letter := [b, a, c, a, b, a, b, a, c, a]
/-- Word of length 19. -/ def factor103 : List Letter := factor101 ++ factor102
/-- Word of length 37. -/ def factor104 : List Letter := factor100 ++ factor103
/-- Word of length 19. -/ def factor105 : List Letter := factor3 ++ factor84
/-- Word of length 19. -/ def factor106 : List Letter := factor37 ++ factor7
/-- Word of length 38. -/ def factor107 : List Letter := factor105 ++ factor106
/-- Word of length 75. -/ def factor108 : List Letter := factor104 ++ factor107
/-- Word of length 18. -/ def factor109 : List Letter := factor9 ++ factor36
/-- Word of length 37. -/ def factor110 : List Letter := factor109 ++ factor106
/-- Word of length 19. -/ def factor111 : List Letter := factor9 ++ factor88
/-- Word of length 10. -/ def factor112 : List Letter := [a, b, a, c, a, b, a, c, a, b]
/-- Word of length 19. -/ def factor113 : List Letter := factor45 ++ factor112
/-- Word of length 38. -/ def factor114 : List Letter := factor111 ++ factor113
/-- Word of length 75. -/ def factor115 : List Letter := factor110 ++ factor114
/-- Word of length 150. -/ def factor116 : List Letter := factor108 ++ factor115
/-- Word of length 18. -/ def factor117 : List Letter := factor19 ++ factor44
/-- Word of length 10. -/ def factor118 : List Letter := [a, c, a, b, a, b, a, c, a, b]
/-- Word of length 19. -/ def factor119 : List Letter := factor0 ++ factor118
/-- Word of length 37. -/ def factor120 : List Letter := factor117 ++ factor119
/-- Word of length 9. -/ def factor121 : List Letter := [a, a, b, a, c, a, b, a, a]
/-- Word of length 19. -/ def factor122 : List Letter := factor121 ++ factor102
/-- Word of length 38. -/ def factor123 : List Letter := factor122 ++ factor5
/-- Word of length 75. -/ def factor124 : List Letter := factor120 ++ factor123
/-- Word of length 150. -/ def factor125 : List Letter := factor124 ++ factor13
/-- Word of length 10. -/ def factor126 : List Letter := [c, a, b, a, b, a, c, a, b, a]
/-- Word of length 19. -/ def factor127 : List Letter := factor24 ++ factor126
/-- Word of length 37. -/ def factor128 : List Letter := factor16 ++ factor127
/-- Word of length 38. -/ def factor129 : List Letter := factor119 ++ factor29
/-- Word of length 75. -/ def factor130 : List Letter := factor128 ++ factor129
/-- Word of length 150. -/ def factor131 : List Letter := factor130 ++ factor35
/-- Word of length 10. -/ def factor132 : List Letter := [a, b, a, b, a, c, a, b, a, a]
/-- Word of length 19. -/ def factor133 : List Letter := factor44 ++ factor132
/-- Word of length 37. -/ def factor134 : List Letter := factor38 ++ factor133
/-- Word of length 38. -/ def factor135 : List Letter := factor127 ++ factor49
/-- Word of length 75. -/ def factor136 : List Letter := factor134 ++ factor135
/-- Word of length 150. -/ def factor137 : List Letter := factor136 ++ factor55
/-- Word of length 10. -/ def factor138 : List Letter := [b, a, b, a, c, a, b, a, a, b]
/-- Word of length 19. -/ def factor139 : List Letter := factor15 ++ factor138
/-- Word of length 37. -/ def factor140 : List Letter := factor56 ++ factor139
/-- Word of length 38. -/ def factor141 : List Letter := factor133 ++ factor66
/-- Word of length 75. -/ def factor142 : List Letter := factor140 ++ factor141
/-- Word of length 150. -/ def factor143 : List Letter := factor142 ++ factor72
/-- Word of length 18. -/ def factor144 : List Letter := factor25 ++ factor27
/-- Word of length 19. -/ def factor145 : List Letter := factor37 ++ factor69
/-- Word of length 37. -/ def factor146 : List Letter := factor144 ++ factor145
/-- Word of length 38. -/ def factor147 : List Letter := factor139 ++ factor85
/-- Word of length 75. -/ def factor148 : List Letter := factor146 ++ factor147
/-- Word of length 150. -/ def factor149 : List Letter := factor148 ++ factor91
/-- Word of length 18. -/ def factor150 : List Letter := factor45 ++ factor47
/-- Word of length 19. -/ def factor151 : List Letter := factor3 ++ factor88
/-- Word of length 37. -/ def factor152 : List Letter := factor150 ++ factor151
/-- Word of length 38. -/ def factor153 : List Letter := factor145 ++ factor103
/-- Word of length 75. -/ def factor154 : List Letter := factor152 ++ factor153
/-- Word of length 150. -/ def factor155 : List Letter := factor154 ++ factor108
/-- Word of length 18. -/ def factor156 : List Letter := factor9 ++ factor64
/-- Word of length 37. -/ def factor157 : List Letter := factor156 ++ factor20
/-- Word of length 38. -/ def factor158 : List Letter := factor151 ++ factor119
/-- Word of length 75. -/ def factor159 : List Letter := factor157 ++ factor158
/-- Word of length 150. -/ def factor160 : List Letter := factor159 ++ factor124
/-- Word of length 18. -/ def factor161 : List Letter := factor0 ++ factor83
/-- Word of length 37. -/ def factor162 : List Letter := factor161 ++ factor18
/-- Word of length 38. -/ def factor163 : List Letter := factor20 ++ factor127
/-- Word of length 75. -/ def factor164 : List Letter := factor162 ++ factor163
/-- Word of length 150. -/ def factor165 : List Letter := factor164 ++ factor130
/-- Word of length 18. -/ def factor166 : List Letter := factor24 ++ factor101
/-- Word of length 37. -/ def factor167 : List Letter := factor166 ++ factor40
/-- Word of length 38. -/ def factor168 : List Letter := factor18 ++ factor133
/-- Word of length 75. -/ def factor169 : List Letter := factor167 ++ factor168
/-- Word of length 150. -/ def factor170 : List Letter := factor169 ++ factor136
/-- Word of length 18. -/ def factor171 : List Letter := factor44 ++ factor0
/-- Word of length 37. -/ def factor172 : List Letter := factor171 ++ factor59
/-- Word of length 38. -/ def factor173 : List Letter := factor40 ++ factor139
/-- Word of length 75. -/ def factor174 : List Letter := factor172 ++ factor173
/-- Word of length 150. -/ def factor175 : List Letter := factor174 ++ factor142
/-- Word of length 18. -/ def factor176 : List Letter := factor15 ++ factor24
/-- Word of length 37. -/ def factor177 : List Letter := factor176 ++ factor76
/-- Word of length 38. -/ def factor178 : List Letter := factor78 ++ factor145
/-- Word of length 75. -/ def factor179 : List Letter := factor177 ++ factor178
/-- Word of length 150. -/ def factor180 : List Letter := factor179 ++ factor148
/-- Word of length 18. -/ def factor181 : List Letter := factor37 ++ factor44
/-- Word of length 37. -/ def factor182 : List Letter := factor181 ++ factor94
/-- Word of length 38. -/ def factor183 : List Letter := factor96 ++ factor151
/-- Word of length 75. -/ def factor184 : List Letter := factor182 ++ factor183
/-- Word of length 150. -/ def factor185 : List Letter := factor184 ++ factor154
/-- Word of length 18. -/ def factor186 : List Letter := factor3 ++ factor15
/-- Word of length 37. -/ def factor187 : List Letter := factor186 ++ factor111
/-- Word of length 38. -/ def factor188 : List Letter := factor113 ++ factor20
/-- Word of length 75. -/ def factor189 : List Letter := factor187 ++ factor188
/-- Word of length 150. -/ def factor190 : List Letter := factor189 ++ factor159
/-- Word of length 18. -/ def factor191 : List Letter := factor27 ++ factor37
/-- Word of length 37. -/ def factor192 : List Letter := factor191 ++ factor8
/-- Word of length 38. -/ def factor193 : List Letter := factor11 ++ factor18
/-- Word of length 75. -/ def factor194 : List Letter := factor192 ++ factor193
/-- Word of length 150. -/ def factor195 : List Letter := factor194 ++ factor164
/-- Word of length 18. -/ def factor196 : List Letter := factor47 ++ factor3
/-- Word of length 37. -/ def factor197 : List Letter := factor196 ++ factor31
/-- Word of length 38. -/ def factor198 : List Letter := factor33 ++ factor40
/-- Word of length 75. -/ def factor199 : List Letter := factor197 ++ factor198
/-- Word of length 150. -/ def factor200 : List Letter := factor199 ++ factor169
/-- Word of length 18. -/ def factor201 : List Letter := factor64 ++ factor19
/-- Word of length 37. -/ def factor202 : List Letter := factor201 ++ factor51
/-- Word of length 19. -/ def factor203 : List Letter := factor1 ++ factor48
/-- Word of length 38. -/ def factor204 : List Letter := factor53 ++ factor203
/-- Word of length 75. -/ def factor205 : List Letter := factor202 ++ factor204
/-- Word of length 150. -/ def factor206 : List Letter := factor205 ++ factor174
/-- Word of length 18. -/ def factor207 : List Letter := factor83 ++ factor14
/-- Word of length 37. -/ def factor208 : List Letter := factor207 ++ factor68
/-- Word of length 19. -/ def factor209 : List Letter := factor25 ++ factor65
/-- Word of length 38. -/ def factor210 : List Letter := factor70 ++ factor209
/-- Word of length 75. -/ def factor211 : List Letter := factor208 ++ factor210
/-- Word of length 150. -/ def factor212 : List Letter := factor211 ++ factor179
/-- Word of length 18. -/ def factor213 : List Letter := factor101 ++ factor36
/-- Word of length 37. -/ def factor214 : List Letter := factor213 ++ factor87
/-- Word of length 19. -/ def factor215 : List Letter := factor45 ++ factor84
/-- Word of length 38. -/ def factor216 : List Letter := factor89 ++ factor215
/-- Word of length 75. -/ def factor217 : List Letter := factor214 ++ factor216
/-- Word of length 150. -/ def factor218 : List Letter := factor217 ++ factor184
/-- Word of length 37. -/ def factor219 : List Letter := factor2 ++ factor105
/-- Word of length 19. -/ def factor220 : List Letter := factor9 ++ factor102
/-- Word of length 38. -/ def factor221 : List Letter := factor106 ++ factor220
/-- Word of length 75. -/ def factor222 : List Letter := factor219 ++ factor221
/-- Word of length 150. -/ def factor223 : List Letter := factor222 ++ factor189
/-- Word of length 37. -/ def factor224 : List Letter := factor26 ++ factor122
/-- Word of length 38. -/ def factor225 : List Letter := factor5 ++ factor119
/-- Word of length 75. -/ def factor226 : List Letter := factor224 ++ factor225
/-- Word of length 150. -/ def factor227 : List Letter := factor226 ++ factor194
/-- Word of length 37. -/ def factor228 : List Letter := factor46 ++ factor119
/-- Word of length 38. -/ def factor229 : List Letter := factor29 ++ factor127
/-- Word of length 75. -/ def factor230 : List Letter := factor228 ++ factor229
/-- Word of length 150. -/ def factor231 : List Letter := factor230 ++ factor199
/-- Word of length 37. -/ def factor232 : List Letter := factor63 ++ factor127
/-- Word of length 38. -/ def factor233 : List Letter := factor49 ++ factor133
/-- Word of length 75. -/ def factor234 : List Letter := factor232 ++ factor233
/-- Word of length 38. -/ def factor235 : List Letter := factor53 ++ factor78
/-- Word of length 75. -/ def factor236 : List Letter := factor202 ++ factor235
/-- Word of length 150. -/ def factor237 : List Letter := factor234 ++ factor236
/-- Word of length 37. -/ def factor238 : List Letter := factor82 ++ factor133
/-- Word of length 38. -/ def factor239 : List Letter := factor66 ++ factor139
/-- Word of length 75. -/ def factor240 : List Letter := factor238 ++ factor239
/-- Word of length 38. -/ def factor241 : List Letter := factor70 ++ factor96
/-- Word of length 75. -/ def factor242 : List Letter := factor208 ++ factor241
/-- Word of length 150. -/ def factor243 : List Letter := factor240 ++ factor242
/-- Word of length 37. -/ def factor244 : List Letter := factor100 ++ factor139
/-- Word of length 38. -/ def factor245 : List Letter := factor85 ++ factor145
/-- Word of length 75. -/ def factor246 : List Letter := factor244 ++ factor245
/-- Word of length 38. -/ def factor247 : List Letter := factor89 ++ factor113
/-- Word of length 75. -/ def factor248 : List Letter := factor214 ++ factor247
/-- Word of length 150. -/ def factor249 : List Letter := factor246 ++ factor248
/-- Word of length 37. -/ def factor250 : List Letter := factor117 ++ factor145
/-- Word of length 38. -/ def factor251 : List Letter := factor103 ++ factor151
/-- Word of length 75. -/ def factor252 : List Letter := factor250 ++ factor251
/-- Word of length 38. -/ def factor253 : List Letter := factor106 ++ factor11
/-- Word of length 75. -/ def factor254 : List Letter := factor219 ++ factor253
/-- Word of length 150. -/ def factor255 : List Letter := factor252 ++ factor254
/-- Word of length 37. -/ def factor256 : List Letter := factor16 ++ factor151
/-- Word of length 38. -/ def factor257 : List Letter := factor119 ++ factor20
/-- Word of length 75. -/ def factor258 : List Letter := factor256 ++ factor257
/-- Word of length 38. -/ def factor259 : List Letter := factor5 ++ factor33
/-- Word of length 75. -/ def factor260 : List Letter := factor224 ++ factor259
/-- Word of length 150. -/ def factor261 : List Letter := factor258 ++ factor260
/-- Word of length 37. -/ def factor262 : List Letter := factor38 ++ factor20
/-- Word of length 38. -/ def factor263 : List Letter := factor127 ++ factor18
/-- Word of length 75. -/ def factor264 : List Letter := factor262 ++ factor263
/-- Word of length 38. -/ def factor265 : List Letter := factor29 ++ factor53
/-- Word of length 75. -/ def factor266 : List Letter := factor228 ++ factor265
/-- Word of length 150. -/ def factor267 : List Letter := factor264 ++ factor266
/-- Word of length 37. -/ def factor268 : List Letter := factor56 ++ factor18
/-- Word of length 38. -/ def factor269 : List Letter := factor133 ++ factor40
/-- Word of length 75. -/ def factor270 : List Letter := factor268 ++ factor269
/-- Word of length 38. -/ def factor271 : List Letter := factor49 ++ factor70
/-- Word of length 75. -/ def factor272 : List Letter := factor232 ++ factor271
/-- Word of length 150. -/ def factor273 : List Letter := factor270 ++ factor272
/-- Word of length 18. -/ def factor274 : List Letter := factor25 ++ factor121
/-- Word of length 37. -/ def factor275 : List Letter := factor274 ++ factor40
/-- Word of length 38. -/ def factor276 : List Letter := factor139 ++ factor78
/-- Word of length 75. -/ def factor277 : List Letter := factor275 ++ factor276
/-- Word of length 38. -/ def factor278 : List Letter := factor66 ++ factor89
/-- Word of length 75. -/ def factor279 : List Letter := factor238 ++ factor278
/-- Word of length 150. -/ def factor280 : List Letter := factor277 ++ factor279
/-- Word of length 18. -/ def factor281 : List Letter := factor45 ++ factor0
/-- Word of length 37. -/ def factor282 : List Letter := factor281 ++ factor78
/-- Word of length 38. -/ def factor283 : List Letter := factor145 ++ factor96
/-- Word of length 75. -/ def factor284 : List Letter := factor282 ++ factor283
/-- Word of length 38. -/ def factor285 : List Letter := factor85 ++ factor106
/-- Word of length 75. -/ def factor286 : List Letter := factor244 ++ factor285
/-- Word of length 150. -/ def factor287 : List Letter := factor284 ++ factor286
/-- Word of length 18. -/ def factor288 : List Letter := factor9 ++ factor24
/-- Word of length 37. -/ def factor289 : List Letter := factor288 ++ factor96
/-- Word of length 38. -/ def factor290 : List Letter := factor151 ++ factor113
/-- Word of length 75. -/ def factor291 : List Letter := factor289 ++ factor290
/-- Word of length 38. -/ def factor292 : List Letter := factor103 ++ factor5
/-- Word of length 75. -/ def factor293 : List Letter := factor250 ++ factor292
/-- Word of length 150. -/ def factor294 : List Letter := factor291 ++ factor293
/-- Word of length 18. -/ def factor295 : List Letter := factor0 ++ factor44
/-- Word of length 37. -/ def factor296 : List Letter := factor295 ++ factor113
/-- Word of length 38. -/ def factor297 : List Letter := factor20 ++ factor11
/-- Word of length 75. -/ def factor298 : List Letter := factor296 ++ factor297
/-- Word of length 75. -/ def factor299 : List Letter := factor256 ++ factor129
/-- Word of length 150. -/ def factor300 : List Letter := factor298 ++ factor299
/-- Word of length 18. -/ def factor301 : List Letter := factor24 ++ factor15
/-- Word of length 37. -/ def factor302 : List Letter := factor301 ++ factor11
/-- Word of length 38. -/ def factor303 : List Letter := factor18 ++ factor33
/-- Word of length 75. -/ def factor304 : List Letter := factor302 ++ factor303
/-- Word of length 75. -/ def factor305 : List Letter := factor262 ++ factor135
/-- Word of length 150. -/ def factor306 : List Letter := factor304 ++ factor305
/-- Word of length 18. -/ def factor307 : List Letter := factor44 ++ factor37
/-- Word of length 37. -/ def factor308 : List Letter := factor307 ++ factor33
/-- Word of length 38. -/ def factor309 : List Letter := factor40 ++ factor53
/-- Word of length 75. -/ def factor310 : List Letter := factor308 ++ factor309
/-- Word of length 75. -/ def factor311 : List Letter := factor268 ++ factor141
/-- Word of length 150. -/ def factor312 : List Letter := factor310 ++ factor311
/-- Word of length 18. -/ def factor313 : List Letter := factor15 ++ factor3
/-- Word of length 37. -/ def factor314 : List Letter := factor313 ++ factor53
/-- Word of length 38. -/ def factor315 : List Letter := factor203 ++ factor70
/-- Word of length 75. -/ def factor316 : List Letter := factor314 ++ factor315
/-- Word of length 75. -/ def factor317 : List Letter := factor275 ++ factor147
/-- Word of length 150. -/ def factor318 : List Letter := factor316 ++ factor317
/-- Word of length 18. -/ def factor319 : List Letter := factor37 ++ factor19
/-- Word of length 37. -/ def factor320 : List Letter := factor319 ++ factor70
/-- Word of length 38. -/ def factor321 : List Letter := factor209 ++ factor89
/-- Word of length 75. -/ def factor322 : List Letter := factor320 ++ factor321
/-- Word of length 75. -/ def factor323 : List Letter := factor282 ++ factor153
/-- Word of length 150. -/ def factor324 : List Letter := factor322 ++ factor323
/-- Word of length 18. -/ def factor325 : List Letter := factor3 ++ factor14
/-- Word of length 37. -/ def factor326 : List Letter := factor325 ++ factor89
/-- Word of length 38. -/ def factor327 : List Letter := factor215 ++ factor106
/-- Word of length 75. -/ def factor328 : List Letter := factor326 ++ factor327
/-- Word of length 75. -/ def factor329 : List Letter := factor289 ++ factor158
/-- Word of length 150. -/ def factor330 : List Letter := factor328 ++ factor329
/-- Word of length 18. -/ def factor331 : List Letter := factor121 ++ factor36
/-- Word of length 37. -/ def factor332 : List Letter := factor331 ++ factor106
/-- Word of length 38. -/ def factor333 : List Letter := factor220 ++ factor5
/-- Word of length 75. -/ def factor334 : List Letter := factor332 ++ factor333
/-- Word of length 75. -/ def factor335 : List Letter := factor296 ++ factor163
/-- Word of length 150. -/ def factor336 : List Letter := factor334 ++ factor335
/-- Word of length 75. -/ def factor337 : List Letter := factor6 ++ factor129
/-- Word of length 75. -/ def factor338 : List Letter := factor302 ++ factor168
/-- Word of length 150. -/ def factor339 : List Letter := factor337 ++ factor338
/-- Word of length 75. -/ def factor340 : List Letter := factor30 ++ factor135
/-- Word of length 75. -/ def factor341 : List Letter := factor308 ++ factor173
/-- Word of length 150. -/ def factor342 : List Letter := factor340 ++ factor341
/-- Word of length 75. -/ def factor343 : List Letter := factor50 ++ factor141
/-- Word of length 75. -/ def factor344 : List Letter := factor314 ++ factor178
/-- Word of length 150. -/ def factor345 : List Letter := factor343 ++ factor344
/-- Word of length 75. -/ def factor346 : List Letter := factor67 ++ factor147
/-- Word of length 75. -/ def factor347 : List Letter := factor320 ++ factor183
/-- Word of length 150. -/ def factor348 : List Letter := factor346 ++ factor347
/-- Word of length 75. -/ def factor349 : List Letter := factor86 ++ factor153
/-- Word of length 75. -/ def factor350 : List Letter := factor326 ++ factor188
/-- Word of length 150. -/ def factor351 : List Letter := factor349 ++ factor350
/-- Word of length 75. -/ def factor352 : List Letter := factor104 ++ factor158
/-- Word of length 75. -/ def factor353 : List Letter := factor332 ++ factor193
/-- Word of length 150. -/ def factor354 : List Letter := factor352 ++ factor353
/-- Word of length 75. -/ def factor355 : List Letter := factor120 ++ factor163
/-- Word of length 75. -/ def factor356 : List Letter := factor6 ++ factor198
/-- Word of length 150. -/ def factor357 : List Letter := factor355 ++ factor356
/-- Word of length 75. -/ def factor358 : List Letter := factor128 ++ factor168
/-- Word of length 38. -/ def factor359 : List Letter := factor53 ++ factor59
/-- Word of length 75. -/ def factor360 : List Letter := factor30 ++ factor359
/-- Word of length 150. -/ def factor361 : List Letter := factor358 ++ factor360
/-- Word of length 75. -/ def factor362 : List Letter := factor134 ++ factor173
/-- Word of length 38. -/ def factor363 : List Letter := factor70 ++ factor76
/-- Word of length 75. -/ def factor364 : List Letter := factor50 ++ factor363
/-- Word of length 150. -/ def factor365 : List Letter := factor362 ++ factor364
/-- Word of length 75. -/ def factor366 : List Letter := factor140 ++ factor178
/-- Word of length 38. -/ def factor367 : List Letter := factor89 ++ factor94
/-- Word of length 75. -/ def factor368 : List Letter := factor67 ++ factor367
/-- Word of length 150. -/ def factor369 : List Letter := factor366 ++ factor368
/-- Word of length 75. -/ def factor370 : List Letter := factor146 ++ factor183
/-- Word of length 38. -/ def factor371 : List Letter := factor106 ++ factor111
/-- Word of length 75. -/ def factor372 : List Letter := factor86 ++ factor371
/-- Word of length 150. -/ def factor373 : List Letter := factor370 ++ factor372
/-- Word of length 75. -/ def factor374 : List Letter := factor152 ++ factor188
/-- Word of length 38. -/ def factor375 : List Letter := factor5 ++ factor8
/-- Word of length 75. -/ def factor376 : List Letter := factor104 ++ factor375
/-- Word of length 150. -/ def factor377 : List Letter := factor374 ++ factor376
/-- Word of length 75. -/ def factor378 : List Letter := factor157 ++ factor193
/-- Word of length 38. -/ def factor379 : List Letter := factor29 ++ factor31
/-- Word of length 75. -/ def factor380 : List Letter := factor120 ++ factor379
/-- Word of length 150. -/ def factor381 : List Letter := factor378 ++ factor380
/-- Word of length 75. -/ def factor382 : List Letter := factor162 ++ factor198
/-- Word of length 38. -/ def factor383 : List Letter := factor49 ++ factor51
/-- Word of length 75. -/ def factor384 : List Letter := factor128 ++ factor383
/-- Word of length 150. -/ def factor385 : List Letter := factor382 ++ factor384
/-- Word of length 75. -/ def factor386 : List Letter := factor167 ++ factor359
/-- Word of length 38. -/ def factor387 : List Letter := factor66 ++ factor68
/-- Word of length 75. -/ def factor388 : List Letter := factor134 ++ factor387
/-- Word of length 150. -/ def factor389 : List Letter := factor386 ++ factor388
/-- Word of length 37. -/ def factor390 : List Letter := factor171 ++ factor203
/-- Word of length 75. -/ def factor391 : List Letter := factor390 ++ factor363
/-- Word of length 38. -/ def factor392 : List Letter := factor85 ++ factor87
/-- Word of length 75. -/ def factor393 : List Letter := factor140 ++ factor392
/-- Word of length 150. -/ def factor394 : List Letter := factor391 ++ factor393
/-- Word of length 37. -/ def factor395 : List Letter := factor176 ++ factor209
/-- Word of length 75. -/ def factor396 : List Letter := factor395 ++ factor367
/-- Word of length 38. -/ def factor397 : List Letter := factor103 ++ factor105
/-- Word of length 75. -/ def factor398 : List Letter := factor146 ++ factor397
/-- Word of length 150. -/ def factor399 : List Letter := factor396 ++ factor398
/-- Word of length 37. -/ def factor400 : List Letter := factor181 ++ factor215
/-- Word of length 75. -/ def factor401 : List Letter := factor400 ++ factor371
/-- Word of length 38. -/ def factor402 : List Letter := factor119 ++ factor122
/-- Word of length 75. -/ def factor403 : List Letter := factor152 ++ factor402
/-- Word of length 150. -/ def factor404 : List Letter := factor401 ++ factor403
/-- Word of length 37. -/ def factor405 : List Letter := factor186 ++ factor220
/-- Word of length 75. -/ def factor406 : List Letter := factor405 ++ factor375
/-- Word of length 38. -/ def factor407 : List Letter := factor127 ++ factor119
/-- Word of length 75. -/ def factor408 : List Letter := factor157 ++ factor407
/-- Word of length 150. -/ def factor409 : List Letter := factor406 ++ factor408
/-- Word of length 37. -/ def factor410 : List Letter := factor191 ++ factor119
/-- Word of length 75. -/ def factor411 : List Letter := factor410 ++ factor379
/-- Word of length 38. -/ def factor412 : List Letter := factor133 ++ factor127
/-- Word of length 75. -/ def factor413 : List Letter := factor162 ++ factor412
/-- Word of length 150. -/ def factor414 : List Letter := factor411 ++ factor413
/-- Word of length 37. -/ def factor415 : List Letter := factor196 ++ factor127
/-- Word of length 75. -/ def factor416 : List Letter := factor415 ++ factor383
/-- Word of length 38. -/ def factor417 : List Letter := factor139 ++ factor133
/-- Word of length 75. -/ def factor418 : List Letter := factor167 ++ factor417
/-- Word of length 150. -/ def factor419 : List Letter := factor416 ++ factor418
/-- Word of length 37. -/ def factor420 : List Letter := factor201 ++ factor133
/-- Word of length 75. -/ def factor421 : List Letter := factor420 ++ factor387
/-- Word of length 37. -/ def factor422 : List Letter := factor171 ++ factor78
/-- Word of length 38. -/ def factor423 : List Letter := factor145 ++ factor139
/-- Word of length 75. -/ def factor424 : List Letter := factor422 ++ factor423
/-- Word of length 150. -/ def factor425 : List Letter := factor421 ++ factor424
/-- Word of length 37. -/ def factor426 : List Letter := factor207 ++ factor139
/-- Word of length 75. -/ def factor427 : List Letter := factor426 ++ factor392
/-- Word of length 37. -/ def factor428 : List Letter := factor176 ++ factor96
/-- Word of length 38. -/ def factor429 : List Letter := factor151 ++ factor145
/-- Word of length 75. -/ def factor430 : List Letter := factor428 ++ factor429
/-- Word of length 150. -/ def factor431 : List Letter := factor427 ++ factor430
/-- Word of length 37. -/ def factor432 : List Letter := factor213 ++ factor145
/-- Word of length 75. -/ def factor433 : List Letter := factor432 ++ factor397
/-- Word of length 37. -/ def factor434 : List Letter := factor181 ++ factor113
/-- Word of length 38. -/ def factor435 : List Letter := factor20 ++ factor151
/-- Word of length 75. -/ def factor436 : List Letter := factor434 ++ factor435
/-- Word of length 150. -/ def factor437 : List Letter := factor433 ++ factor436
/-- Word of length 37. -/ def factor438 : List Letter := factor2 ++ factor151
/-- Word of length 75. -/ def factor439 : List Letter := factor438 ++ factor402
/-- Word of length 37. -/ def factor440 : List Letter := factor186 ++ factor11
/-- Word of length 75. -/ def factor441 : List Letter := factor440 ++ factor21
/-- Word of length 150. -/ def factor442 : List Letter := factor439 ++ factor441
/-- Word of length 37. -/ def factor443 : List Letter := factor26 ++ factor20
/-- Word of length 75. -/ def factor444 : List Letter := factor443 ++ factor407
/-- Word of length 37. -/ def factor445 : List Letter := factor191 ++ factor33
/-- Word of length 75. -/ def factor446 : List Letter := factor445 ++ factor41
/-- Word of length 150. -/ def factor447 : List Letter := factor444 ++ factor446
/-- Word of length 37. -/ def factor448 : List Letter := factor46 ++ factor18
/-- Word of length 75. -/ def factor449 : List Letter := factor448 ++ factor412
/-- Word of length 37. -/ def factor450 : List Letter := factor196 ++ factor53
/-- Word of length 75. -/ def factor451 : List Letter := factor450 ++ factor60
/-- Word of length 150. -/ def factor452 : List Letter := factor449 ++ factor451
/-- Word of length 37. -/ def factor453 : List Letter := factor63 ++ factor40
/-- Word of length 75. -/ def factor454 : List Letter := factor453 ++ factor417
/-- Word of length 37. -/ def factor455 : List Letter := factor201 ++ factor70
/-- Word of length 75. -/ def factor456 : List Letter := factor455 ++ factor79
/-- Word of length 150. -/ def factor457 : List Letter := factor454 ++ factor456
/-- Word of length 37. -/ def factor458 : List Letter := factor82 ++ factor78
/-- Word of length 75. -/ def factor459 : List Letter := factor458 ++ factor423
/-- Word of length 37. -/ def factor460 : List Letter := factor207 ++ factor89
/-- Word of length 75. -/ def factor461 : List Letter := factor460 ++ factor97
/-- Word of length 150. -/ def factor462 : List Letter := factor459 ++ factor461
/-- Word of length 37. -/ def factor463 : List Letter := factor100 ++ factor96
/-- Word of length 75. -/ def factor464 : List Letter := factor463 ++ factor429
/-- Word of length 37. -/ def factor465 : List Letter := factor213 ++ factor106
/-- Word of length 75. -/ def factor466 : List Letter := factor465 ++ factor114
/-- Word of length 150. -/ def factor467 : List Letter := factor464 ++ factor466
/-- Word of length 37. -/ def factor468 : List Letter := factor117 ++ factor113
/-- Word of length 75. -/ def factor469 : List Letter := factor468 ++ factor435
/-- Word of length 150. -/ def factor470 : List Letter := factor469 ++ factor13
/-- Word of length 150. -/ def factor471 : List Letter := factor22 ++ factor35
/-- Word of length 150. -/ def factor472 : List Letter := factor42 ++ factor55
/-- Word of length 150. -/ def factor473 : List Letter := factor61 ++ factor72
/-- Word of length 150. -/ def factor474 : List Letter := factor80 ++ factor91
/-- Word of length 150. -/ def factor475 : List Letter := factor98 ++ factor108
/-- Word of length 150. -/ def factor476 : List Letter := factor115 ++ factor124
/-- Word of length 150. -/ def factor477 : List Letter := factor13 ++ factor130
/-- Word of length 150. -/ def factor478 : List Letter := factor35 ++ factor136
/-- Word of length 150. -/ def factor479 : List Letter := factor55 ++ factor142
/-- Word of length 150. -/ def factor480 : List Letter := factor72 ++ factor148
/-- Word of length 150. -/ def factor481 : List Letter := factor91 ++ factor154
/-- Word of length 150. -/ def factor482 : List Letter := factor108 ++ factor159
/-- Word of length 150. -/ def factor483 : List Letter := factor124 ++ factor164
/-- Word of length 150. -/ def factor484 : List Letter := factor130 ++ factor169
/-- Word of length 150. -/ def factor485 : List Letter := factor136 ++ factor174
/-- Word of length 150. -/ def factor486 : List Letter := factor142 ++ factor179
/-- Word of length 150. -/ def factor487 : List Letter := factor148 ++ factor184
/-- Word of length 150. -/ def factor488 : List Letter := factor154 ++ factor189
/-- Word of length 150. -/ def factor489 : List Letter := factor159 ++ factor194
/-- Word of length 150. -/ def factor490 : List Letter := factor164 ++ factor199
/-- Word of length 150. -/ def factor491 : List Letter := factor169 ++ factor205
/-- Word of length 150. -/ def factor492 : List Letter := factor174 ++ factor211
/-- Word of length 150. -/ def factor493 : List Letter := factor179 ++ factor217
/-- Word of length 150. -/ def factor494 : List Letter := factor184 ++ factor222
/-- Word of length 150. -/ def factor495 : List Letter := factor189 ++ factor226
/-- Word of length 150. -/ def factor496 : List Letter := factor194 ++ factor230
/-- Word of length 150. -/ def factor497 : List Letter := factor199 ++ factor234
/-- Word of length 150. -/ def factor498 : List Letter := factor236 ++ factor240
/-- Word of length 150. -/ def factor499 : List Letter := factor242 ++ factor246
/-- Word of length 150. -/ def factor500 : List Letter := factor248 ++ factor252
/-- Word of length 150. -/ def factor501 : List Letter := factor254 ++ factor258
/-- Word of length 150. -/ def factor502 : List Letter := factor260 ++ factor264
/-- Word of length 150. -/ def factor503 : List Letter := factor266 ++ factor270
/-- Word of length 150. -/ def factor504 : List Letter := factor272 ++ factor277
/-- Word of length 150. -/ def factor505 : List Letter := factor279 ++ factor284
/-- Word of length 150. -/ def factor506 : List Letter := factor286 ++ factor291
/-- Word of length 150. -/ def factor507 : List Letter := factor293 ++ factor298
/-- Word of length 150. -/ def factor508 : List Letter := factor299 ++ factor304
/-- Word of length 150. -/ def factor509 : List Letter := factor305 ++ factor310
/-- Word of length 150. -/ def factor510 : List Letter := factor311 ++ factor316
/-- Word of length 150. -/ def factor511 : List Letter := factor317 ++ factor322
/-- Word of length 150. -/ def factor512 : List Letter := factor323 ++ factor328
/-- Word of length 150. -/ def factor513 : List Letter := factor329 ++ factor334
/-- Word of length 150. -/ def factor514 : List Letter := factor335 ++ factor337
/-- Word of length 150. -/ def factor515 : List Letter := factor338 ++ factor340
/-- Word of length 150. -/ def factor516 : List Letter := factor341 ++ factor343
/-- Word of length 150. -/ def factor517 : List Letter := factor344 ++ factor346
/-- Word of length 150. -/ def factor518 : List Letter := factor347 ++ factor349
/-- Word of length 150. -/ def factor519 : List Letter := factor350 ++ factor352
/-- Word of length 150. -/ def factor520 : List Letter := factor353 ++ factor355
/-- Word of length 150. -/ def factor521 : List Letter := factor356 ++ factor358
/-- Word of length 150. -/ def factor522 : List Letter := factor360 ++ factor362
/-- Word of length 150. -/ def factor523 : List Letter := factor364 ++ factor366
/-- Word of length 150. -/ def factor524 : List Letter := factor368 ++ factor370
/-- Word of length 150. -/ def factor525 : List Letter := factor372 ++ factor374
/-- Word of length 150. -/ def factor526 : List Letter := factor376 ++ factor378
/-- Word of length 150. -/ def factor527 : List Letter := factor380 ++ factor382
/-- Word of length 150. -/ def factor528 : List Letter := factor384 ++ factor386
/-- Word of length 150. -/ def factor529 : List Letter := factor388 ++ factor391
/-- Word of length 150. -/ def factor530 : List Letter := factor393 ++ factor396
/-- Word of length 150. -/ def factor531 : List Letter := factor398 ++ factor401
/-- Word of length 150. -/ def factor532 : List Letter := factor403 ++ factor406
/-- Word of length 150. -/ def factor533 : List Letter := factor408 ++ factor411
/-- Word of length 150. -/ def factor534 : List Letter := factor413 ++ factor416
/-- Word of length 150. -/ def factor535 : List Letter := factor418 ++ factor421
/-- Word of length 150. -/ def factor536 : List Letter := factor424 ++ factor427
/-- Word of length 150. -/ def factor537 : List Letter := factor430 ++ factor433
/-- Word of length 150. -/ def factor538 : List Letter := factor436 ++ factor439
/-- Word of length 150. -/ def factor539 : List Letter := factor441 ++ factor444
/-- Word of length 150. -/ def factor540 : List Letter := factor446 ++ factor449
/-- Word of length 150. -/ def factor541 : List Letter := factor451 ++ factor454
/-- Word of length 150. -/ def factor542 : List Letter := factor456 ++ factor459
/-- Word of length 150. -/ def factor543 : List Letter := factor461 ++ factor464
/-- Word of length 150. -/ def factor544 : List Letter := factor466 ++ factor469
/-- Word of length 75. -/ def factor545 : List Letter := factor202 ++ factor359
/-- Word of length 150. -/ def factor546 : List Letter := factor234 ++ factor545
/-- Word of length 75. -/ def factor547 : List Letter := factor208 ++ factor363
/-- Word of length 150. -/ def factor548 : List Letter := factor240 ++ factor547
/-- Word of length 75. -/ def factor549 : List Letter := factor214 ++ factor367
/-- Word of length 150. -/ def factor550 : List Letter := factor246 ++ factor549
/-- Word of length 75. -/ def factor551 : List Letter := factor219 ++ factor371
/-- Word of length 150. -/ def factor552 : List Letter := factor252 ++ factor551
/-- Word of length 75. -/ def factor553 : List Letter := factor224 ++ factor375
/-- Word of length 150. -/ def factor554 : List Letter := factor258 ++ factor553
/-- Word of length 75. -/ def factor555 : List Letter := factor228 ++ factor379
/-- Word of length 150. -/ def factor556 : List Letter := factor264 ++ factor555
/-- Word of length 75. -/ def factor557 : List Letter := factor232 ++ factor383
/-- Word of length 150. -/ def factor558 : List Letter := factor270 ++ factor557
/-- Word of length 75. -/ def factor559 : List Letter := factor238 ++ factor387
/-- Word of length 150. -/ def factor560 : List Letter := factor277 ++ factor559
/-- Word of length 75. -/ def factor561 : List Letter := factor244 ++ factor392
/-- Word of length 150. -/ def factor562 : List Letter := factor284 ++ factor561
/-- Word of length 75. -/ def factor563 : List Letter := factor250 ++ factor397
/-- Word of length 150. -/ def factor564 : List Letter := factor291 ++ factor563
/-- Word of length 75. -/ def factor565 : List Letter := factor256 ++ factor402
/-- Word of length 150. -/ def factor566 : List Letter := factor298 ++ factor565
/-- Word of length 75. -/ def factor567 : List Letter := factor262 ++ factor407
/-- Word of length 150. -/ def factor568 : List Letter := factor304 ++ factor567
/-- Word of length 75. -/ def factor569 : List Letter := factor268 ++ factor412
/-- Word of length 150. -/ def factor570 : List Letter := factor310 ++ factor569
/-- Word of length 75. -/ def factor571 : List Letter := factor275 ++ factor417
/-- Word of length 150. -/ def factor572 : List Letter := factor316 ++ factor571
/-- Word of length 75. -/ def factor573 : List Letter := factor282 ++ factor423
/-- Word of length 150. -/ def factor574 : List Letter := factor322 ++ factor573
/-- Word of length 75. -/ def factor575 : List Letter := factor289 ++ factor429
/-- Word of length 150. -/ def factor576 : List Letter := factor328 ++ factor575
/-- Word of length 75. -/ def factor577 : List Letter := factor296 ++ factor435
/-- Word of length 150. -/ def factor578 : List Letter := factor334 ++ factor577
/-- Word of length 75. -/ def factor579 : List Letter := factor302 ++ factor21
/-- Word of length 150. -/ def factor580 : List Letter := factor337 ++ factor579
/-- Word of length 75. -/ def factor581 : List Letter := factor308 ++ factor41
/-- Word of length 150. -/ def factor582 : List Letter := factor340 ++ factor581
/-- Word of length 75. -/ def factor583 : List Letter := factor314 ++ factor60
/-- Word of length 150. -/ def factor584 : List Letter := factor343 ++ factor583
/-- Word of length 75. -/ def factor585 : List Letter := factor320 ++ factor79
/-- Word of length 150. -/ def factor586 : List Letter := factor346 ++ factor585
/-- Word of length 75. -/ def factor587 : List Letter := factor326 ++ factor97
/-- Word of length 150. -/ def factor588 : List Letter := factor349 ++ factor587
/-- Word of length 75. -/ def factor589 : List Letter := factor332 ++ factor114
/-- Word of length 150. -/ def factor590 : List Letter := factor352 ++ factor589
/-- Word of length 150. -/ def factor591 : List Letter := factor355 ++ factor13
/-- Word of length 150. -/ def factor592 : List Letter := factor358 ++ factor35
/-- Word of length 150. -/ def factor593 : List Letter := factor362 ++ factor55
/-- Word of length 150. -/ def factor594 : List Letter := factor366 ++ factor72
/-- Word of length 150. -/ def factor595 : List Letter := factor370 ++ factor91
/-- Word of length 150. -/ def factor596 : List Letter := factor374 ++ factor108
/-- Word of length 150. -/ def factor597 : List Letter := factor378 ++ factor124
/-- Word of length 150. -/ def factor598 : List Letter := factor382 ++ factor130
/-- Word of length 150. -/ def factor599 : List Letter := factor386 ++ factor136
/-- Word of length 150. -/ def factor600 : List Letter := factor391 ++ factor142
/-- Word of length 150. -/ def factor601 : List Letter := factor396 ++ factor148
/-- Word of length 150. -/ def factor602 : List Letter := factor401 ++ factor154
/-- Word of length 150. -/ def factor603 : List Letter := factor406 ++ factor159
/-- Word of length 150. -/ def factor604 : List Letter := factor411 ++ factor164
/-- Word of length 150. -/ def factor605 : List Letter := factor416 ++ factor169
/-- Word of length 150. -/ def factor606 : List Letter := factor421 ++ factor174
/-- Word of length 150. -/ def factor607 : List Letter := factor427 ++ factor179
/-- Word of length 150. -/ def factor608 : List Letter := factor433 ++ factor184
/-- Word of length 150. -/ def factor609 : List Letter := factor439 ++ factor189
/-- Word of length 150. -/ def factor610 : List Letter := factor444 ++ factor194
/-- Word of length 150. -/ def factor611 : List Letter := factor449 ++ factor199
/-- Word of length 150. -/ def factor612 : List Letter := factor454 ++ factor205
/-- Word of length 150. -/ def factor613 : List Letter := factor459 ++ factor211
/-- Word of length 150. -/ def factor614 : List Letter := factor464 ++ factor217
/-- Word of length 150. -/ def factor615 : List Letter := factor469 ++ factor222
/-- Word of length 150. -/ def factor616 : List Letter := factor22 ++ factor226
/-- Word of length 150. -/ def factor617 : List Letter := factor42 ++ factor230
/-- Word of length 150. -/ def factor618 : List Letter := factor61 ++ factor234
/-- Word of length 150. -/ def factor619 : List Letter := factor80 ++ factor240
/-- Word of length 150. -/ def factor620 : List Letter := factor98 ++ factor246
/-- Word of length 150. -/ def factor621 : List Letter := factor115 ++ factor252
/-- Word of length 150. -/ def factor622 : List Letter := factor13 ++ factor258
/-- Word of length 150. -/ def factor623 : List Letter := factor35 ++ factor264
/-- Word of length 150. -/ def factor624 : List Letter := factor55 ++ factor270
/-- Word of length 150. -/ def factor625 : List Letter := factor72 ++ factor277
/-- Word of length 150. -/ def factor626 : List Letter := factor91 ++ factor284
/-- Word of length 150. -/ def factor627 : List Letter := factor108 ++ factor291
/-- Word of length 150. -/ def factor628 : List Letter := factor124 ++ factor298
/-- Word of length 150. -/ def factor629 : List Letter := factor130 ++ factor304
/-- Word of length 150. -/ def factor630 : List Letter := factor136 ++ factor310
/-- Word of length 150. -/ def factor631 : List Letter := factor142 ++ factor316
/-- Word of length 150. -/ def factor632 : List Letter := factor148 ++ factor322
/-- Word of length 150. -/ def factor633 : List Letter := factor154 ++ factor328
/-- Word of length 150. -/ def factor634 : List Letter := factor159 ++ factor334
/-- Word of length 150. -/ def factor635 : List Letter := factor164 ++ factor337
/-- Word of length 150. -/ def factor636 : List Letter := factor169 ++ factor340
/-- Word of length 150. -/ def factor637 : List Letter := factor174 ++ factor343
/-- Word of length 150. -/ def factor638 : List Letter := factor179 ++ factor346
/-- Word of length 150. -/ def factor639 : List Letter := factor184 ++ factor349
/-- Word of length 150. -/ def factor640 : List Letter := factor189 ++ factor352
/-- Word of length 150. -/ def factor641 : List Letter := factor194 ++ factor355
/-- Word of length 150. -/ def factor642 : List Letter := factor199 ++ factor358
/-- Word of length 150. -/ def factor643 : List Letter := factor545 ++ factor362
/-- Word of length 150. -/ def factor644 : List Letter := factor547 ++ factor366
/-- Word of length 150. -/ def factor645 : List Letter := factor549 ++ factor370
/-- Word of length 150. -/ def factor646 : List Letter := factor551 ++ factor374
/-- Word of length 150. -/ def factor647 : List Letter := factor553 ++ factor378
/-- Word of length 150. -/ def factor648 : List Letter := factor555 ++ factor382
/-- Word of length 150. -/ def factor649 : List Letter := factor557 ++ factor386
/-- Word of length 150. -/ def factor650 : List Letter := factor559 ++ factor391
/-- Word of length 150. -/ def factor651 : List Letter := factor561 ++ factor396
/-- Word of length 150. -/ def factor652 : List Letter := factor563 ++ factor401
/-- Word of length 150. -/ def factor653 : List Letter := factor565 ++ factor406
/-- Word of length 150. -/ def factor654 : List Letter := factor567 ++ factor411
/-- Word of length 150. -/ def factor655 : List Letter := factor569 ++ factor416
/-- Word of length 150. -/ def factor656 : List Letter := factor571 ++ factor421
/-- Word of length 150. -/ def factor657 : List Letter := factor573 ++ factor427
/-- Word of length 150. -/ def factor658 : List Letter := factor575 ++ factor433
/-- Word of length 150. -/ def factor659 : List Letter := factor577 ++ factor439
/-- Word of length 150. -/ def factor660 : List Letter := factor579 ++ factor444
/-- Word of length 150. -/ def factor661 : List Letter := factor581 ++ factor449
/-- Word of length 150. -/ def factor662 : List Letter := factor583 ++ factor454
/-- Word of length 150. -/ def factor663 : List Letter := factor585 ++ factor459
/-- Word of length 150. -/ def factor664 : List Letter := factor587 ++ factor464
/-- Word of length 150. -/ def factor665 : List Letter := factor589 ++ factor469
/-- Word of length 150. -/ def factor666 : List Letter := factor234 ++ factor205
/-- Word of length 150. -/ def factor667 : List Letter := factor240 ++ factor211
/-- Word of length 150. -/ def factor668 : List Letter := factor246 ++ factor217
/-- Word of length 150. -/ def factor669 : List Letter := factor252 ++ factor222
/-- Word of length 150. -/ def factor670 : List Letter := factor258 ++ factor226
/-- Word of length 150. -/ def factor671 : List Letter := factor264 ++ factor230
/-- Word of length 150. -/ def factor672 : List Letter := factor270 ++ factor234
/-- Word of length 150. -/ def factor673 : List Letter := factor277 ++ factor240
/-- Word of length 150. -/ def factor674 : List Letter := factor284 ++ factor246
/-- Word of length 150. -/ def factor675 : List Letter := factor291 ++ factor252
/-- Word of length 150. -/ def factor676 : List Letter := factor298 ++ factor258
/-- Word of length 150. -/ def factor677 : List Letter := factor304 ++ factor264
/-- Word of length 150. -/ def factor678 : List Letter := factor310 ++ factor270
/-- Word of length 150. -/ def factor679 : List Letter := factor316 ++ factor277
/-- Word of length 150. -/ def factor680 : List Letter := factor322 ++ factor284
/-- Word of length 150. -/ def factor681 : List Letter := factor328 ++ factor291
/-- Word of length 150. -/ def factor682 : List Letter := factor334 ++ factor298
/-- Word of length 150. -/ def factor683 : List Letter := factor337 ++ factor304
/-- Word of length 150. -/ def factor684 : List Letter := factor340 ++ factor310
/-- Word of length 150. -/ def factor685 : List Letter := factor343 ++ factor316
/-- Word of length 150. -/ def factor686 : List Letter := factor346 ++ factor322
/-- Word of length 150. -/ def factor687 : List Letter := factor349 ++ factor328
/-- Word of length 150. -/ def factor688 : List Letter := factor352 ++ factor334
/-- Word of length 150. -/ def factor689 : List Letter := factor355 ++ factor337
/-- Word of length 150. -/ def factor690 : List Letter := factor358 ++ factor340
/-- Word of length 150. -/ def factor691 : List Letter := factor362 ++ factor343
/-- Word of length 150. -/ def factor692 : List Letter := factor366 ++ factor346
/-- Word of length 150. -/ def factor693 : List Letter := factor370 ++ factor349
/-- Word of length 150. -/ def factor694 : List Letter := factor374 ++ factor352
/-- Word of length 150. -/ def factor695 : List Letter := factor378 ++ factor355
/-- Word of length 150. -/ def factor696 : List Letter := factor382 ++ factor358
/-- Word of length 150. -/ def factor697 : List Letter := factor386 ++ factor362
/-- Word of length 150. -/ def factor698 : List Letter := factor391 ++ factor366
/-- Word of length 150. -/ def factor699 : List Letter := factor396 ++ factor370
/-- Word of length 150. -/ def factor700 : List Letter := factor401 ++ factor374
/-- Word of length 150. -/ def factor701 : List Letter := factor406 ++ factor378
/-- Word of length 150. -/ def factor702 : List Letter := factor411 ++ factor382
/-- Word of length 150. -/ def factor703 : List Letter := factor416 ++ factor386
/-- Word of length 150. -/ def factor704 : List Letter := factor421 ++ factor391
/-- Word of length 150. -/ def factor705 : List Letter := factor427 ++ factor396
/-- Word of length 150. -/ def factor706 : List Letter := factor433 ++ factor401
/-- Word of length 150. -/ def factor707 : List Letter := factor439 ++ factor406
/-- Word of length 150. -/ def factor708 : List Letter := factor444 ++ factor411
/-- Word of length 150. -/ def factor709 : List Letter := factor449 ++ factor416
/-- Word of length 150. -/ def factor710 : List Letter := factor454 ++ factor421
/-- Word of length 150. -/ def factor711 : List Letter := factor459 ++ factor427
/-- Word of length 150. -/ def factor712 : List Letter := factor464 ++ factor433
/-- Word of length 150. -/ def factor713 : List Letter := factor469 ++ factor439
/-- Word of length 150. -/ def factor714 : List Letter := factor22 ++ factor444
/-- Word of length 150. -/ def factor715 : List Letter := factor42 ++ factor449
/-- Word of length 150. -/ def factor716 : List Letter := factor61 ++ factor454
/-- Word of length 150. -/ def factor717 : List Letter := factor80 ++ factor459
/-- Word of length 150. -/ def factor718 : List Letter := factor98 ++ factor464
/-- Word of length 150. -/ def factor719 : List Letter := factor115 ++ factor469

/-- Windows 0–8. -/ def windowAtFrom0To9 (i : Nat) : List Letter :=
  ([factor23, factor43, factor62, factor81, factor99, factor116, factor125, factor131,
    factor137] : List (List Letter)).getD (i - 0) ([])
/-- Windows 9–17. -/ def windowAtFrom9To18 (i : Nat) : List Letter :=
  ([factor143, factor149, factor155, factor160, factor165, factor170, factor175, factor180,
    factor185] : List (List Letter)).getD (i - 9) ([])
/-- Windows 0–17. -/ def windowAtFrom0To18 (i : Nat) : List Letter :=
  if i < 9 then windowAtFrom0To9 i else windowAtFrom9To18 i
/-- Windows 18–26. -/ def windowAtFrom18To27 (i : Nat) : List Letter :=
  ([factor190, factor195, factor200, factor206, factor212, factor218, factor223, factor227,
    factor231] : List (List Letter)).getD (i - 18) ([])
/-- Windows 27–36. -/ def windowAtFrom27To37 (i : Nat) : List Letter :=
  ([factor237, factor243, factor249, factor255, factor261, factor267, factor273, factor280,
    factor287, factor294] : List (List Letter)).getD (i - 27) ([])
/-- Windows 18–36. -/ def windowAtFrom18To37 (i : Nat) : List Letter :=
  if i < 27 then windowAtFrom18To27 i else windowAtFrom27To37 i
/-- Windows 0–36. -/ def windowAtFrom0To37 (i : Nat) : List Letter :=
  if i < 18 then windowAtFrom0To18 i else windowAtFrom18To37 i
/-- Windows 37–45. -/ def windowAtFrom37To46 (i : Nat) : List Letter :=
  ([factor300, factor306, factor312, factor318, factor324, factor330, factor336, factor339,
    factor342] : List (List Letter)).getD (i - 37) ([])
/-- Windows 46–55. -/ def windowAtFrom46To56 (i : Nat) : List Letter :=
  ([factor345, factor348, factor351, factor354, factor357, factor361, factor365, factor369,
    factor373, factor377] : List (List Letter)).getD (i - 46) ([])
/-- Windows 37–55. -/ def windowAtFrom37To56 (i : Nat) : List Letter :=
  if i < 46 then windowAtFrom37To46 i else windowAtFrom46To56 i
/-- Windows 56–64. -/ def windowAtFrom56To65 (i : Nat) : List Letter :=
  ([factor381, factor385, factor389, factor394, factor399, factor404, factor409, factor414,
    factor419] : List (List Letter)).getD (i - 56) ([])
/-- Windows 65–74. -/ def windowAtFrom65To75 (i : Nat) : List Letter :=
  ([factor425, factor431, factor437, factor442, factor447, factor452, factor457, factor462,
    factor467, factor470] : List (List Letter)).getD (i - 65) ([])
/-- Windows 56–74. -/ def windowAtFrom56To75 (i : Nat) : List Letter :=
  if i < 65 then windowAtFrom56To65 i else windowAtFrom65To75 i
/-- Windows 37–74. -/ def windowAtFrom37To75 (i : Nat) : List Letter :=
  if i < 56 then windowAtFrom37To56 i else windowAtFrom56To75 i
/-- Windows 0–74. -/ def windowAtFrom0To75 (i : Nat) : List Letter :=
  if i < 37 then windowAtFrom0To37 i else windowAtFrom37To75 i
/-- Windows 75–83. -/ def windowAtFrom75To84 (i : Nat) : List Letter :=
  ([factor471, factor472, factor473, factor474, factor475, factor476, factor477, factor478,
    factor479] : List (List Letter)).getD (i - 75) ([])
/-- Windows 84–92. -/ def windowAtFrom84To93 (i : Nat) : List Letter :=
  ([factor480, factor481, factor482, factor483, factor484, factor485, factor486, factor487,
    factor488] : List (List Letter)).getD (i - 84) ([])
/-- Windows 75–92. -/ def windowAtFrom75To93 (i : Nat) : List Letter :=
  if i < 84 then windowAtFrom75To84 i else windowAtFrom84To93 i
/-- Windows 93–101. -/ def windowAtFrom93To102 (i : Nat) : List Letter :=
  ([factor489, factor490, factor491, factor492, factor493, factor494, factor495, factor496,
    factor497] : List (List Letter)).getD (i - 93) ([])
/-- Windows 102–111. -/ def windowAtFrom102To112 (i : Nat) : List Letter :=
  ([factor498, factor499, factor500, factor501, factor502, factor503, factor504, factor505,
    factor506, factor507] : List (List Letter)).getD (i - 102) ([])
/-- Windows 93–111. -/ def windowAtFrom93To112 (i : Nat) : List Letter :=
  if i < 102 then windowAtFrom93To102 i else windowAtFrom102To112 i
/-- Windows 75–111. -/ def windowAtFrom75To112 (i : Nat) : List Letter :=
  if i < 93 then windowAtFrom75To93 i else windowAtFrom93To112 i
/-- Windows 112–120. -/ def windowAtFrom112To121 (i : Nat) : List Letter :=
  ([factor508, factor509, factor510, factor511, factor512, factor513, factor514, factor515,
    factor516] : List (List Letter)).getD (i - 112) ([])
/-- Windows 121–130. -/ def windowAtFrom121To131 (i : Nat) : List Letter :=
  ([factor517, factor518, factor519, factor520, factor521, factor522, factor523, factor524,
    factor525, factor526] : List (List Letter)).getD (i - 121) ([])
/-- Windows 112–130. -/ def windowAtFrom112To131 (i : Nat) : List Letter :=
  if i < 121 then windowAtFrom112To121 i else windowAtFrom121To131 i
/-- Windows 131–139. -/ def windowAtFrom131To140 (i : Nat) : List Letter :=
  ([factor527, factor528, factor529, factor530, factor531, factor532, factor533, factor534,
    factor535] : List (List Letter)).getD (i - 131) ([])
/-- Windows 140–149. -/ def windowAtFrom140To150 (i : Nat) : List Letter :=
  ([factor536, factor537, factor538, factor539, factor540, factor541, factor542, factor543,
    factor544, factor546] : List (List Letter)).getD (i - 140) ([])
/-- Windows 131–149. -/ def windowAtFrom131To150 (i : Nat) : List Letter :=
  if i < 140 then windowAtFrom131To140 i else windowAtFrom140To150 i
/-- Windows 112–149. -/ def windowAtFrom112To150 (i : Nat) : List Letter :=
  if i < 131 then windowAtFrom112To131 i else windowAtFrom131To150 i
/-- Windows 75–149. -/ def windowAtFrom75To150 (i : Nat) : List Letter :=
  if i < 112 then windowAtFrom75To112 i else windowAtFrom112To150 i
/-- Windows 0–149. -/ def windowAtFrom0To150 (i : Nat) : List Letter :=
  if i < 75 then windowAtFrom0To75 i else windowAtFrom75To150 i
/-- Windows 150–158. -/ def windowAtFrom150To159 (i : Nat) : List Letter :=
  ([factor548, factor550, factor552, factor554, factor556, factor558, factor560, factor562,
    factor564] : List (List Letter)).getD (i - 150) ([])
/-- Windows 159–167. -/ def windowAtFrom159To168 (i : Nat) : List Letter :=
  ([factor566, factor568, factor570, factor572, factor574, factor576, factor578, factor580,
    factor582] : List (List Letter)).getD (i - 159) ([])
/-- Windows 150–167. -/ def windowAtFrom150To168 (i : Nat) : List Letter :=
  if i < 159 then windowAtFrom150To159 i else windowAtFrom159To168 i
/-- Windows 168–176. -/ def windowAtFrom168To177 (i : Nat) : List Letter :=
  ([factor584, factor586, factor588, factor590, factor591, factor592, factor593, factor594,
    factor595] : List (List Letter)).getD (i - 168) ([])
/-- Windows 177–186. -/ def windowAtFrom177To187 (i : Nat) : List Letter :=
  ([factor596, factor597, factor598, factor599, factor600, factor601, factor602, factor603,
    factor604, factor605] : List (List Letter)).getD (i - 177) ([])
/-- Windows 168–186. -/ def windowAtFrom168To187 (i : Nat) : List Letter :=
  if i < 177 then windowAtFrom168To177 i else windowAtFrom177To187 i
/-- Windows 150–186. -/ def windowAtFrom150To187 (i : Nat) : List Letter :=
  if i < 168 then windowAtFrom150To168 i else windowAtFrom168To187 i
/-- Windows 187–195. -/ def windowAtFrom187To196 (i : Nat) : List Letter :=
  ([factor606, factor607, factor608, factor609, factor610, factor611, factor612, factor613,
    factor614] : List (List Letter)).getD (i - 187) ([])
/-- Windows 196–205. -/ def windowAtFrom196To206 (i : Nat) : List Letter :=
  ([factor615, factor616, factor617, factor618, factor619, factor620, factor621, factor622,
    factor623, factor624] : List (List Letter)).getD (i - 196) ([])
/-- Windows 187–205. -/ def windowAtFrom187To206 (i : Nat) : List Letter :=
  if i < 196 then windowAtFrom187To196 i else windowAtFrom196To206 i
/-- Windows 206–214. -/ def windowAtFrom206To215 (i : Nat) : List Letter :=
  ([factor625, factor626, factor627, factor628, factor629, factor630, factor631, factor632,
    factor633] : List (List Letter)).getD (i - 206) ([])
/-- Windows 215–224. -/ def windowAtFrom215To225 (i : Nat) : List Letter :=
  ([factor634, factor635, factor636, factor637, factor638, factor639, factor640, factor641,
    factor642, factor643] : List (List Letter)).getD (i - 215) ([])
/-- Windows 206–224. -/ def windowAtFrom206To225 (i : Nat) : List Letter :=
  if i < 215 then windowAtFrom206To215 i else windowAtFrom215To225 i
/-- Windows 187–224. -/ def windowAtFrom187To225 (i : Nat) : List Letter :=
  if i < 206 then windowAtFrom187To206 i else windowAtFrom206To225 i
/-- Windows 150–224. -/ def windowAtFrom150To225 (i : Nat) : List Letter :=
  if i < 187 then windowAtFrom150To187 i else windowAtFrom187To225 i
/-- Windows 225–233. -/ def windowAtFrom225To234 (i : Nat) : List Letter :=
  ([factor644, factor645, factor646, factor647, factor648, factor649, factor650, factor651,
    factor652] : List (List Letter)).getD (i - 225) ([])
/-- Windows 234–243. -/ def windowAtFrom234To244 (i : Nat) : List Letter :=
  ([factor653, factor654, factor655, factor656, factor657, factor658, factor659, factor660,
    factor661, factor662] : List (List Letter)).getD (i - 234) ([])
/-- Windows 225–243. -/ def windowAtFrom225To244 (i : Nat) : List Letter :=
  if i < 234 then windowAtFrom225To234 i else windowAtFrom234To244 i
/-- Windows 244–252. -/ def windowAtFrom244To253 (i : Nat) : List Letter :=
  ([factor663, factor664, factor665, factor666, factor667, factor668, factor669, factor670,
    factor671] : List (List Letter)).getD (i - 244) ([])
/-- Windows 253–262. -/ def windowAtFrom253To263 (i : Nat) : List Letter :=
  ([factor672, factor673, factor674, factor675, factor676, factor677, factor678, factor679,
    factor680, factor681] : List (List Letter)).getD (i - 253) ([])
/-- Windows 244–262. -/ def windowAtFrom244To263 (i : Nat) : List Letter :=
  if i < 253 then windowAtFrom244To253 i else windowAtFrom253To263 i
/-- Windows 225–262. -/ def windowAtFrom225To263 (i : Nat) : List Letter :=
  if i < 244 then windowAtFrom225To244 i else windowAtFrom244To263 i
/-- Windows 263–271. -/ def windowAtFrom263To272 (i : Nat) : List Letter :=
  ([factor682, factor683, factor684, factor685, factor686, factor687, factor688, factor689,
    factor690] : List (List Letter)).getD (i - 263) ([])
/-- Windows 272–281. -/ def windowAtFrom272To282 (i : Nat) : List Letter :=
  ([factor691, factor692, factor693, factor694, factor695, factor696, factor697, factor698,
    factor699, factor700] : List (List Letter)).getD (i - 272) ([])
/-- Windows 263–281. -/ def windowAtFrom263To282 (i : Nat) : List Letter :=
  if i < 272 then windowAtFrom263To272 i else windowAtFrom272To282 i
/-- Windows 282–290. -/ def windowAtFrom282To291 (i : Nat) : List Letter :=
  ([factor701, factor702, factor703, factor704, factor705, factor706, factor707, factor708,
    factor709] : List (List Letter)).getD (i - 282) ([])
/-- Windows 291–300. -/ def windowAtFrom291To301 (i : Nat) : List Letter :=
  ([factor710, factor711, factor712, factor713, factor714, factor715, factor716, factor717,
    factor718, factor719] : List (List Letter)).getD (i - 291) ([])
/-- Windows 282–300. -/ def windowAtFrom282To301 (i : Nat) : List Letter :=
  if i < 291 then windowAtFrom282To291 i else windowAtFrom291To301 i
/-- Windows 263–300. -/ def windowAtFrom263To301 (i : Nat) : List Letter :=
  if i < 282 then windowAtFrom263To282 i else windowAtFrom282To301 i
/-- Windows 225–300. -/ def windowAtFrom225To301 (i : Nat) : List Letter :=
  if i < 263 then windowAtFrom225To263 i else windowAtFrom263To301 i
/-- Windows 150–300. -/ def windowAtFrom150To301 (i : Nat) : List Letter :=
  if i < 225 then windowAtFrom150To225 i else windowAtFrom225To301 i
/-- Windows 0–300. -/ def windowAtFrom0To301 (i : Nat) : List Letter :=
  if i < 150 then windowAtFrom0To150 i else windowAtFrom150To301 i
/-- Look up the window indexed by a raw state. -/
def windowAt := windowAtFrom0To301

/-- Edges 0–8. -/ def rawAtFrom0To9 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 7, some 8),
    (some 9, some 10), (some 11, some 12), (some 13, some 14), (some 15, some 16)] : List
    (Option (Fin 301) × Option (Fin 301))).getD (i - 0) ((none, none))
/-- Edges 9–17. -/ def rawAtFrom9To18 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 23), (some 24, some
    25), (some 26, some 27), (some 28, some 29), (some 30, none), (some 31, some 32)] : List
    (Option (Fin 301) × Option (Fin 301))).getD (i - 9) ((none, none))
/-- Edges 0–17. -/ def rawAtFrom0To18 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 9 then rawAtFrom0To9 i else rawAtFrom9To18 i
/-- Edges 18–26. -/ def rawAtFrom18To27 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 33, some 34), (some 35, some 36), (some 37, some 38), (some 39, some 40), (some 41,
    some 42), (some 43, none), (some 44, some 45), (some 46, some 47), (some 48, some 49)] :
    List (Option (Fin 301) × Option (Fin 301))).getD (i - 18) ((none, none))
/-- Edges 27–36. -/ def rawAtFrom27To37 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 50, none), (some 51, some 52), (some 53, some 54), (some 55, some 56), (some 57, some
    58), (some 59, some 60), (some 61, some 62), (some 63, none), (some 64, some 65), (some 66,
    some 67)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 27) ((none, none))
/-- Edges 18–36. -/ def rawAtFrom18To37 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 27 then rawAtFrom18To27 i else rawAtFrom27To37 i
/-- Edges 0–36. -/ def rawAtFrom0To37 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 18 then rawAtFrom0To18 i else rawAtFrom18To37 i
/-- Edges 37–45. -/ def rawAtFrom37To46 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 68, some 69), (some 70, some 71), (some 72, some 73), (some 74, none), (some 75, some
    76), (some 77, some 78), (some 79, some 80), (some 81, some 82), (some 83, some 84)] : List
    (Option (Fin 301) × Option (Fin 301))).getD (i - 37) ((none, none))
/-- Edges 46–55. -/ def rawAtFrom46To56 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 85, some 86), (some 87, none), (some 88, some 89), (some 90, some 91), (some 92, some
    93), (some 94, some 95), (some 96, some 97), (some 98, some 99), (some 100, none), (some
    101, some 102)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 46) ((none, none))
/-- Edges 37–55. -/ def rawAtFrom37To56 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 46 then rawAtFrom37To46 i else rawAtFrom46To56 i
/-- Edges 56–64. -/ def rawAtFrom56To65 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 103, some 104), (some 105, some 106), (some 107, some 108), (some 109, some 110),
    (some 111, none), (some 112, some 113), (some 114, some 115), (some 116, some 117), (some
    118, some 119)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 56) ((none, none))
/-- Edges 65–74. -/ def rawAtFrom65To75 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 120, some 121), (some 122, some 123), (some 124, none), (some 125, some 126), (some
    127, some 128), (some 129, some 130), (some 131, none), (some 132, some 133), (some 134,
    some 135), (some 136, some 137)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 65)
    ((none, none))
/-- Edges 56–74. -/ def rawAtFrom56To75 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 65 then rawAtFrom56To65 i else rawAtFrom65To75 i
/-- Edges 37–74. -/ def rawAtFrom37To75 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 56 then rawAtFrom37To56 i else rawAtFrom56To75 i
/-- Edges 0–74. -/ def rawAtFrom0To75 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 37 then rawAtFrom0To37 i else rawAtFrom37To75 i
/-- Edges 75–83. -/ def rawAtFrom75To84 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 138, some 139), (some 140, some 141), (some 142, some 143), (some 144, none), (some
    145, some 146), (some 147, some 148), (some 0, some 1), (some 2, some 3), (some 4, some 5)]
    : List (Option (Fin 301) × Option (Fin 301))).getD (i - 75) ((none, none))
/-- Edges 84–92. -/ def rawAtFrom84To93 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 6, none), (some 7, some 8), (some 9, some 10), (some 11, some 12), (some 13, some 14),
    (some 15, some 16), (some 17, some 18), (some 19, none), (some 20, some 21)] : List (Option
    (Fin 301) × Option (Fin 301))).getD (i - 84) ((none, none))
/-- Edges 75–92. -/ def rawAtFrom75To93 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 84 then rawAtFrom75To84 i else rawAtFrom84To93 i
/-- Edges 93–101. -/ def rawAtFrom93To102 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 22, some 23), (some 24, some 25), (some 26, some 149), (some 150, some 151), (some
    152, none), (some 153, some 154), (some 155, some 156), (some 157, some 158), (some 159,
    some 160)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 93) ((none, none))
/-- Edges 102–111. -/ def rawAtFrom102To112 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 161, some 162), (some 163, some 164), (some 165, none), (some 166, some 167), (some
    168, some 169), (some 170, some 171), (some 172, none), (some 173, some 174), (some 175,
    some 176), (some 177, some 178)] : List (Option (Fin 301) × Option (Fin 301))).getD (i -
    102) ((none, none))
/-- Edges 93–111. -/ def rawAtFrom93To112 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 102 then rawAtFrom93To102 i else rawAtFrom102To112 i
/-- Edges 75–111. -/ def rawAtFrom75To112 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 93 then rawAtFrom75To93 i else rawAtFrom93To112 i
/-- Edges 112–120. -/ def rawAtFrom112To121 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 179, some 180), (some 181, some 182), (some 183, some 184), (some 185, none), (some
    186, some 187), (some 188, some 189), (some 190, some 191), (some 192, some 193), (some 194,
    some 195)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 112) ((none, none))
/-- Edges 121–130. -/ def rawAtFrom121To131 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 196, none), (some 197, some 198), (some 199, some 200), (some 201, some 202), (some
    203, some 204), (some 205, some 206), (some 207, some 208), (some 209, none), (some 210,
    some 211), (some 212, some 213)] : List (Option (Fin 301) × Option (Fin 301))).getD (i -
    121) ((none, none))
/-- Edges 112–130. -/ def rawAtFrom112To131 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 121 then rawAtFrom112To121 i else rawAtFrom121To131 i
/-- Edges 131–139. -/ def rawAtFrom131To140 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 214, some 215), (some 216, some 217), (some 218, some 219), (some 220, some 221),
    (some 222, none), (some 223, some 224), (some 225, some 226), (some 227, some 228), (some
    229, some 230)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 131) ((none, none))
/-- Edges 140–149. -/ def rawAtFrom140To150 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 231, some 232), (some 233, none), (some 234, some 235), (some 236, some 237), (some
    238, some 239), (some 240, some 241), (some 242, some 243), (some 244, some 245), (some 246,
    none), (some 50, none)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 140) ((none,
    none))
/-- Edges 131–149. -/ def rawAtFrom131To150 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 140 then rawAtFrom131To140 i else rawAtFrom140To150 i
/-- Edges 112–149. -/ def rawAtFrom112To150 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 131 then rawAtFrom112To131 i else rawAtFrom131To150 i
/-- Edges 75–149. -/ def rawAtFrom75To150 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 112 then rawAtFrom75To112 i else rawAtFrom112To150 i
/-- Edges 0–149. -/ def rawAtFrom0To150 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 75 then rawAtFrom0To75 i else rawAtFrom75To150 i
/-- Edges 150–158. -/ def rawAtFrom150To159 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 51, some 52), (some 53, some 54), (some 55, some 56), (some 57, some 58), (some 59,
    some 60), (some 61, some 62), (some 63, none), (some 64, some 65), (some 66, some 67)] :
    List (Option (Fin 301) × Option (Fin 301))).getD (i - 150) ((none, none))
/-- Edges 159–167. -/ def rawAtFrom159To168 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 68, some 69), (some 70, some 71), (some 72, some 73), (some 74, none), (some 75, some
    76), (some 77, some 78), (some 79, some 80), (some 81, some 82), (some 83, some 84)] : List
    (Option (Fin 301) × Option (Fin 301))).getD (i - 159) ((none, none))
/-- Edges 150–167. -/ def rawAtFrom150To168 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 159 then rawAtFrom150To159 i else rawAtFrom159To168 i
/-- Edges 168–176. -/ def rawAtFrom168To177 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 85, some 86), (some 87, none), (some 88, some 89), (some 90, some 91), (some 92, some
    93), (some 94, some 95), (some 96, some 97), (some 98, some 99), (some 100, none)] : List
    (Option (Fin 301) × Option (Fin 301))).getD (i - 168) ((none, none))
/-- Edges 177–186. -/ def rawAtFrom177To187 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 101, some 102), (some 103, some 104), (some 105, some 106), (some 107, some 108),
    (some 109, some 110), (some 111, none), (some 112, some 113), (some 114, some 115), (some
    116, some 117), (some 118, some 119)] : List (Option (Fin 301) × Option (Fin 301))).getD (i
    - 177) ((none, none))
/-- Edges 168–186. -/ def rawAtFrom168To187 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 177 then rawAtFrom168To177 i else rawAtFrom177To187 i
/-- Edges 150–186. -/ def rawAtFrom150To187 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 168 then rawAtFrom150To168 i else rawAtFrom168To187 i
/-- Edges 187–195. -/ def rawAtFrom187To196 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 120, some 121), (some 122, some 123), (some 124, none), (some 125, some 126), (some
    127, some 128), (some 129, some 130), (some 131, none), (some 132, some 133), (some 134,
    some 135)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 187) ((none, none))
/-- Edges 196–205. -/ def rawAtFrom196To206 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 136, some 137), (some 138, some 139), (some 140, some 141), (some 142, some 143),
    (some 144, none), (some 145, some 146), (some 147, some 148), (some 0, some 1), (some 2,
    some 3), (some 4, some 5)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 196)
    ((none, none))
/-- Edges 187–205. -/ def rawAtFrom187To206 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 196 then rawAtFrom187To196 i else rawAtFrom196To206 i
/-- Edges 206–214. -/ def rawAtFrom206To215 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 6, none), (some 7, some 8), (some 9, some 10), (some 11, some 12), (some 13, some 14),
    (some 15, some 16), (some 17, some 18), (some 19, none), (some 20, some 21)] : List (Option
    (Fin 301) × Option (Fin 301))).getD (i - 206) ((none, none))
/-- Edges 215–224. -/ def rawAtFrom215To225 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 22, some 23), (some 24, some 25), (some 26, some 247), (some 248, some 249), (some
    250, none), (some 251, some 252), (some 253, some 254), (some 255, some 256), (some 257,
    some 258), (some 259, some 260)] : List (Option (Fin 301) × Option (Fin 301))).getD (i -
    215) ((none, none))
/-- Edges 206–224. -/ def rawAtFrom206To225 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 215 then rawAtFrom206To215 i else rawAtFrom215To225 i
/-- Edges 187–224. -/ def rawAtFrom187To225 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 206 then rawAtFrom187To206 i else rawAtFrom206To225 i
/-- Edges 150–224. -/ def rawAtFrom150To225 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 187 then rawAtFrom150To187 i else rawAtFrom187To225 i
/-- Edges 225–233. -/ def rawAtFrom225To234 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 261, some 262), (some 263, none), (some 264, some 265), (some 266, some 267), (some
    268, some 269), (some 270, none), (some 271, some 272), (some 273, some 274), (some 275,
    some 276)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 225) ((none, none))
/-- Edges 234–243. -/ def rawAtFrom234To244 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 277, some 278), (some 279, some 280), (some 281, some 282), (some 283, none), (some
    284, some 285), (some 286, some 287), (some 288, some 289), (some 290, some 291), (some 292,
    some 293), (some 294, none)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 234)
    ((none, none))
/-- Edges 225–243. -/ def rawAtFrom225To244 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 234 then rawAtFrom225To234 i else rawAtFrom234To244 i
/-- Edges 244–252. -/ def rawAtFrom244To253 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 295, some 296), (some 297, some 298), (some 299, some 300), (some 50, none), (some 51,
    some 52), (some 53, some 54), (some 55, some 56), (some 57, some 58), (some 59, some 60)] :
    List (Option (Fin 301) × Option (Fin 301))).getD (i - 244) ((none, none))
/-- Edges 253–262. -/ def rawAtFrom253To263 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 61, some 62), (some 63, none), (some 64, some 65), (some 66, some 67), (some 68, some
    69), (some 70, some 71), (some 72, some 73), (some 74, none), (some 75, some 76), (some 77,
    some 78)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 253) ((none, none))
/-- Edges 244–262. -/ def rawAtFrom244To263 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 253 then rawAtFrom244To253 i else rawAtFrom253To263 i
/-- Edges 225–262. -/ def rawAtFrom225To263 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 244 then rawAtFrom225To244 i else rawAtFrom244To263 i
/-- Edges 263–271. -/ def rawAtFrom263To272 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 79, some 80), (some 81, some 82), (some 83, some 84), (some 85, some 86), (some 87,
    none), (some 88, some 89), (some 90, some 91), (some 92, some 93), (some 94, some 95)] :
    List (Option (Fin 301) × Option (Fin 301))).getD (i - 263) ((none, none))
/-- Edges 272–281. -/ def rawAtFrom272To282 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 96, some 97), (some 98, some 99), (some 100, none), (some 101, some 102), (some 103,
    some 104), (some 105, some 106), (some 107, some 108), (some 109, some 110), (some 111,
    none), (some 112, some 113)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 272)
    ((none, none))
/-- Edges 263–281. -/ def rawAtFrom263To282 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 272 then rawAtFrom263To272 i else rawAtFrom272To282 i
/-- Edges 282–290. -/ def rawAtFrom282To291 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 114, some 115), (some 116, some 117), (some 118, some 119), (some 120, some 121),
    (some 122, some 123), (some 124, none), (some 125, some 126), (some 127, some 128), (some
    129, some 130)] : List (Option (Fin 301) × Option (Fin 301))).getD (i - 282) ((none, none))
/-- Edges 291–300. -/ def rawAtFrom291To301 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  ([(some 131, none), (some 132, some 133), (some 134, some 135), (some 136, some 137), (some
    138, some 139), (some 140, some 141), (some 142, some 143), (some 144, none), (some 145,
    some 146), (some 147, some 148)] : List (Option (Fin 301) × Option (Fin 301))).getD (i -
    291) ((none, none))
/-- Edges 282–300. -/ def rawAtFrom282To301 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 291 then rawAtFrom282To291 i else rawAtFrom291To301 i
/-- Edges 263–300. -/ def rawAtFrom263To301 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 282 then rawAtFrom263To282 i else rawAtFrom282To301 i
/-- Edges 225–300. -/ def rawAtFrom225To301 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 263 then rawAtFrom225To263 i else rawAtFrom263To301 i
/-- Edges 150–300. -/ def rawAtFrom150To301 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 225 then rawAtFrom150To225 i else rawAtFrom225To301 i
/-- Edges 0–300. -/ def rawAtFrom0To301 (i : Nat) : Option (Fin 301) × Option (Fin 301) :=
  if i < 150 then rawAtFrom0To150 i else rawAtFrom150To301 i
/-- Look up the two partial transitions at a raw state. -/
def rawAt := rawAtFrom0To301

/-- Steps 0–10. -/ def rowAtFrom0To11 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  ([(some 0, some 1), (some 2, some 3), (some 4, some 5), (some 6, none), (some 0, some 7),
    (some 2, some 8), (some 9, some 10), (some 11, some 12), (some 13, none), (some 0, some 14),
    (some 15, some 16)] : List (Option (Fin 90) × Option (Fin 90))).getD (i - 0) ((none, none))
/-- Steps 11–21. -/ def rowAtFrom11To22 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  ([(some 17, some 18), (some 19, none), (some 20, some 21), (some 22, some 3), (some 23, some
    18), (some 24, none), (some 25, some 26), (some 27, some 28), (some 29, some 30), (some 31,
    some 32), (some 33, some 34)] : List (Option (Fin 90) × Option (Fin 90))).getD (i - 11)
    ((none, none))
/-- Steps 0–21. -/ def rowAtFrom0To22 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  if i < 11 then rowAtFrom0To11 i else rowAtFrom11To22 i
/-- Steps 22–32. -/ def rowAtFrom22To33 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  ([(some 35, some 36), (some 25, some 37), (some 38, some 39), (some 0, some 40), (some 41,
    some 42), (some 4, some 43), (some 44, none), (some 0, some 45), (some 46, some 47), (some
    0, some 48), (some 49, some 3)] : List (Option (Fin 90) × Option (Fin 90))).getD (i - 22)
    ((none, none))
/-- Steps 33–44. -/ def rowAtFrom33To45 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  ([(some 50, some 51), (some 52, none), (some 31, some 53), (some 54, some 28), (some 55, some
    56), (some 31, some 57), (some 58, some 59), (some 2, some 60), (some 61, some 62), (some
    63, none), (some 2, some 64), (some 20, some 65)] : List (Option (Fin 90) × Option (Fin
    90))).getD (i - 33) ((none, none))
/-- Steps 22–44. -/ def rowAtFrom22To45 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  if i < 33 then rowAtFrom22To33 i else rowAtFrom33To45 i
/-- Steps 0–44. -/ def rowAtFrom0To45 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  if i < 22 then rowAtFrom0To22 i else rowAtFrom22To45 i
/-- Steps 45–55. -/ def rowAtFrom45To56 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  ([(some 22, some 60), (some 66, some 62), (some 67, none), (some 2, some 68), (some 35, some
    69), (some 70, some 71), (some 27, some 72), (some 38, some 73), (some 74, some 12), (some
    75, some 43), (some 76, some 77)] : List (Option (Fin 90) × Option (Fin 90))).getD (i - 45)
    ((none, none))
/-- Steps 56–66. -/ def rowAtFrom56To67 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  ([(some 78, none), (some 49, some 60), (some 79, some 80), (some 81, none), (some 6, none),
    (some 25, some 26), (some 27, some 28), (some 29, some 30), (some 13, none), (some 33, some
    34), (some 25, some 37)] : List (Option (Fin 90) × Option (Fin 90))).getD (i - 56) ((none,
    none))
/-- Steps 45–66. -/ def rowAtFrom45To67 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  if i < 56 then rowAtFrom45To56 i else rowAtFrom56To67 i
/-- Steps 67–77. -/ def rowAtFrom67To78 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  ([(some 38, some 39), (some 6, none), (some 54, some 28), (some 0, some 40), (some 55, some
    56), (some 44, none), (some 58, some 59), (some 17, some 82), (some 83, some 84), (some 70,
    some 85), (some 86, some 87)] : List (Option (Fin 90) × Option (Fin 90))).getD (i - 67)
    ((none, none))
/-- Steps 78–89. -/ def rowAtFrom78To90 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  ([(some 88, some 89), (some 70, some 71), (some 27, some 72), (some 38, some 73), (some 27,
    some 28), (some 0, some 1), (some 11, some 12), (some 41, some 42), (some 4, some 43), (some
    44, none), (some 0, some 45), (some 46, some 47)] : List (Option (Fin 90) × Option (Fin
    90))).getD (i - 78) ((none, none))
/-- Steps 67–89. -/ def rowAtFrom67To90 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  if i < 78 then rowAtFrom67To78 i else rowAtFrom78To90 i
/-- Steps 45–89. -/ def rowAtFrom45To90 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  if i < 67 then rowAtFrom45To67 i else rowAtFrom67To90 i
/-- Steps 0–89. -/ def rowAtFrom0To90 (i : Nat) : Option (Fin 90) × Option (Fin 90) :=
  if i < 45 then rowAtFrom0To45 i else rowAtFrom45To90 i
/-- Look up the two partial transitions at a live state. -/
def rowAt := rowAtFrom0To90

/-- Initials 0–8. -/ def firstAtFrom0To9 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 0) (a)
/-- Initials 9–17. -/ def firstAtFrom9To18 (i : Nat) : Letter :=
  ([a, c, a, b, a, b, a, c, a] : List (Letter)).getD (i - 9) (a)
/-- Initials 0–17. -/ def firstAtFrom0To18 (i : Nat) : Letter :=
  if i < 9 then firstAtFrom0To9 i else firstAtFrom9To18 i
/-- Initials 18–26. -/ def firstAtFrom18To27 (i : Nat) : Letter :=
  ([b, a, a, b, a, c, a, b, a] : List (Letter)).getD (i - 18) (a)
/-- Initials 27–36. -/ def firstAtFrom27To37 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c, a, b] : List (Letter)).getD (i - 27) (a)
/-- Initials 18–36. -/ def firstAtFrom18To37 (i : Nat) : Letter :=
  if i < 27 then firstAtFrom18To27 i else firstAtFrom27To37 i
/-- Initials 0–36. -/ def firstAtFrom0To37 (i : Nat) : Letter :=
  if i < 18 then firstAtFrom0To18 i else firstAtFrom18To37 i
/-- Initials 37–45. -/ def firstAtFrom37To46 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 37) (a)
/-- Initials 46–55. -/ def firstAtFrom46To56 (i : Nat) : Letter :=
  ([a, c, a, b, a, a, b, a, c, a] : List (Letter)).getD (i - 46) (a)
/-- Initials 37–55. -/ def firstAtFrom37To56 (i : Nat) : Letter :=
  if i < 46 then firstAtFrom37To46 i else firstAtFrom46To56 i
/-- Initials 56–64. -/ def firstAtFrom56To65 (i : Nat) : Letter :=
  ([b, a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 56) (a)
/-- Initials 65–74. -/ def firstAtFrom65To75 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, c, a, b, a] : List (Letter)).getD (i - 65) (a)
/-- Initials 56–74. -/ def firstAtFrom56To75 (i : Nat) : Letter :=
  if i < 65 then firstAtFrom56To65 i else firstAtFrom65To75 i
/-- Initials 37–74. -/ def firstAtFrom37To75 (i : Nat) : Letter :=
  if i < 56 then firstAtFrom37To56 i else firstAtFrom56To75 i
/-- Initials 0–74. -/ def firstAtFrom0To75 (i : Nat) : Letter :=
  if i < 37 then firstAtFrom0To37 i else firstAtFrom37To75 i
/-- Initials 75–83. -/ def firstAtFrom75To84 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, b, a] : List (Letter)).getD (i - 75) (a)
/-- Initials 84–92. -/ def firstAtFrom84To93 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c, a] : List (Letter)).getD (i - 84) (a)
/-- Initials 75–92. -/ def firstAtFrom75To93 (i : Nat) : Letter :=
  if i < 84 then firstAtFrom75To84 i else firstAtFrom84To93 i
/-- Initials 93–101. -/ def firstAtFrom93To102 (i : Nat) : Letter :=
  ([b, a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 93) (a)
/-- Initials 102–111. -/ def firstAtFrom102To112 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, c, a, b, a] : List (Letter)).getD (i - 102) (a)
/-- Initials 93–111. -/ def firstAtFrom93To112 (i : Nat) : Letter :=
  if i < 102 then firstAtFrom93To102 i else firstAtFrom102To112 i
/-- Initials 75–111. -/ def firstAtFrom75To112 (i : Nat) : Letter :=
  if i < 93 then firstAtFrom75To93 i else firstAtFrom93To112 i
/-- Initials 112–120. -/ def firstAtFrom112To121 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, b, a] : List (Letter)).getD (i - 112) (a)
/-- Initials 121–130. -/ def firstAtFrom121To131 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c, a, b] : List (Letter)).getD (i - 121) (a)
/-- Initials 112–130. -/ def firstAtFrom112To131 (i : Nat) : Letter :=
  if i < 121 then firstAtFrom112To121 i else firstAtFrom121To131 i
/-- Initials 131–139. -/ def firstAtFrom131To140 (i : Nat) : Letter :=
  ([a, a, b, a, c, a, b, a, b] : List (Letter)).getD (i - 131) (a)
/-- Initials 140–149. -/ def firstAtFrom140To150 (i : Nat) : Letter :=
  ([a, c, a, b, a, a, b, a, c, c] : List (Letter)).getD (i - 140) (a)
/-- Initials 131–149. -/ def firstAtFrom131To150 (i : Nat) : Letter :=
  if i < 140 then firstAtFrom131To140 i else firstAtFrom140To150 i
/-- Initials 112–149. -/ def firstAtFrom112To150 (i : Nat) : Letter :=
  if i < 131 then firstAtFrom112To131 i else firstAtFrom131To150 i
/-- Initials 75–149. -/ def firstAtFrom75To150 (i : Nat) : Letter :=
  if i < 112 then firstAtFrom75To112 i else firstAtFrom112To150 i
/-- Initials 0–149. -/ def firstAtFrom0To150 (i : Nat) : Letter :=
  if i < 75 then firstAtFrom0To75 i else firstAtFrom75To150 i
/-- Initials 150–158. -/ def firstAtFrom150To159 (i : Nat) : Letter :=
  ([a, b, a, a, b, a, c, a, b] : List (Letter)).getD (i - 150) (a)
/-- Initials 159–167. -/ def firstAtFrom159To168 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 159) (a)
/-- Initials 150–167. -/ def firstAtFrom150To168 (i : Nat) : Letter :=
  if i < 159 then firstAtFrom150To159 i else firstAtFrom159To168 i
/-- Initials 168–176. -/ def firstAtFrom168To177 (i : Nat) : Letter :=
  ([a, c, a, b, a, a, b, a, c] : List (Letter)).getD (i - 168) (a)
/-- Initials 177–186. -/ def firstAtFrom177To187 (i : Nat) : Letter :=
  ([a, b, a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 177) (a)
/-- Initials 168–186. -/ def firstAtFrom168To187 (i : Nat) : Letter :=
  if i < 177 then firstAtFrom168To177 i else firstAtFrom177To187 i
/-- Initials 150–186. -/ def firstAtFrom150To187 (i : Nat) : Letter :=
  if i < 168 then firstAtFrom150To168 i else firstAtFrom168To187 i
/-- Initials 187–195. -/ def firstAtFrom187To196 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, c, a, b] : List (Letter)).getD (i - 187) (a)
/-- Initials 196–205. -/ def firstAtFrom196To206 (i : Nat) : Letter :=
  ([a, a, b, a, c, a, b, a, b, a] : List (Letter)).getD (i - 196) (a)
/-- Initials 187–205. -/ def firstAtFrom187To206 (i : Nat) : Letter :=
  if i < 196 then firstAtFrom187To196 i else firstAtFrom196To206 i
/-- Initials 206–214. -/ def firstAtFrom206To215 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c, a] : List (Letter)).getD (i - 206) (a)
/-- Initials 215–224. -/ def firstAtFrom215To225 (i : Nat) : Letter :=
  ([b, a, b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 215) (a)
/-- Initials 206–224. -/ def firstAtFrom206To225 (i : Nat) : Letter :=
  if i < 215 then firstAtFrom206To215 i else firstAtFrom215To225 i
/-- Initials 187–224. -/ def firstAtFrom187To225 (i : Nat) : Letter :=
  if i < 206 then firstAtFrom187To206 i else firstAtFrom206To225 i
/-- Initials 150–224. -/ def firstAtFrom150To225 (i : Nat) : Letter :=
  if i < 187 then firstAtFrom150To187 i else firstAtFrom187To225 i
/-- Initials 225–233. -/ def firstAtFrom225To234 (i : Nat) : Letter :=
  ([a, c, a, b, a, c, a, b, a] : List (Letter)).getD (i - 225) (a)
/-- Initials 234–243. -/ def firstAtFrom234To244 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, b, a, c] : List (Letter)).getD (i - 234) (a)
/-- Initials 225–243. -/ def firstAtFrom225To244 (i : Nat) : Letter :=
  if i < 234 then firstAtFrom225To234 i else firstAtFrom234To244 i
/-- Initials 244–252. -/ def firstAtFrom244To253 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 244) (a)
/-- Initials 253–262. -/ def firstAtFrom253To263 (i : Nat) : Letter :=
  ([a, c, a, b, a, b, a, c, a, b] : List (Letter)).getD (i - 253) (a)
/-- Initials 244–262. -/ def firstAtFrom244To263 (i : Nat) : Letter :=
  if i < 253 then firstAtFrom244To253 i else firstAtFrom253To263 i
/-- Initials 225–262. -/ def firstAtFrom225To263 (i : Nat) : Letter :=
  if i < 244 then firstAtFrom225To244 i else firstAtFrom244To263 i
/-- Initials 263–271. -/ def firstAtFrom263To272 (i : Nat) : Letter :=
  ([a, a, b, a, c, a, b, a, a] : List (Letter)).getD (i - 263) (a)
/-- Initials 272–281. -/ def firstAtFrom272To282 (i : Nat) : Letter :=
  ([b, a, c, a, b, a, b, a, c, a] : List (Letter)).getD (i - 272) (a)
/-- Initials 263–281. -/ def firstAtFrom263To282 (i : Nat) : Letter :=
  if i < 272 then firstAtFrom263To272 i else firstAtFrom272To282 i
/-- Initials 282–290. -/ def firstAtFrom282To291 (i : Nat) : Letter :=
  ([b, a, a, b, a, c, a, b, a] : List (Letter)).getD (i - 282) (a)
/-- Initials 291–300. -/ def firstAtFrom291To301 (i : Nat) : Letter :=
  ([c, a, b, a, a, b, a, c, a, b] : List (Letter)).getD (i - 291) (a)
/-- Initials 282–300. -/ def firstAtFrom282To301 (i : Nat) : Letter :=
  if i < 291 then firstAtFrom282To291 i else firstAtFrom291To301 i
/-- Initials 263–300. -/ def firstAtFrom263To301 (i : Nat) : Letter :=
  if i < 282 then firstAtFrom263To282 i else firstAtFrom282To301 i
/-- Initials 225–300. -/ def firstAtFrom225To301 (i : Nat) : Letter :=
  if i < 263 then firstAtFrom225To263 i else firstAtFrom263To301 i
/-- Initials 150–300. -/ def firstAtFrom150To301 (i : Nat) : Letter :=
  if i < 225 then firstAtFrom150To225 i else firstAtFrom225To301 i
/-- Initials 0–300. -/ def firstAtFrom0To301 (i : Nat) : Letter :=
  if i < 150 then firstAtFrom0To150 i else firstAtFrom150To301 i
/-- Look up the first letter of an indexed window. -/
def firstAt := firstAtFrom0To301

/-- Outputs 0–10. -/ def outputAtFrom0To11 (i : Nat) : Letter :=
  ([a, b, a, c, a, b, a, b, c, a, b] : List (Letter)).getD (i - 0) (a)
/-- Outputs 11–21. -/ def outputAtFrom11To22 (i : Nat) : Letter :=
  ([a, c, a, b, a, c, a, b, a, a, b] : List (Letter)).getD (i - 11) (a)
/-- Outputs 0–21. -/ def outputAtFrom0To22 (i : Nat) : Letter :=
  if i < 11 then outputAtFrom0To11 i else outputAtFrom11To22 i
/-- Outputs 22–32. -/ def outputAtFrom22To33 (i : Nat) : Letter :=
  ([a, a, a, a, b, a, c, a, b, a, b] : List (Letter)).getD (i - 22) (a)
/-- Outputs 33–44. -/ def outputAtFrom33To45 (i : Nat) : Letter :=
  ([a, c, a, b, b, a, b, b, a, c, b, a] : List (Letter)).getD (i - 33) (a)
/-- Outputs 22–44. -/ def outputAtFrom22To45 (i : Nat) : Letter :=
  if i < 33 then outputAtFrom22To33 i else outputAtFrom33To45 i
/-- Outputs 0–44. -/ def outputAtFrom0To45 (i : Nat) : Letter :=
  if i < 22 then outputAtFrom0To22 i else outputAtFrom22To45 i
/-- Outputs 45–55. -/ def outputAtFrom45To56 (i : Nat) : Letter :=
  ([b, a, c, b, a, a, b, a, b, a, a] : List (Letter)).getD (i - 45) (a)
/-- Outputs 56–66. -/ def outputAtFrom56To67 (i : Nat) : Letter :=
  ([c, b, a, c, a, b, a, c, b, c, b] : List (Letter)).getD (i - 56) (a)
/-- Outputs 45–66. -/ def outputAtFrom45To67 (i : Nat) : Letter :=
  if i < 56 then outputAtFrom45To56 i else outputAtFrom56To67 i
/-- Outputs 67–77. -/ def outputAtFrom67To78 (i : Nat) : Letter :=
  ([c, b, c, b, a, b, c, a, a, b, a] : List (Letter)).getD (i - 67) (a)
/-- Outputs 78–89. -/ def outputAtFrom78To90 (i : Nat) : Letter :=
  ([c, b, a, c, c, b, a, a, c, a, b, a] : List (Letter)).getD (i - 78) (a)
/-- Outputs 67–89. -/ def outputAtFrom67To90 (i : Nat) : Letter :=
  if i < 78 then outputAtFrom67To78 i else outputAtFrom78To90 i
/-- Outputs 45–89. -/ def outputAtFrom45To90 (i : Nat) : Letter :=
  if i < 67 then outputAtFrom45To67 i else outputAtFrom67To90 i
/-- Outputs 0–89. -/ def outputAtFrom0To90 (i : Nat) : Letter :=
  if i < 45 then outputAtFrom0To45 i else outputAtFrom45To90 i
/-- Look up the output letter of a live state. -/
def outputAt := outputAtFrom0To90

/-- Classes 0–8. -/ def projectionFrom0To9 (i : Nat) : Fin 90 :=
  ([0, 1, 2, 3, 4, 5, 6, 0, 7] : List (Fin 90)).getD (i - 0) (0)
/-- Classes 9–17. -/ def projectionFrom9To18 (i : Nat) : Fin 90 :=
  ([2, 8, 9, 10, 0, 1, 11, 12, 4] : List (Fin 90)).getD (i - 9) (0)
/-- Classes 0–17. -/ def projectionFrom0To18 (i : Nat) : Fin 90 :=
  if i < 9 then projectionFrom0To9 i else projectionFrom9To18 i
/-- Classes 18–26. -/ def projectionFrom18To27 (i : Nat) : Fin 90 :=
  ([5, 13, 0, 14, 15, 16, 0, 1, 2] : List (Fin 90)).getD (i - 18) (0)
/-- Classes 27–36. -/ def projectionFrom27To37 (i : Nat) : Fin 90 :=
  ([3, 17, 18, 19, 0, 7, 2, 8, 20, 21] : List (Fin 90)).getD (i - 27) (0)
/-- Classes 18–36. -/ def projectionFrom18To37 (i : Nat) : Fin 90 :=
  if i < 27 then projectionFrom18To27 i else projectionFrom27To37 i
/-- Classes 0–36. -/ def projectionFrom0To37 (i : Nat) : Fin 90 :=
  if i < 18 then projectionFrom0To18 i else projectionFrom18To37 i
/-- Classes 37–45. -/ def projectionFrom37To46 (i : Nat) : Fin 90 :=
  ([0, 1, 22, 3, 23, 18, 24, 0, 1] : List (Fin 90)).getD (i - 37) (0)
/-- Classes 46–55. -/ def projectionFrom46To56 (i : Nat) : Fin 90 :=
  ([2, 3, 4, 5, 6, 25, 26, 27, 28, 29] : List (Fin 90)).getD (i - 46) (0)
/-- Classes 37–55. -/ def projectionFrom37To56 (i : Nat) : Fin 90 :=
  if i < 46 then projectionFrom37To46 i else projectionFrom46To56 i
/-- Classes 56–64. -/ def projectionFrom56To65 (i : Nat) : Fin 90 :=
  ([30, 0, 1, 11, 12, 4, 5, 13, 31] : List (Fin 90)).getD (i - 56) (0)
/-- Classes 65–74. -/ def projectionFrom65To75 (i : Nat) : Fin 90 :=
  ([32, 33, 34, 0, 1, 2, 3, 35, 36, 6] : List (Fin 90)).getD (i - 65) (0)
/-- Classes 56–74. -/ def projectionFrom56To75 (i : Nat) : Fin 90 :=
  if i < 65 then projectionFrom56To65 i else projectionFrom65To75 i
/-- Classes 37–74. -/ def projectionFrom37To75 (i : Nat) : Fin 90 :=
  if i < 56 then projectionFrom37To56 i else projectionFrom56To75 i
/-- Classes 0–74. -/ def projectionFrom0To75 (i : Nat) : Fin 90 :=
  if i < 37 then projectionFrom0To37 i else projectionFrom37To75 i
/-- Classes 75–83. -/ def projectionFrom75To84 (i : Nat) : Fin 90 :=
  ([25, 37, 27, 28, 38, 39, 0, 1, 2] : List (Fin 90)).getD (i - 75) (0)
/-- Classes 84–92. -/ def projectionFrom84To93 (i : Nat) : Fin 90 :=
  ([3, 4, 5, 6, 0, 7, 2, 8, 9] : List (Fin 90)).getD (i - 84) (0)
/-- Classes 75–92. -/ def projectionFrom75To93 (i : Nat) : Fin 90 :=
  if i < 84 then projectionFrom75To84 i else projectionFrom84To93 i
/-- Classes 93–101. -/ def projectionFrom93To102 (i : Nat) : Fin 90 :=
  ([10, 0, 40, 41, 42, 4, 43, 44, 0] : List (Fin 90)).getD (i - 93) (0)
/-- Classes 102–111. -/ def projectionFrom102To112 (i : Nat) : Fin 90 :=
  ([45, 46, 47, 0, 1, 2, 3, 17, 18, 19] : List (Fin 90)).getD (i - 102) (0)
/-- Classes 93–111. -/ def projectionFrom93To112 (i : Nat) : Fin 90 :=
  if i < 102 then projectionFrom93To102 i else projectionFrom102To112 i
/-- Classes 75–111. -/ def projectionFrom75To112 (i : Nat) : Fin 90 :=
  if i < 93 then projectionFrom75To93 i else projectionFrom93To112 i
/-- Classes 112–120. -/ def projectionFrom112To121 (i : Nat) : Fin 90 :=
  ([0, 7, 2, 8, 20, 21, 0, 48, 49] : List (Fin 90)).getD (i - 112) (0)
/-- Classes 121–130. -/ def projectionFrom121To131 (i : Nat) : Fin 90 :=
  ([3, 50, 51, 52, 0, 1, 2, 3, 4, 5] : List (Fin 90)).getD (i - 121) (0)
/-- Classes 112–130. -/ def projectionFrom112To131 (i : Nat) : Fin 90 :=
  if i < 121 then projectionFrom112To121 i else projectionFrom121To131 i
/-- Classes 131–139. -/ def projectionFrom131To140 (i : Nat) : Fin 90 :=
  ([6, 31, 53, 54, 28, 9, 10, 0, 40] : List (Fin 90)).getD (i - 131) (0)
/-- Classes 140–149. -/ def projectionFrom140To150 (i : Nat) : Fin 90 :=
  ([55, 56, 4, 43, 44, 31, 57, 58, 59, 60] : List (Fin 90)).getD (i - 140) (0)
/-- Classes 131–149. -/ def projectionFrom131To150 (i : Nat) : Fin 90 :=
  if i < 140 then projectionFrom131To140 i else projectionFrom140To150 i
/-- Classes 112–149. -/ def projectionFrom112To150 (i : Nat) : Fin 90 :=
  if i < 131 then projectionFrom112To131 i else projectionFrom131To150 i
/-- Classes 75–149. -/ def projectionFrom75To150 (i : Nat) : Fin 90 :=
  if i < 112 then projectionFrom75To112 i else projectionFrom112To150 i
/-- Classes 0–149. -/ def projectionFrom0To150 (i : Nat) : Fin 90 :=
  if i < 75 then projectionFrom0To75 i else projectionFrom75To150 i
/-- Classes 150–158. -/ def projectionFrom150To159 (i : Nat) : Fin 90 :=
  ([61, 62, 63, 0, 7, 2, 64, 20, 65] : List (Fin 90)).getD (i - 150) (0)
/-- Classes 159–167. -/ def projectionFrom159To168 (i : Nat) : Fin 90 :=
  ([0, 1, 22, 60, 66, 62, 67, 0, 1] : List (Fin 90)).getD (i - 159) (0)
/-- Classes 150–167. -/ def projectionFrom150To168 (i : Nat) : Fin 90 :=
  if i < 159 then projectionFrom150To159 i else projectionFrom159To168 i
/-- Classes 168–176. -/ def projectionFrom168To177 (i : Nat) : Fin 90 :=
  ([2, 3, 4, 5, 6, 25, 26, 27, 28] : List (Fin 90)).getD (i - 168) (0)
/-- Classes 177–186. -/ def projectionFrom177To187 (i : Nat) : Fin 90 :=
  ([29, 30, 0, 1, 11, 12, 4, 5, 13, 31] : List (Fin 90)).getD (i - 177) (0)
/-- Classes 168–186. -/ def projectionFrom168To187 (i : Nat) : Fin 90 :=
  if i < 177 then projectionFrom168To177 i else projectionFrom177To187 i
/-- Classes 150–186. -/ def projectionFrom150To187 (i : Nat) : Fin 90 :=
  if i < 168 then projectionFrom150To168 i else projectionFrom168To187 i
/-- Classes 187–195. -/ def projectionFrom187To196 (i : Nat) : Fin 90 :=
  ([32, 33, 34, 0, 1, 2, 68, 35, 69] : List (Fin 90)).getD (i - 187) (0)
/-- Classes 196–205. -/ def projectionFrom196To206 (i : Nat) : Fin 90 :=
  ([6, 70, 71, 27, 72, 38, 73, 0, 1, 2] : List (Fin 90)).getD (i - 196) (0)
/-- Classes 187–205. -/ def projectionFrom187To206 (i : Nat) : Fin 90 :=
  if i < 196 then projectionFrom187To196 i else projectionFrom196To206 i
/-- Classes 206–214. -/ def projectionFrom206To215 (i : Nat) : Fin 90 :=
  ([3, 4, 5, 6, 0, 7, 2, 8, 9] : List (Fin 90)).getD (i - 206) (0)
/-- Classes 215–224. -/ def projectionFrom215To225 (i : Nat) : Fin 90 :=
  ([10, 0, 48, 74, 12, 75, 43, 44, 0, 14] : List (Fin 90)).getD (i - 215) (0)
/-- Classes 206–224. -/ def projectionFrom206To225 (i : Nat) : Fin 90 :=
  if i < 215 then projectionFrom206To215 i else projectionFrom215To225 i
/-- Classes 187–224. -/ def projectionFrom187To225 (i : Nat) : Fin 90 :=
  if i < 206 then projectionFrom187To206 i else projectionFrom206To225 i
/-- Classes 150–224. -/ def projectionFrom150To225 (i : Nat) : Fin 90 :=
  if i < 187 then projectionFrom150To187 i else projectionFrom187To225 i
/-- Classes 225–233. -/ def projectionFrom225To234 (i : Nat) : Fin 90 :=
  ([15, 16, 0, 1, 2, 60, 76, 77, 78] : List (Fin 90)).getD (i - 225) (0)
/-- Classes 234–243. -/ def projectionFrom234To244 (i : Nat) : Fin 90 :=
  ([0, 7, 2, 64, 20, 65, 0, 48, 49, 60] : List (Fin 90)).getD (i - 234) (0)
/-- Classes 225–243. -/ def projectionFrom225To244 (i : Nat) : Fin 90 :=
  if i < 234 then projectionFrom225To234 i else projectionFrom234To244 i
/-- Classes 244–252. -/ def projectionFrom244To253 (i : Nat) : Fin 90 :=
  ([79, 80, 81, 68, 17, 82, 19, 83, 84] : List (Fin 90)).getD (i - 244) (0)
/-- Classes 253–262. -/ def projectionFrom253To263 (i : Nat) : Fin 90 :=
  ([2, 64, 20, 65, 0, 1, 22, 3, 23, 18] : List (Fin 90)).getD (i - 253) (0)
/-- Classes 244–262. -/ def projectionFrom244To263 (i : Nat) : Fin 90 :=
  if i < 253 then projectionFrom244To253 i else projectionFrom253To263 i
/-- Classes 225–262. -/ def projectionFrom225To263 (i : Nat) : Fin 90 :=
  if i < 244 then projectionFrom225To244 i else projectionFrom244To263 i
/-- Classes 263–271. -/ def projectionFrom263To272 (i : Nat) : Fin 90 :=
  ([24, 0, 1, 2, 3, 4, 5, 6, 70] : List (Fin 90)).getD (i - 263) (0)
/-- Classes 272–281. -/ def projectionFrom272To282 (i : Nat) : Fin 90 :=
  ([85, 86, 87, 88, 89, 0, 1, 11, 12, 4] : List (Fin 90)).getD (i - 272) (0)
/-- Classes 263–281. -/ def projectionFrom263To282 (i : Nat) : Fin 90 :=
  if i < 272 then projectionFrom263To272 i else projectionFrom272To282 i
/-- Classes 282–290. -/ def projectionFrom282To291 (i : Nat) : Fin 90 :=
  ([5, 13, 31, 32, 33, 34, 0, 1, 2] : List (Fin 90)).getD (i - 282) (0)
/-- Classes 291–300. -/ def projectionFrom291To301 (i : Nat) : Fin 90 :=
  ([68, 35, 69, 6, 70, 71, 27, 72, 38, 73] : List (Fin 90)).getD (i - 291) (0)
/-- Classes 282–300. -/ def projectionFrom282To301 (i : Nat) : Fin 90 :=
  if i < 291 then projectionFrom282To291 i else projectionFrom291To301 i
/-- Classes 263–300. -/ def projectionFrom263To301 (i : Nat) : Fin 90 :=
  if i < 282 then projectionFrom263To282 i else projectionFrom282To301 i
/-- Classes 225–300. -/ def projectionFrom225To301 (i : Nat) : Fin 90 :=
  if i < 263 then projectionFrom225To263 i else projectionFrom263To301 i
/-- Classes 150–300. -/ def projectionFrom150To301 (i : Nat) : Fin 90 :=
  if i < 225 then projectionFrom150To225 i else projectionFrom225To301 i
/-- Classes 0–300. -/ def projectionFrom0To301 (i : Nat) : Fin 90 :=
  if i < 150 then projectionFrom0To150 i else projectionFrom150To301 i
/-- Map an indexed window to its live state. -/
def projection := projectionFrom0To301

/-- Paths 0–10. -/ def accessAtFrom0To11 (i : Nat) : List Bool :=
  ([[], [true], [true, false], [true, true], [true, false, false], [true, false, true], [true,
    true, false], [true, false, false, true], [true, false, true, true], [true, true, false,
    false], [true, true, false, true]] : List (List Bool)).getD (i - 0) ([])
/-- Paths 11–21. -/ def accessAtFrom11To22 (i : Nat) : List Bool :=
  ([[true, false, false, true, false], [true, false, false, true, true], [true, false, true,
    true, false], [true, true, false, false, true], [true, true, false, true, false], [true,
    true, false, true, true], [true, false, false, true, false, false], [true, false, false,
    true, false, true], [true, false, false, true, true, false], [true, false, true, true,
    false, false], [true, false, true, true, false, true]] : List (List Bool)).getD (i - 11)
    ([])
/-- Paths 0–21. -/ def accessAtFrom0To22 (i : Nat) : List Bool :=
  if i < 11 then accessAtFrom0To11 i else accessAtFrom11To22 i
/-- Paths 22–32. -/ def accessAtFrom22To33 (i : Nat) : List Bool :=
  ([[true, true, false, false, true, false], [true, true, false, true, false, false], [true,
    true, false, true, true, false], [true, false, false, true, false, false, false], [true,
    false, false, true, false, false, true], [true, false, false, true, false, true, false],
    [true, false, false, true, false, true, true], [true, false, false, true, true, false,
    false], [true, false, false, true, true, false, true], [true, false, true, true, false,
    false, false], [true, false, true, true, false, false, true]] : List (List Bool)).getD (i -
    22) ([])
/-- Paths 33–44. -/ def accessAtFrom33To45 (i : Nat) : List Bool :=
  ([[true, false, true, true, false, true, false], [true, false, true, true, false, true, true],
    [true, true, false, false, true, false, false], [true, true, false, false, true, false,
    true], [true, true, false, true, false, false, true], [true, true, false, true, true, false,
    false], [true, true, false, true, true, false, true], [true, false, false, true, false,
    false, false, true], [true, false, false, true, false, false, true, false], [true, false,
    false, true, false, false, true, true], [true, false, false, true, false, true, false,
    true], [true, false, false, true, false, true, true, false]] : List (List Bool)).getD (i -
    33) ([])
/-- Paths 22–44. -/ def accessAtFrom22To45 (i : Nat) : List Bool :=
  if i < 33 then accessAtFrom22To33 i else accessAtFrom33To45 i
/-- Paths 0–44. -/ def accessAtFrom0To45 (i : Nat) : List Bool :=
  if i < 22 then accessAtFrom0To22 i else accessAtFrom22To45 i
/-- Paths 45–55. -/ def accessAtFrom45To56 (i : Nat) : List Bool :=
  ([[true, false, false, true, true, false, false, true], [true, false, false, true, true,
    false, true, false], [true, false, false, true, true, false, true, true], [true, false,
    true, true, false, false, false, true], [true, false, true, true, false, false, true,
    false], [true, false, true, true, false, true, false, false], [true, false, true, true,
    false, true, false, true], [true, false, true, true, false, true, true, false], [true, true,
    false, false, true, false, false, true], [true, true, false, false, true, false, true,
    false], [true, true, false, true, false, false, true, false]] : List (List Bool)).getD (i -
    45) ([])
/-- Paths 56–66. -/ def accessAtFrom56To67 (i : Nat) : List Bool :=
  ([[true, true, false, true, false, false, true, true], [true, true, false, true, true, false,
    false, true], [true, true, false, true, true, false, true, false], [true, true, false, true,
    true, false, true, true], [true, false, false, true, false, false, false, true, true],
    [true, false, false, true, false, false, true, false, false], [true, false, false, true,
    false, false, true, false, true], [true, false, false, true, false, false, true, true,
    false], [true, false, false, true, false, true, false, true, true], [true, false, false,
    true, false, true, true, false, true], [true, false, false, true, true, false, true, false,
    false]] : List (List Bool)).getD (i - 56) ([])
/-- Paths 45–66. -/ def accessAtFrom45To67 (i : Nat) : List Bool :=
  if i < 56 then accessAtFrom45To56 i else accessAtFrom56To67 i
/-- Paths 67–77. -/ def accessAtFrom67To78 (i : Nat) : List Bool :=
  ([[true, false, false, true, true, false, true, true, false], [true, false, true, true, false,
    false, false, true, true], [true, false, true, true, false, false, true, false, true],
    [true, false, true, true, false, true, false, false, false], [true, false, true, true,
    false, true, false, false, true], [true, false, true, true, false, true, false, true, true],
    [true, false, true, true, false, true, true, false, true], [true, true, false, false, true,
    false, false, true, false], [true, true, false, false, true, false, true, false, false],
    [true, true, false, true, false, false, true, false, false], [true, true, false, true,
    false, false, true, false, true]] : List (List Bool)).getD (i - 67) ([])
/-- Paths 78–89. -/ def accessAtFrom78To90 (i : Nat) : List Bool :=
  ([[true, true, false, true, false, false, true, true, false], [true, true, false, true, true,
    false, true, false, false], [true, true, false, true, true, false, true, false, true],
    [true, true, false, true, true, false, true, true, false], [true, true, false, false, true,
    false, false, true, false, true], [true, true, false, false, true, false, true, false,
    false, false], [true, true, false, false, true, false, true, false, false, true], [true,
    true, false, true, false, false, true, false, false, true], [true, true, false, true, false,
    false, true, false, true, false], [true, true, false, true, false, false, true, false, true,
    true], [true, true, false, true, false, false, true, true, false, false], [true, true,
    false, true, false, false, true, true, false, true]] : List (List Bool)).getD (i - 78) ([])
/-- Paths 67–89. -/ def accessAtFrom67To90 (i : Nat) : List Bool :=
  if i < 78 then accessAtFrom67To78 i else accessAtFrom78To90 i
/-- Paths 45–89. -/ def accessAtFrom45To90 (i : Nat) : List Bool :=
  if i < 67 then accessAtFrom45To67 i else accessAtFrom67To90 i
/-- Paths 0–89. -/ def accessAtFrom0To90 (i : Nat) : List Bool :=
  if i < 45 then accessAtFrom0To45 i else accessAtFrom45To90 i
/-- Choose an access word for an indexed live state. -/
def accessAt := accessAtFrom0To90

/-- The partial machine for this shift, with the start state, transitions and output table. -/
def machine : Machine 90 where
  start := 0
  step q b := if b then (rowAt q.val).2 else (rowAt q.val).1
  output q := outputAt q.val

/-- Window data for the consistency checks, including the map to the smaller machine. -/
def data : Windows 301 90 where
  machine := machine
  start := 0
  step q b := if b then (rawAt q.val).2 else (rawAt q.val).1
  word q := windowAt q.val
  first q := firstAt q.val
  project q := projection q.val
  depth := 9

/-- Reach a live state or reach the undefined state by reading three ones. -/
def access : Option (Fin 90) → List Bool
  | none => [true, true, true]
  | some q => accessAt q.val

/-- Distinguishing suffixes used to encode each state by its responses. -/
def tests : List (List Bool) :=
  [[true, false, false, false, true, true], [], [true], [false, true], [false, false, true,
    true], [false, true, true], [true, true], [false, false, false, true, true], [false, true,
    false, false, false, true, true], [false], [true, false, false, false], [false, false,
    false], [false, true, false, false, false]]

/-- Recover a state from the code of its responses to the test suffixes. -/
def recover (tag : Nat) : Option (Fin 90) :=
  (([(22544295, 0), (22532027, 1), (22413223, 2), (21352332, 3), (22544293, 4), (22532026, 5),
    (22478757, 6), (22499259, 7), (38113164, 8), (22544294, 9), (22499258, 10), (22412711, 11),
    (21351820, 12), (23527077, 13), (39292859, 14), (39189927, 15), (38112652, 16), (22542245,
    17), (22531002, 18), (22476709, 19), (22543270, 20), (26692538, 21), (23461543, 22),
    (23590821, 23), (23525029, 24), (22536103, 25), (22499195, 26), (22409127, 27), (38113228,
    28), (22536102, 29), (22499194, 30), (22540199, 31), (39292923, 32), (39185767, 33),
    (38112716, 34), (22543269, 35), (26725306, 36), (26691451, 37), (22535078, 38), (26692474,
    39), (22531995, 40), (22674839, 41), (21876108, 42), (22532010, 43), (23527093, 44),
    (39292827, 45), (39452055, 46), (38636940, 47), (22532011, 48), (23461559, 49), (23852949,
    50), (22530986, 51), (23525045, 52), (22499323, 53), (22409063, 54), (22666583, 55),
    (21876044, 56), (39292891, 57), (39447895, 58), (38637004, 59), (21352324, 60), (22542249,
    61), (22530998, 62), (22476717, 63), (38113160, 64), (26692542, 65), (23590825, 66),
    (23525037, 67), (21352328, 68), (26725310, 69), (22536107, 70), (26691447, 71), (38113224,
    72), (26692478, 73), (22412727, 74), (22806421, 75), (22804377, 76), (23055254, 77),
    (22738845, 78), (23852953, 79), (22530982, 80), (23525053, 81), (22531006, 82), (22544299,
    83), (22499255, 84), (22499191, 85), (22409135, 86), (38113220, 87), (22536106, 88),
    (22499190, 89)] : List (Nat × Fin 90)).find? (fun p => p.1 == tag)).map Prod.snd

/-- The access word and the response decoder both return the intended state. -/
abbrev tailOK (q : Option (Fin 90)) :=
  run machine (some machine.start) (access q) = q ∧ recover (signature machine q tests) = q

/-- Test the raw window indexed by a natural number reduced modulo the window count. -/
abbrev rawTest (i : Nat) := RowOK data 149 (Fin.ofNat 301 i)
/-- Test the live state indexed by a natural number reduced modulo the live count. -/
abbrev tailTest (i : Nat) := tailOK (some (Fin.ofNat 90 i))

end Tribonacci.Shift149
