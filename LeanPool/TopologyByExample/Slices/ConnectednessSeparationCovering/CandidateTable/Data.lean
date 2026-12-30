/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.Sparse

/-! # Candidate profiles and topological clauses -/

open TopologyByExample.Slices TopologyByExample.Slices.Sparse
public section
namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
@[expose] section
/-- Chunk 0 of `rowValue` covering candidate indices `0` to `127`. -/
def rowValueChunk0 (i : Fin 1467) : Nat := (if i.val < 64 then (if i.val < 32 then (if i.val < 16
    then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else
    134217728) else (if i.val < 3 then 671088640 else 939524096)) else (if i.val < 6 then (if i.val
    < 5 then 8192 else 134225920) else (if i.val < 7 then 671096832 else 939532288))) else (if
    i.val < 12 then (if i.val < 10 then (if i.val < 9 then 24576 else 134242304) else (if i.val <
    11 then 671113216 else 939548672)) else (if i.val < 14 then (if i.val < 13 then 57344 else
    134275072) else (if i.val < 15 then 671145984 else 939581440)))) else (if i.val < 24 then (if
    i.val < 20 then (if i.val < 18 then (if i.val < 17 then 1024 else 134218752) else (if i.val <
    19 then 671089664 else 939525120)) else (if i.val < 22 then (if i.val < 21 then 263168 else
    134480896) else (if i.val < 23 then 671351808 else 939787264))) else (if i.val < 28 then (if
    i.val < 26 then (if i.val < 25 then 9216 else 134226944) else (if i.val < 27 then 671097856
    else 939533312)) else (if i.val < 30 then (if i.val < 29 then 271360 else 134489088) else (if
    i.val < 31 then 671360000 else 939795456))))) else (if i.val < 48 then (if i.val < 40 then (if
    i.val < 36 then (if i.val < 34 then (if i.val < 33 then 3072 else 134220800) else (if i.val <
    35 then 671091712 else 939527168)) else (if i.val < 38 then (if i.val < 37 then 265216 else
    134482944) else (if i.val < 39 then 671353856 else 939789312))) else (if i.val < 44 then (if
    i.val < 42 then (if i.val < 41 then 11264 else 134228992) else (if i.val < 43 then 671099904
    else 939535360)) else (if i.val < 46 then (if i.val < 45 then 273408 else 134491136) else (if
    i.val < 47 then 671362048 else 939797504)))) else (if i.val < 56 then (if i.val < 52 then (if
    i.val < 50 then (if i.val < 49 then 27648 else 134245376) else (if i.val < 51 then 671116288
    else 939551744)) else (if i.val < 54 then (if i.val < 53 then 289792 else 134507520) else (if
    i.val < 55 then 671378432 else 939813888))) else (if i.val < 60 then (if i.val < 58 then (if
    i.val < 57 then 60416 else 134278144) else (if i.val < 59 then 671149056 else 939584512)) else
    (if i.val < 62 then (if i.val < 61 then 322560 else 134540288) else (if i.val < 63 then
    671411200 else 939846656)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then
    (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 7168 else 134224896) else (if i.val
    < 67 then 671095808 else 939531264)) else (if i.val < 70 then (if i.val < 69 then 269312 else
    134487040) else (if i.val < 71 then 671357952 else 939793408))) else (if i.val < 76 then (if
    i.val < 74 then (if i.val < 73 then 15360 else 134233088) else (if i.val < 75 then 671104000
    else 939539456)) else (if i.val < 78 then (if i.val < 77 then 277504 else 134495232) else (if
    i.val < 79 then 671366144 else 939801600)))) else (if i.val < 88 then (if i.val < 84 then (if
    i.val < 82 then (if i.val < 81 then 31744 else 134249472) else (if i.val < 83 then 671120384
    else 939555840)) else (if i.val < 86 then (if i.val < 85 then 293888 else 134511616) else (if
    i.val < 87 then 671382528 else 939817984))) else (if i.val < 92 then (if i.val < 90 then (if
    i.val < 89 then 64512 else 134282240) else (if i.val < 91 then 671153152 else 939588608)) else
    (if i.val < 94 then (if i.val < 93 then 326656 else 134544384) else (if i.val < 95 then
    671415296 else 939850752))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100
    then (if i.val < 98 then (if i.val < 97 then 128 else 134217856) else (if i.val < 99 then
    671088768 else 939524224)) else (if i.val < 102 then (if i.val < 101 then 8320 else 134226048)
    else (if i.val < 103 then 671096960 else 939532416))) else (if i.val < 108 then (if i.val < 106
    then (if i.val < 105 then 24704 else 134242432) else (if i.val < 107 then 671113344 else
    939548800)) else (if i.val < 110 then (if i.val < 109 then 57472 else 134275200) else (if i.val
    < 111 then 671146112 else 939581568)))) else (if i.val < 120 then (if i.val < 116 then (if
    i.val < 114 then (if i.val < 113 then 1152 else 134218880) else (if i.val < 115 then 671089792
    else 939525248)) else (if i.val < 118 then (if i.val < 117 then 9344 else 134227072) else (if
    i.val < 119 then 671097984 else 939533440))) else (if i.val < 124 then (if i.val < 122 then (if
    i.val < 121 then 3200 else 134220928) else (if i.val < 123 then 671091840 else 939527296)) else
    (if i.val < 126 then (if i.val < 125 then 265344 else 134483072) else (if i.val < 127 then
    939789440 else 11392)))))))
/-- Chunk 1 of `rowValue` covering candidate indices `128` to `255`. -/
def rowValueChunk1 (i : Fin 1467) : Nat := (if i.val < 192 then (if i.val < 160 then (if i.val <
    144 then (if i.val < 136 then (if i.val < 132 then (if i.val < 130 then (if i.val < 129 then
    134229120 else 671100032) else (if i.val < 131 then 939535488 else 273536)) else (if i.val <
    134 then (if i.val < 133 then 134491264 else 939797632) else (if i.val < 135 then 27776 else
    134245504))) else (if i.val < 140 then (if i.val < 138 then (if i.val < 137 then 671116416 else
    939551872) else (if i.val < 139 then 289920 else 134507648)) else (if i.val < 142 then (if
    i.val < 141 then 939814016 else 7296) else (if i.val < 143 then 134225024 else 671095936))))
    else (if i.val < 152 then (if i.val < 148 then (if i.val < 146 then (if i.val < 145 then
    939531392 else 269440) else (if i.val < 147 then 134487168 else 939793536)) else (if i.val <
    150 then (if i.val < 149 then 15488 else 134233216) else (if i.val < 151 then 671104128 else
    939539584))) else (if i.val < 156 then (if i.val < 154 then (if i.val < 153 then 277632 else
    134495360) else (if i.val < 155 then 939801728 else 31872)) else (if i.val < 158 then (if i.val
    < 157 then 134249600 else 671120512) else (if i.val < 159 then 939555968 else 294016))))) else
    (if i.val < 176 then (if i.val < 168 then (if i.val < 164 then (if i.val < 162 then (if i.val <
    161 then 134511744 else 939818112) else (if i.val < 163 then 64640 else 134282368)) else (if
    i.val < 166 then (if i.val < 165 then 671153280 else 939588736) else (if i.val < 167 then
    326784 else 134544512))) else (if i.val < 172 then (if i.val < 170 then (if i.val < 169 then
    939850880 else 384) else (if i.val < 171 then 134218112 else 671089024)) else (if i.val < 174
    then (if i.val < 173 then 939524480 else 8576) else (if i.val < 175 then 134226304 else
    671097216)))) else (if i.val < 184 then (if i.val < 180 then (if i.val < 178 then (if i.val <
    177 then 939532672 else 24960) else (if i.val < 179 then 134242688 else 671113600)) else (if
    i.val < 182 then (if i.val < 181 then 939549056 else 57728) else (if i.val < 183 then 134275456
    else 671146368))) else (if i.val < 188 then (if i.val < 186 then (if i.val < 185 then 939581824
    else 1408) else (if i.val < 187 then 134219136 else 671090048)) else (if i.val < 190 then (if
    i.val < 189 then 939525504 else 9600) else (if i.val < 191 then 134227328 else 671098240))))))
    else (if i.val < 224 then (if i.val < 208 then (if i.val < 200 then (if i.val < 196 then (if
    i.val < 194 then (if i.val < 193 then 939533696 else 3456) else (if i.val < 195 then 134221184
    else 671092096)) else (if i.val < 198 then (if i.val < 197 then 939527552 else 265600) else (if
    i.val < 199 then 134483328 else 939789696))) else (if i.val < 204 then (if i.val < 202 then (if
    i.val < 201 then 11648 else 134229376) else (if i.val < 203 then 671100288 else 939535744))
    else (if i.val < 206 then (if i.val < 205 then 273792 else 134491520) else (if i.val < 207 then
    939797888 else 28032)))) else (if i.val < 216 then (if i.val < 212 then (if i.val < 210 then
    (if i.val < 209 then 134245760 else 671116672) else (if i.val < 211 then 939552128 else
    290176)) else (if i.val < 214 then (if i.val < 213 then 134507904 else 939814272) else (if
    i.val < 215 then 939879808 else 7552))) else (if i.val < 220 then (if i.val < 218 then (if
    i.val < 217 then 134225280 else 671096192) else (if i.val < 219 then 939531648 else 269696))
    else (if i.val < 222 then (if i.val < 221 then 134487424 else 939793792) else (if i.val < 223
    then 15744 else 134233472))))) else (if i.val < 240 then (if i.val < 232 then (if i.val < 228
    then (if i.val < 226 then (if i.val < 225 then 671104384 else 939539840) else (if i.val < 227
    then 277888 else 134495616)) else (if i.val < 230 then (if i.val < 229 then 939801984 else
    32128) else (if i.val < 231 then 134249856 else 671120768))) else (if i.val < 236 then (if
    i.val < 234 then (if i.val < 233 then 939556224 else 294272) else (if i.val < 235 then
    134512000 else 939818368)) else (if i.val < 238 then (if i.val < 237 then 64896 else 134282624)
    else (if i.val < 239 then 671153536 else 939588992)))) else (if i.val < 248 then (if i.val <
    244 then (if i.val < 242 then (if i.val < 241 then 327040 else 134544768) else (if i.val < 243
    then 939851136 else 32)) else (if i.val < 246 then (if i.val < 245 then 134217760 else 8224)
    else (if i.val < 247 then 134225952 else 24608))) else (if i.val < 252 then (if i.val < 250
    then (if i.val < 249 then 134242336 else 57376) else (if i.val < 251 then 134275104 else 1056))
    else (if i.val < 254 then (if i.val < 253 then 134218784 else 263200) else (if i.val < 255 then
    134480928 else 9248)))))))
/-- Chunk 2 of `rowValue` covering candidate indices `256` to `383`. -/
def rowValueChunk2 (i : Fin 1467) : Nat := (if i.val < 320 then (if i.val < 288 then (if i.val <
    272 then (if i.val < 264 then (if i.val < 260 then (if i.val < 258 then (if i.val < 257 then
    134226976 else 271392) else (if i.val < 259 then 134489120 else 3104)) else (if i.val < 262
    then (if i.val < 261 then 134220832 else 265248) else (if i.val < 263 then 134482976 else
    11296))) else (if i.val < 268 then (if i.val < 266 then (if i.val < 265 then 134229024 else
    273440) else (if i.val < 267 then 134491168 else 27680)) else (if i.val < 270 then (if i.val <
    269 then 134245408 else 289824) else (if i.val < 271 then 134507552 else 7200)))) else (if
    i.val < 280 then (if i.val < 276 then (if i.val < 274 then (if i.val < 273 then 134224928 else
    269344) else (if i.val < 275 then 134487072 else 15392)) else (if i.val < 278 then (if i.val <
    277 then 134233120 else 277536) else (if i.val < 279 then 134495264 else 31776))) else (if
    i.val < 284 then (if i.val < 282 then (if i.val < 281 then 134249504 else 293920) else (if
    i.val < 283 then 134511648 else 64544)) else (if i.val < 286 then (if i.val < 285 then
    134282272 else 326688) else (if i.val < 287 then 134544416 else 96))))) else (if i.val < 304
    then (if i.val < 296 then (if i.val < 292 then (if i.val < 290 then (if i.val < 289 then
    134217824 else 4194400) else (if i.val < 291 then 138412128 else 8288)) else (if i.val < 294
    then (if i.val < 293 then 134226016 else 24672) else (if i.val < 295 then 134242400 else
    57440))) else (if i.val < 300 then (if i.val < 298 then (if i.val < 297 then 134275168 else
    1120) else (if i.val < 299 then 134218848 else 9312)) else (if i.val < 302 then (if i.val < 301
    then 134227040 else 3168) else (if i.val < 303 then 134220896 else 11360)))) else (if i.val <
    312 then (if i.val < 308 then (if i.val < 306 then (if i.val < 305 then 134229088 else 27744)
    else (if i.val < 307 then 134245472 else 7264)) else (if i.val < 310 then (if i.val < 309 then
    134224992 else 15456) else (if i.val < 311 then 134233184 else 31840))) else (if i.val < 316
    then (if i.val < 314 then (if i.val < 313 then 134249568 else 64608) else (if i.val < 315 then
    134282336 else 224)) else (if i.val < 318 then (if i.val < 317 then 134217952 else 671088864)
    else (if i.val < 319 then 939524320 else 4194528)))))) else (if i.val < 352 then (if i.val <
    336 then (if i.val < 328 then (if i.val < 324 then (if i.val < 322 then (if i.val < 321 then
    138412256 else 675283168) else (if i.val < 323 then 943718624 else 8416)) else (if i.val < 326
    then (if i.val < 325 then 134226144 else 671097056) else (if i.val < 327 then 939532512 else
    24800))) else (if i.val < 332 then (if i.val < 330 then (if i.val < 329 then 134242528 else
    671113440) else (if i.val < 331 then 939548896 else 57568)) else (if i.val < 334 then (if i.val
    < 333 then 134275296 else 671146208) else (if i.val < 335 then 939581664 else 1248)))) else (if
    i.val < 344 then (if i.val < 340 then (if i.val < 338 then (if i.val < 337 then 134218976 else
    671089888) else (if i.val < 339 then 939525344 else 9440)) else (if i.val < 342 then (if i.val
    < 341 then 134227168 else 671098080) else (if i.val < 343 then 939533536 else 3296))) else (if
    i.val < 348 then (if i.val < 346 then (if i.val < 345 then 134221024 else 671091936) else (if
    i.val < 347 then 939527392 else 11488)) else (if i.val < 350 then (if i.val < 349 then
    134229216 else 671100128) else (if i.val < 351 then 939535584 else 27872))))) else (if i.val <
    368 then (if i.val < 360 then (if i.val < 356 then (if i.val < 354 then (if i.val < 353 then
    134245600 else 671116512) else (if i.val < 355 then 939551968 else 7392)) else (if i.val < 358
    then (if i.val < 357 then 134225120 else 671096032) else (if i.val < 359 then 939531488 else
    15584))) else (if i.val < 364 then (if i.val < 362 then (if i.val < 361 then 134233312 else
    671104224) else (if i.val < 363 then 939539680 else 31968)) else (if i.val < 366 then (if i.val
    < 365 then 134249696 else 671120608) else (if i.val < 367 then 939556064 else 64736)))) else
    (if i.val < 376 then (if i.val < 372 then (if i.val < 370 then (if i.val < 369 then 134282464
    else 671153376) else (if i.val < 371 then 939588832 else 480)) else (if i.val < 374 then (if
    i.val < 373 then 134218208 else 671089120) else (if i.val < 375 then 939524576 else 4194784)))
    else (if i.val < 380 then (if i.val < 378 then (if i.val < 377 then 138412512 else 675283424)
    else (if i.val < 379 then 943718880 else 8672)) else (if i.val < 382 then (if i.val < 381 then
    134226400 else 671097312) else (if i.val < 383 then 939532768 else 25056)))))))
/-- Chunk 3 of `rowValue` covering candidate indices `384` to `511`. -/
def rowValueChunk3 (i : Fin 1467) : Nat := (if i.val < 448 then (if i.val < 416 then (if i.val <
    400 then (if i.val < 392 then (if i.val < 388 then (if i.val < 386 then (if i.val < 385 then
    134242784 else 671113696) else (if i.val < 387 then 939549152 else 57824)) else (if i.val < 390
    then (if i.val < 389 then 134275552 else 671146464) else (if i.val < 391 then 939581920 else
    1504))) else (if i.val < 396 then (if i.val < 394 then (if i.val < 393 then 134219232 else
    671090144) else (if i.val < 395 then 939525600 else 9696)) else (if i.val < 398 then (if i.val
    < 397 then 134227424 else 671098336) else (if i.val < 399 then 939533792 else 3552)))) else (if
    i.val < 408 then (if i.val < 404 then (if i.val < 402 then (if i.val < 401 then 134221280 else
    671092192) else (if i.val < 403 then 939527648 else 11744)) else (if i.val < 406 then (if i.val
    < 405 then 134229472 else 671100384) else (if i.val < 407 then 939535840 else 28128))) else (if
    i.val < 412 then (if i.val < 410 then (if i.val < 409 then 134245856 else 671116768) else (if
    i.val < 411 then 939552224 else 7648)) else (if i.val < 414 then (if i.val < 413 then 134225376
    else 671096288) else (if i.val < 415 then 939531744 else 15840))))) else (if i.val < 432 then
    (if i.val < 424 then (if i.val < 420 then (if i.val < 418 then (if i.val < 417 then 134233568
    else 671104480) else (if i.val < 419 then 939539936 else 32224)) else (if i.val < 422 then (if
    i.val < 421 then 134249952 else 671120864) else (if i.val < 423 then 939556320 else 64992)))
    else (if i.val < 428 then (if i.val < 426 then (if i.val < 425 then 134282720 else 671153632)
    else (if i.val < 427 then 939589088 else 134218720)) else (if i.val < 430 then (if i.val < 429
    then 671089632 else 939525088) else (if i.val < 431 then 138413024 else 675283936)))) else (if
    i.val < 440 then (if i.val < 436 then (if i.val < 434 then (if i.val < 433 then 943719392 else
    134226912) else (if i.val < 435 then 671097824 else 939533280)) else (if i.val < 438 then (if
    i.val < 437 then 134243296 else 671114208) else (if i.val < 439 then 939549664 else
    675308512))) else (if i.val < 444 then (if i.val < 442 then (if i.val < 441 then 943743968 else
    134276064) else (if i.val < 443 then 671146976 else 939582432)) else (if i.val < 446 then (if
    i.val < 445 then 675341280 else 943776736) else (if i.val < 447 then 134219744 else
    671090656)))))) else (if i.val < 480 then (if i.val < 464 then (if i.val < 456 then (if i.val <
    452 then (if i.val < 450 then (if i.val < 449 then 939526112 else 134227936) else (if i.val <
    451 then 671098848 else 939534304)) else (if i.val < 454 then (if i.val < 453 then 134221792
    else 671092704) else (if i.val < 455 then 939528160 else 134229984))) else (if i.val < 460 then
    (if i.val < 458 then (if i.val < 457 then 671100896 else 939536352) else (if i.val < 459 then
    134246368 else 671117280)) else (if i.val < 462 then (if i.val < 461 then 939552736 else
    944009184) else (if i.val < 463 then 944074720 else 944205792)))) else (if i.val < 472 then (if
    i.val < 468 then (if i.val < 466 then (if i.val < 465 then 134225888 else 671096800) else (if
    i.val < 467 then 939532256 else 134234080)) else (if i.val < 470 then (if i.val < 469 then
    671104992 else 939540448) else (if i.val < 471 then 134250464 else 671121376))) else (if i.val
    < 476 then (if i.val < 474 then (if i.val < 473 then 939556832 else 134283232) else (if i.val <
    475 then 671154144 else 939589600)) else (if i.val < 478 then (if i.val < 477 then 944046048
    else 1) else (if i.val < 479 then 134217729 else 671088641))))) else (if i.val < 496 then (if
    i.val < 488 then (if i.val < 484 then (if i.val < 482 then (if i.val < 481 then 939524097 else
    8388609) else (if i.val < 483 then 142606337 else 679477249)) else (if i.val < 486 then (if
    i.val < 485 then 947912705 else 8193) else (if i.val < 487 then 134225921 else 671096833)))
    else (if i.val < 492 then (if i.val < 490 then (if i.val < 489 then 939532289 else 8396801)
    else (if i.val < 491 then 142614529 else 679485441)) else (if i.val < 494 then (if i.val < 493
    then 947920897 else 24577) else (if i.val < 495 then 134242305 else 671113217)))) else (if
    i.val < 504 then (if i.val < 500 then (if i.val < 498 then (if i.val < 497 then 939548673 else
    8413185) else (if i.val < 499 then 142630913 else 679501825)) else (if i.val < 502 then (if
    i.val < 501 then 947937281 else 57345) else (if i.val < 503 then 134275073 else 671145985)))
    else (if i.val < 508 then (if i.val < 506 then (if i.val < 505 then 939581441 else 1025) else
    (if i.val < 507 then 134218753 else 671089665)) else (if i.val < 510 then (if i.val < 509 then
    939525121 else 8389633) else (if i.val < 511 then 142607361 else 679478273)))))))
/-- Chunk 4 of `rowValue` covering candidate indices `512` to `639`. -/
def rowValueChunk4 (i : Fin 1467) : Nat := (if i.val < 576 then (if i.val < 544 then (if i.val <
    528 then (if i.val < 520 then (if i.val < 516 then (if i.val < 514 then (if i.val < 513 then
    263169 else 134480897) else (if i.val < 515 then 671351809 else 939787265)) else (if i.val <
    518 then (if i.val < 517 then 8651777 else 142869505) else (if i.val < 519 then 679740417 else
    948175873))) else (if i.val < 524 then (if i.val < 522 then (if i.val < 521 then 197633 else
    134415361) else (if i.val < 523 then 671286273 else 939721729)) else (if i.val < 526 then (if
    i.val < 525 then 459777 else 134677505) else (if i.val < 527 then 671548417 else 939983873))))
    else (if i.val < 536 then (if i.val < 532 then (if i.val < 530 then (if i.val < 529 then
    8848385 else 143066113) else (if i.val < 531 then 948372481 else 9217)) else (if i.val < 534
    then (if i.val < 533 then 134226945 else 671097857) else (if i.val < 535 then 939533313 else
    271361))) else (if i.val < 540 then (if i.val < 538 then (if i.val < 537 then 134489089 else
    671360001) else (if i.val < 539 then 939795457 else 8659969)) else (if i.val < 542 then (if
    i.val < 541 then 142877697 else 679748609) else (if i.val < 543 then 948184065 else 3073)))))
    else (if i.val < 560 then (if i.val < 552 then (if i.val < 548 then (if i.val < 546 then (if
    i.val < 545 then 134220801 else 671091713) else (if i.val < 547 then 939527169 else 265217))
    else (if i.val < 550 then (if i.val < 549 then 134482945 else 671353857) else (if i.val < 551
    then 939789313 else 8653825))) else (if i.val < 556 then (if i.val < 554 then (if i.val < 553
    then 142871553 else 679742465) else (if i.val < 555 then 948177921 else 11265)) else (if i.val
    < 558 then (if i.val < 557 then 134228993 else 671099905) else (if i.val < 559 then 939535361
    else 273409)))) else (if i.val < 568 then (if i.val < 564 then (if i.val < 562 then (if i.val <
    561 then 134491137 else 671362049) else (if i.val < 563 then 939797505 else 8662017)) else (if
    i.val < 566 then (if i.val < 565 then 142879745 else 679750657) else (if i.val < 567 then
    948186113 else 27649))) else (if i.val < 572 then (if i.val < 570 then (if i.val < 569 then
    134245377 else 671116289) else (if i.val < 571 then 939551745 else 289793)) else (if i.val <
    574 then (if i.val < 573 then 134507521 else 671378433) else (if i.val < 575 then 939813889
    else 8678401)))))) else (if i.val < 608 then (if i.val < 592 then (if i.val < 584 then (if
    i.val < 580 then (if i.val < 578 then (if i.val < 577 then 142896129 else 679767041) else (if
    i.val < 579 then 948202497 else 486401)) else (if i.val < 582 then (if i.val < 581 then
    134704129 else 940010497) else (if i.val < 583 then 8875009 else 143092737))) else (if i.val <
    588 then (if i.val < 586 then (if i.val < 585 then 948399105 else 60417) else (if i.val < 587
    then 134278145 else 671149057)) else (if i.val < 590 then (if i.val < 589 then 939584513 else
    322561) else (if i.val < 591 then 134540289 else 671411201)))) else (if i.val < 600 then (if
    i.val < 596 then (if i.val < 594 then (if i.val < 593 then 939846657 else 7169) else (if i.val
    < 595 then 134224897 else 671095809)) else (if i.val < 598 then (if i.val < 597 then 939531265
    else 269313) else (if i.val < 599 then 134487041 else 671357953))) else (if i.val < 604 then
    (if i.val < 602 then (if i.val < 601 then 939793409 else 15361) else (if i.val < 603 then
    134233089 else 671104001)) else (if i.val < 606 then (if i.val < 605 then 939539457 else
    277505) else (if i.val < 607 then 134495233 else 671366145))))) else (if i.val < 624 then (if
    i.val < 616 then (if i.val < 612 then (if i.val < 610 then (if i.val < 609 then 939801601 else
    31745) else (if i.val < 611 then 134249473 else 671120385)) else (if i.val < 614 then (if i.val
    < 613 then 939555841 else 293889) else (if i.val < 615 then 134511617 else 671382529))) else
    (if i.val < 620 then (if i.val < 618 then (if i.val < 617 then 939817985 else 64513) else (if
    i.val < 619 then 134282241 else 671153153)) else (if i.val < 622 then (if i.val < 621 then
    939588609 else 326657) else (if i.val < 623 then 134544385 else 671415297)))) else (if i.val <
    632 then (if i.val < 628 then (if i.val < 626 then (if i.val < 625 then 939850753 else 129)
    else (if i.val < 627 then 134217857 else 671088769)) else (if i.val < 630 then (if i.val < 629
    then 939524225 else 8388737) else (if i.val < 631 then 142606465 else 679477377))) else (if
    i.val < 636 then (if i.val < 634 then (if i.val < 633 then 947912833 else 8321) else (if i.val
    < 635 then 134226049 else 671096961)) else (if i.val < 638 then (if i.val < 637 then 939532417
    else 8396929) else (if i.val < 639 then 142614657 else 679485569)))))))
/-- Chunk 5 of `rowValue` covering candidate indices `640` to `767`. -/
def rowValueChunk5 (i : Fin 1467) : Nat := (if i.val < 704 then (if i.val < 672 then (if i.val <
    656 then (if i.val < 648 then (if i.val < 644 then (if i.val < 642 then (if i.val < 641 then
    947921025 else 24705) else (if i.val < 643 then 134242433 else 671113345)) else (if i.val < 646
    then (if i.val < 645 then 939548801 else 8413313) else (if i.val < 647 then 142631041 else
    679501953))) else (if i.val < 652 then (if i.val < 650 then (if i.val < 649 then 947937409 else
    57473) else (if i.val < 651 then 134275201 else 671146113)) else (if i.val < 654 then (if i.val
    < 653 then 939581569 else 1153) else (if i.val < 655 then 134218881 else 671089793)))) else (if
    i.val < 664 then (if i.val < 660 then (if i.val < 658 then (if i.val < 657 then 939525249 else
    8389761) else (if i.val < 659 then 142607489 else 197761)) else (if i.val < 662 then (if i.val
    < 661 then 134415489 else 671286401) else (if i.val < 663 then 9345 else 134227073))) else (if
    i.val < 668 then (if i.val < 666 then (if i.val < 665 then 671097985 else 939533441) else (if
    i.val < 667 then 3201 else 134220929)) else (if i.val < 670 then (if i.val < 669 then 671091841
    else 939527297) else (if i.val < 671 then 265345 else 134483073))))) else (if i.val < 688 then
    (if i.val < 680 then (if i.val < 676 then (if i.val < 674 then (if i.val < 673 then 939789441
    else 8653953) else (if i.val < 675 then 142871681 else 948178049)) else (if i.val < 678 then
    (if i.val < 677 then 939986049 else 948374657) else (if i.val < 679 then 11393 else
    134229121))) else (if i.val < 684 then (if i.val < 682 then (if i.val < 681 then 671100033 else
    939535489) else (if i.val < 683 then 273537 else 134491265)) else (if i.val < 686 then (if
    i.val < 685 then 939797633 else 8662145) else (if i.val < 687 then 142879873 else 948186241))))
    else (if i.val < 696 then (if i.val < 692 then (if i.val < 690 then (if i.val < 689 then 27777
    else 134245505) else (if i.val < 691 then 671116417 else 939551873)) else (if i.val < 694 then
    (if i.val < 693 then 289921 else 134507649) else (if i.val < 695 then 939814017 else 8678529)))
    else (if i.val < 700 then (if i.val < 698 then (if i.val < 697 then 142896257 else 948202625)
    else (if i.val < 699 then 7297 else 134225025)) else (if i.val < 702 then (if i.val < 701 then
    671095937 else 939531393) else (if i.val < 703 then 269441 else 134487169)))))) else (if i.val
    < 736 then (if i.val < 720 then (if i.val < 712 then (if i.val < 708 then (if i.val < 706 then
    (if i.val < 705 then 939793537 else 15489) else (if i.val < 707 then 134233217 else 671104129))
    else (if i.val < 710 then (if i.val < 709 then 939539585 else 277633) else (if i.val < 711 then
    134495361 else 939801729))) else (if i.val < 716 then (if i.val < 714 then (if i.val < 713 then
    31873 else 134249601) else (if i.val < 715 then 671120513 else 939555969)) else (if i.val < 718
    then (if i.val < 717 then 294017 else 134511745) else (if i.val < 719 then 939818113 else
    64641)))) else (if i.val < 728 then (if i.val < 724 then (if i.val < 722 then (if i.val < 721
    then 134282369 else 671153281) else (if i.val < 723 then 939588737 else 326785)) else (if i.val
    < 726 then (if i.val < 725 then 134544513 else 939850881) else (if i.val < 727 then 385 else
    134218113))) else (if i.val < 732 then (if i.val < 730 then (if i.val < 729 then 671089025 else
    939524481) else (if i.val < 731 then 8388993 else 142606721)) else (if i.val < 734 then (if
    i.val < 733 then 679477633 else 947913089) else (if i.val < 735 then 8577 else 134226305)))))
    else (if i.val < 752 then (if i.val < 744 then (if i.val < 740 then (if i.val < 738 then (if
    i.val < 737 then 671097217 else 939532673) else (if i.val < 739 then 24961 else 134242689))
    else (if i.val < 742 then (if i.val < 741 then 671113601 else 939549057) else (if i.val < 743
    then 8413569 else 142631297))) else (if i.val < 748 then (if i.val < 746 then (if i.val < 745
    then 679502209 else 947937665) else (if i.val < 747 then 57729 else 134275457)) else (if i.val
    < 750 then (if i.val < 749 then 671146369 else 939581825) else (if i.val < 751 then 1409 else
    134219137)))) else (if i.val < 760 then (if i.val < 756 then (if i.val < 754 then (if i.val <
    753 then 671090049 else 939525505) else (if i.val < 755 then 198017 else 134415745)) else (if
    i.val < 758 then (if i.val < 757 then 671286657 else 9601) else (if i.val < 759 then 134227329
    else 671098241))) else (if i.val < 764 then (if i.val < 762 then (if i.val < 761 then 939533697
    else 3457) else (if i.val < 763 then 134221185 else 671092097)) else (if i.val < 766 then (if
    i.val < 765 then 939527553 else 265601) else (if i.val < 767 then 134483329 else
    939789697)))))))
/-- Chunk 6 of `rowValue` covering candidate indices `768` to `895`. -/
def rowValueChunk6 (i : Fin 1467) : Nat := (if i.val < 832 then (if i.val < 800 then (if i.val <
    784 then (if i.val < 776 then (if i.val < 772 then (if i.val < 770 then (if i.val < 769 then
    8654209 else 142871937) else (if i.val < 771 then 948178305 else 939986305)) else (if i.val <
    774 then (if i.val < 773 then 948374913 else 11649) else (if i.val < 775 then 134229377 else
    671100289))) else (if i.val < 780 then (if i.val < 778 then (if i.val < 777 then 939535745 else
    273793) else (if i.val < 779 then 134491521 else 939797889)) else (if i.val < 782 then (if
    i.val < 781 then 28033 else 134245761) else (if i.val < 783 then 671116673 else 939552129))))
    else (if i.val < 792 then (if i.val < 788 then (if i.val < 786 then (if i.val < 785 then 290177
    else 134507905) else (if i.val < 787 then 939814273 else 8678785)) else (if i.val < 790 then
    (if i.val < 789 then 142896513 else 948202881) else (if i.val < 791 then 948268417 else
    948399489))) else (if i.val < 796 then (if i.val < 794 then (if i.val < 793 then 7553 else
    134225281) else (if i.val < 795 then 671096193 else 939531649)) else (if i.val < 798 then (if
    i.val < 797 then 269697 else 134487425) else (if i.val < 799 then 939793793 else 15745)))))
    else (if i.val < 816 then (if i.val < 808 then (if i.val < 804 then (if i.val < 802 then (if
    i.val < 801 then 134233473 else 671104385) else (if i.val < 803 then 939539841 else 277889))
    else (if i.val < 806 then (if i.val < 805 then 134495617 else 939801985) else (if i.val < 807
    then 32129 else 134249857))) else (if i.val < 812 then (if i.val < 810 then (if i.val < 809
    then 671120769 else 939556225) else (if i.val < 811 then 294273 else 134512001)) else (if i.val
    < 814 then (if i.val < 813 then 939818369 else 64897) else (if i.val < 815 then 134282625 else
    671153537)))) else (if i.val < 824 then (if i.val < 820 then (if i.val < 818 then (if i.val <
    817 then 939588993 else 327041) else (if i.val < 819 then 134544769 else 939851137)) else (if
    i.val < 822 then (if i.val < 821 then 3 else 134217731) else (if i.val < 823 then 671088643
    else 939524099))) else (if i.val < 828 then (if i.val < 826 then (if i.val < 825 then 524291
    else 134742019) else (if i.val < 827 then 671612931 else 940048387)) else (if i.val < 830 then
    (if i.val < 829 then 1572867 else 135790595) else (if i.val < 831 then 672661507 else
    941096963)))))) else (if i.val < 864 then (if i.val < 848 then (if i.val < 840 then (if i.val <
    836 then (if i.val < 834 then (if i.val < 833 then 9961475 else 144179203) else (if i.val < 835
    then 681050115 else 949485571)) else (if i.val < 838 then (if i.val < 837 then 8195 else
    134225923) else (if i.val < 839 then 671096835 else 939532291))) else (if i.val < 844 then (if
    i.val < 842 then (if i.val < 841 then 532483 else 134750211) else (if i.val < 843 then
    671621123 else 940056579)) else (if i.val < 846 then (if i.val < 845 then 24579 else 134242307)
    else (if i.val < 847 then 671113219 else 939548675)))) else (if i.val < 856 then (if i.val <
    852 then (if i.val < 850 then (if i.val < 849 then 57347 else 134275075) else (if i.val < 851
    then 671145987 else 939581443)) else (if i.val < 854 then (if i.val < 853 then 1027 else
    134218755) else (if i.val < 855 then 671089667 else 939525123))) else (if i.val < 860 then (if
    i.val < 858 then (if i.val < 857 then 525315 else 134743043) else (if i.val < 859 then
    671613955 else 940049411)) else (if i.val < 862 then (if i.val < 861 then 263171 else
    134480899) else (if i.val < 863 then 671351811 else 939787267))))) else (if i.val < 880 then
    (if i.val < 872 then (if i.val < 868 then (if i.val < 866 then (if i.val < 865 then 787459 else
    135005187) else (if i.val < 867 then 671876099 else 940311555)) else (if i.val < 870 then (if
    i.val < 869 then 590851 else 134808579) else (if i.val < 871 then 671679491 else 940114947)))
    else (if i.val < 876 then (if i.val < 874 then (if i.val < 873 then 852995 else 135070723) else
    (if i.val < 875 then 671941635 else 940377091)) else (if i.val < 878 then (if i.val < 877 then
    721923 else 134939651) else (if i.val < 879 then 671810563 else 940246019)))) else (if i.val <
    888 then (if i.val < 884 then (if i.val < 882 then (if i.val < 881 then 984067 else 135201795)
    else (if i.val < 883 then 672072707 else 940508163)) else (if i.val < 886 then (if i.val < 885
    then 9219 else 134226947) else (if i.val < 887 then 671097859 else 939533315))) else (if i.val
    < 892 then (if i.val < 890 then (if i.val < 889 then 533507 else 134751235) else (if i.val <
    891 then 671622147 else 940057603)) else (if i.val < 894 then (if i.val < 893 then 271363 else
    134489091) else (if i.val < 895 then 671360003 else 939795459)))))))
/-- Chunk 7 of `rowValue` covering candidate indices `896` to `1023`. -/
def rowValueChunk7 (i : Fin 1467) : Nat := (if i.val < 960 then (if i.val < 928 then (if i.val <
    912 then (if i.val < 904 then (if i.val < 900 then (if i.val < 898 then (if i.val < 897 then
    795651 else 135013379) else (if i.val < 899 then 671884291 else 940319747)) else (if i.val <
    902 then (if i.val < 901 then 861187 else 135078915) else (if i.val < 903 then 940385283 else
    3075))) else (if i.val < 908 then (if i.val < 906 then (if i.val < 905 then 134220803 else
    671091715) else (if i.val < 907 then 939527171 else 265219)) else (if i.val < 910 then (if
    i.val < 909 then 134482947 else 671353859) else (if i.val < 911 then 939789315 else 11267))))
    else (if i.val < 920 then (if i.val < 916 then (if i.val < 914 then (if i.val < 913 then
    134228995 else 671099907) else (if i.val < 915 then 939535363 else 273411)) else (if i.val <
    918 then (if i.val < 917 then 134491139 else 671362051) else (if i.val < 919 then 939797507
    else 27651))) else (if i.val < 924 then (if i.val < 922 then (if i.val < 921 then 134245379
    else 671116291) else (if i.val < 923 then 939551747 else 289795)) else (if i.val < 926 then (if
    i.val < 925 then 134507523 else 671378435) else (if i.val < 927 then 939813891 else 60419)))))
    else (if i.val < 944 then (if i.val < 936 then (if i.val < 932 then (if i.val < 930 then (if
    i.val < 929 then 134278147 else 671149059) else (if i.val < 931 then 939584515 else 322563))
    else (if i.val < 934 then (if i.val < 933 then 134540291 else 671411203) else (if i.val < 935
    then 939846659 else 7171))) else (if i.val < 940 then (if i.val < 938 then (if i.val < 937 then
    134224899 else 671095811) else (if i.val < 939 then 939531267 else 269315)) else (if i.val <
    942 then (if i.val < 941 then 134487043 else 671357955) else (if i.val < 943 then 939793411
    else 15363)))) else (if i.val < 952 then (if i.val < 948 then (if i.val < 946 then (if i.val <
    945 then 134233091 else 671104003) else (if i.val < 947 then 939539459 else 277507)) else (if
    i.val < 950 then (if i.val < 949 then 134495235 else 671366147) else (if i.val < 951 then
    939801603 else 31747))) else (if i.val < 956 then (if i.val < 954 then (if i.val < 953 then
    134249475 else 671120387) else (if i.val < 955 then 939555843 else 293891)) else (if i.val <
    958 then (if i.val < 957 then 134511619 else 671382531) else (if i.val < 959 then 939817987
    else 64515)))))) else (if i.val < 992 then (if i.val < 976 then (if i.val < 968 then (if i.val
    < 964 then (if i.val < 962 then (if i.val < 961 then 134282243 else 671153155) else (if i.val <
    963 then 939588611 else 326659)) else (if i.val < 966 then (if i.val < 965 then 134544387 else
    671415299) else (if i.val < 967 then 939850755 else 7))) else (if i.val < 972 then (if i.val <
    970 then (if i.val < 969 then 134217735 else 524295) else (if i.val < 971 then 134742023 else
    1572871)) else (if i.val < 974 then (if i.val < 973 then 135790599 else 9961479) else (if i.val
    < 975 then 144179207 else 8199)))) else (if i.val < 984 then (if i.val < 980 then (if i.val <
    978 then (if i.val < 977 then 134225927 else 532487) else (if i.val < 979 then 134750215 else
    57351)) else (if i.val < 982 then (if i.val < 981 then 134275079 else 1031) else (if i.val <
    983 then 134218759 else 525319))) else (if i.val < 988 then (if i.val < 986 then (if i.val <
    985 then 134743047 else 263175) else (if i.val < 987 then 134480903 else 787463)) else (if
    i.val < 990 then (if i.val < 989 then 135005191 else 590855) else (if i.val < 991 then
    134808583 else 852999))))) else (if i.val < 1008 then (if i.val < 1000 then (if i.val < 996
    then (if i.val < 994 then (if i.val < 993 then 135070727 else 721927) else (if i.val < 995 then
    134939655 else 984071)) else (if i.val < 998 then (if i.val < 997 then 135201799 else 9223)
    else (if i.val < 999 then 134226951 else 533511))) else (if i.val < 1004 then (if i.val < 1002
    then (if i.val < 1001 then 134751239 else 271367) else (if i.val < 1003 then 134489095 else
    795655)) else (if i.val < 1006 then (if i.val < 1005 then 135013383 else 7175) else (if i.val <
    1007 then 134224903 else 269319)))) else (if i.val < 1016 then (if i.val < 1012 then (if i.val
    < 1010 then (if i.val < 1009 then 134487047 else 15367) else (if i.val < 1011 then 134233095
    else 277511)) else (if i.val < 1014 then (if i.val < 1013 then 134495239 else 64519) else (if
    i.val < 1015 then 134282247 else 326663))) else (if i.val < 1020 then (if i.val < 1018 then (if
    i.val < 1017 then 134544391 else 15) else (if i.val < 1019 then 134217743 else 524303)) else
    (if i.val < 1022 then (if i.val < 1021 then 134742031 else 1572879) else (if i.val < 1023 then
    135790607 else 9961487)))))))
/-- Chunk 8 of `rowValue` covering candidate indices `1024` to `1151`. -/
def rowValueChunk8 (i : Fin 1467) : Nat := (if i.val < 1088 then (if i.val < 1056 then (if i.val <
    1040 then (if i.val < 1032 then (if i.val < 1028 then (if i.val < 1026 then (if i.val < 1025
    then 144179215 else 8207) else (if i.val < 1027 then 134225935 else 532495)) else (if i.val <
    1030 then (if i.val < 1029 then 134750223 else 57359) else (if i.val < 1031 then 134275087 else
    1039))) else (if i.val < 1036 then (if i.val < 1034 then (if i.val < 1033 then 134218767 else
    525327) else (if i.val < 1035 then 134743055 else 263183)) else (if i.val < 1038 then (if i.val
    < 1037 then 134480911 else 787471) else (if i.val < 1039 then 135005199 else 590863)))) else
    (if i.val < 1048 then (if i.val < 1044 then (if i.val < 1042 then (if i.val < 1041 then
    134808591 else 853007) else (if i.val < 1043 then 135070735 else 721935)) else (if i.val < 1046
    then (if i.val < 1045 then 134939663 else 984079) else (if i.val < 1047 then 135201807 else
    9231))) else (if i.val < 1052 then (if i.val < 1050 then (if i.val < 1049 then 134226959 else
    533519) else (if i.val < 1051 then 134751247 else 271375)) else (if i.val < 1054 then (if i.val
    < 1053 then 134489103 else 795663) else (if i.val < 1055 then 135013391 else 7183))))) else (if
    i.val < 1072 then (if i.val < 1064 then (if i.val < 1060 then (if i.val < 1058 then (if i.val <
    1057 then 134224911 else 269327) else (if i.val < 1059 then 134487055 else 15375)) else (if
    i.val < 1062 then (if i.val < 1061 then 134233103 else 277519) else (if i.val < 1063 then
    134495247 else 64527))) else (if i.val < 1068 then (if i.val < 1066 then (if i.val < 1065 then
    134282255 else 326671) else (if i.val < 1067 then 134544399 else 47)) else (if i.val < 1070
    then (if i.val < 1069 then 134217775 else 524335) else (if i.val < 1071 then 134742063 else
    1572911)))) else (if i.val < 1080 then (if i.val < 1076 then (if i.val < 1074 then (if i.val <
    1073 then 135790639 else 9961519) else (if i.val < 1075 then 144179247 else 8239)) else (if
    i.val < 1078 then (if i.val < 1077 then 134225967 else 532527) else (if i.val < 1079 then
    134750255 else 57391))) else (if i.val < 1084 then (if i.val < 1082 then (if i.val < 1081 then
    134275119 else 1071) else (if i.val < 1083 then 134218799 else 525359)) else (if i.val < 1086
    then (if i.val < 1085 then 134743087 else 263215) else (if i.val < 1087 then 134480943 else
    787503)))))) else (if i.val < 1120 then (if i.val < 1104 then (if i.val < 1096 then (if i.val <
    1092 then (if i.val < 1090 then (if i.val < 1089 then 135005231 else 590895) else (if i.val <
    1091 then 134808623 else 853039)) else (if i.val < 1094 then (if i.val < 1093 then 135070767
    else 721967) else (if i.val < 1095 then 134939695 else 984111))) else (if i.val < 1100 then (if
    i.val < 1098 then (if i.val < 1097 then 135201839 else 9263) else (if i.val < 1099 then
    134226991 else 533551)) else (if i.val < 1102 then (if i.val < 1101 then 134751279 else 271407)
    else (if i.val < 1103 then 134489135 else 795695)))) else (if i.val < 1112 then (if i.val <
    1108 then (if i.val < 1106 then (if i.val < 1105 then 135013423 else 7215) else (if i.val <
    1107 then 134224943 else 269359)) else (if i.val < 1110 then (if i.val < 1109 then 134487087
    else 15407) else (if i.val < 1111 then 134233135 else 277551))) else (if i.val < 1116 then (if
    i.val < 1114 then (if i.val < 1113 then 134495279 else 64559) else (if i.val < 1115 then
    134282287 else 326703)) else (if i.val < 1118 then (if i.val < 1117 then 134544431 else 31)
    else (if i.val < 1119 then 134217759 else 524319))))) else (if i.val < 1136 then (if i.val <
    1128 then (if i.val < 1124 then (if i.val < 1122 then (if i.val < 1121 then 134742047 else
    1572895) else (if i.val < 1123 then 135790623 else 9961503)) else (if i.val < 1126 then (if
    i.val < 1125 then 144179231 else 3670047) else (if i.val < 1127 then 137887775 else 12058655)))
    else (if i.val < 1132 then (if i.val < 1130 then (if i.val < 1129 then 146276383 else 8223)
    else (if i.val < 1131 then 134225951 else 532511)) else (if i.val < 1134 then (if i.val < 1133
    then 134750239 else 57375) else (if i.val < 1135 then 134275103 else 1055)))) else (if i.val <
    1144 then (if i.val < 1140 then (if i.val < 1138 then (if i.val < 1137 then 134218783 else
    525343) else (if i.val < 1139 then 134743071 else 590879)) else (if i.val < 1142 then (if i.val
    < 1141 then 134808607 else 721951) else (if i.val < 1143 then 134939679 else 9247))) else (if
    i.val < 1148 then (if i.val < 1146 then (if i.val < 1145 then 134226975 else 533535) else (if
    i.val < 1147 then 134751263 else 7199)) else (if i.val < 1150 then (if i.val < 1149 then
    134224927 else 15391) else (if i.val < 1151 then 134233119 else 64543)))))))
/-- Chunk 9 of `rowValue` covering candidate indices `1152` to `1279`. -/
def rowValueChunk9 (i : Fin 1467) : Nat := (if i.val < 1216 then (if i.val < 1184 then (if i.val <
    1168 then (if i.val < 1160 then (if i.val < 1156 then (if i.val < 1154 then (if i.val < 1153
    then 134282271 else 63) else (if i.val < 1155 then 134217791 else 524351)) else (if i.val <
    1158 then (if i.val < 1157 then 134742079 else 1572927) else (if i.val < 1159 then 135790655
    else 9961535))) else (if i.val < 1164 then (if i.val < 1162 then (if i.val < 1161 then
    144179263 else 3670079) else (if i.val < 1163 then 137887807 else 12058687)) else (if i.val <
    1166 then (if i.val < 1165 then 146276415 else 8255) else (if i.val < 1167 then 134225983 else
    532543)))) else (if i.val < 1176 then (if i.val < 1172 then (if i.val < 1170 then (if i.val <
    1169 then 134750271 else 57407) else (if i.val < 1171 then 134275135 else 1087)) else (if i.val
    < 1174 then (if i.val < 1173 then 134218815 else 525375) else (if i.val < 1175 then 134743103
    else 590911))) else (if i.val < 1180 then (if i.val < 1178 then (if i.val < 1177 then 134808639
    else 721983) else (if i.val < 1179 then 134939711 else 9279)) else (if i.val < 1182 then (if
    i.val < 1181 then 134227007 else 533567) else (if i.val < 1183 then 134751295 else 7231)))))
    else (if i.val < 1200 then (if i.val < 1192 then (if i.val < 1188 then (if i.val < 1186 then
    (if i.val < 1185 then 134224959 else 15423) else (if i.val < 1187 then 134233151 else 64575))
    else (if i.val < 1190 then (if i.val < 1189 then 134282303 else 127) else (if i.val < 1191 then
    134217855 else 524415))) else (if i.val < 1196 then (if i.val < 1194 then (if i.val < 1193 then
    134742143 else 1572991) else (if i.val < 1195 then 135790719 else 9961599)) else (if i.val <
    1198 then (if i.val < 1197 then 144179327 else 3670143) else (if i.val < 1199 then 137887871
    else 12058751)))) else (if i.val < 1208 then (if i.val < 1204 then (if i.val < 1202 then (if
    i.val < 1201 then 146276479 else 7864447) else (if i.val < 1203 then 142082175 else 16253055))
    else (if i.val < 1206 then (if i.val < 1205 then 150470783 else 8319) else (if i.val < 1207
    then 134226047 else 532607))) else (if i.val < 1212 then (if i.val < 1210 then (if i.val < 1209
    then 134750335 else 57471) else (if i.val < 1211 then 134275199 else 1151)) else (if i.val <
    1214 then (if i.val < 1213 then 134218879 else 525439) else (if i.val < 1215 then 134743167
    else 590975)))))) else (if i.val < 1248 then (if i.val < 1232 then (if i.val < 1224 then (if
    i.val < 1220 then (if i.val < 1218 then (if i.val < 1217 then 134808703 else 722047) else (if
    i.val < 1219 then 134939775 else 9343)) else (if i.val < 1222 then (if i.val < 1221 then
    134227071 else 533631) else (if i.val < 1223 then 134751359 else 7295))) else (if i.val < 1228
    then (if i.val < 1226 then (if i.val < 1225 then 134225023 else 15487) else (if i.val < 1227
    then 134233215 else 64639)) else (if i.val < 1230 then (if i.val < 1229 then 134282367 else
    255) else (if i.val < 1231 then 134217983 else 671088895)))) else (if i.val < 1240 then (if
    i.val < 1236 then (if i.val < 1234 then (if i.val < 1233 then 939524351 else 524543) else (if
    i.val < 1235 then 134742271 else 671613183)) else (if i.val < 1238 then (if i.val < 1237 then
    940048639 else 1573119) else (if i.val < 1239 then 135790847 else 672661759))) else (if i.val <
    1244 then (if i.val < 1242 then (if i.val < 1241 then 9961727 else 144179455) else (if i.val <
    1243 then 3670271 else 137887999)) else (if i.val < 1246 then (if i.val < 1245 then 674758911
    else 12058879) else (if i.val < 1247 then 146276607 else 7864575))))) else (if i.val < 1264
    then (if i.val < 1256 then (if i.val < 1252 then (if i.val < 1250 then (if i.val < 1249 then
    142082303 else 678953215) else (if i.val < 1251 then 947388671 else 16253183)) else (if i.val <
    1254 then (if i.val < 1253 then 150470911 else 687341823) else (if i.val < 1255 then 955777279
    else 8447))) else (if i.val < 1260 then (if i.val < 1258 then (if i.val < 1257 then 134226175
    else 671097087) else (if i.val < 1259 then 939532543 else 532735)) else (if i.val < 1262 then
    (if i.val < 1261 then 134750463 else 671621375) else (if i.val < 1263 then 940056831 else
    57599)))) else (if i.val < 1272 then (if i.val < 1268 then (if i.val < 1266 then (if i.val <
    1265 then 134275327 else 671146239) else (if i.val < 1267 then 939581695 else 1279)) else (if
    i.val < 1270 then (if i.val < 1269 then 134219007 else 671089919) else (if i.val < 1271 then
    939525375 else 525567))) else (if i.val < 1276 then (if i.val < 1274 then (if i.val < 1273 then
    134743295 else 671614207) else (if i.val < 1275 then 940049663 else 591103)) else (if i.val <
    1278 then (if i.val < 1277 then 134808831 else 671679743) else (if i.val < 1279 then 722175
    else 134939903)))))))
/-- Chunk 10 of `rowValue` covering candidate indices `1280` to `1407`. -/
def rowValueChunk10 (i : Fin 1467) : Nat := (if i.val < 1344 then (if i.val < 1312 then (if i.val
    < 1296 then (if i.val < 1288 then (if i.val < 1284 then (if i.val < 1282 then (if i.val < 1281
    then 671810815 else 9471) else (if i.val < 1283 then 134227199 else 671098111)) else (if i.val
    < 1286 then (if i.val < 1285 then 939533567 else 533759) else (if i.val < 1287 then 134751487
    else 671622399))) else (if i.val < 1292 then (if i.val < 1290 then (if i.val < 1289 then
    940057855 else 7423) else (if i.val < 1291 then 134225151 else 671096063)) else (if i.val <
    1294 then (if i.val < 1293 then 939531519 else 15615) else (if i.val < 1295 then 134233343 else
    671104255)))) else (if i.val < 1304 then (if i.val < 1300 then (if i.val < 1298 then (if i.val
    < 1297 then 939539711 else 64767) else (if i.val < 1299 then 134282495 else 671153407)) else
    (if i.val < 1302 then (if i.val < 1301 then 939588863 else 511) else (if i.val < 1303 then
    134218239 else 671089151))) else (if i.val < 1308 then (if i.val < 1306 then (if i.val < 1305
    then 939524607 else 524799) else (if i.val < 1307 then 134742527 else 671613439)) else (if
    i.val < 1310 then (if i.val < 1309 then 940048895 else 1573375) else (if i.val < 1311 then
    135791103 else 672662015))))) else (if i.val < 1328 then (if i.val < 1320 then (if i.val < 1316
    then (if i.val < 1314 then (if i.val < 1313 then 9961983 else 144179711) else (if i.val < 1315
    then 3670527 else 137888255)) else (if i.val < 1318 then (if i.val < 1317 then 674759167 else
    12059135) else (if i.val < 1319 then 146276863 else 7864831))) else (if i.val < 1324 then (if
    i.val < 1322 then (if i.val < 1321 then 142082559 else 678953471) else (if i.val < 1323 then
    947388927 else 16253439)) else (if i.val < 1326 then (if i.val < 1325 then 150471167 else
    687342079) else (if i.val < 1327 then 955777535 else 8703)))) else (if i.val < 1336 then (if
    i.val < 1332 then (if i.val < 1330 then (if i.val < 1329 then 134226431 else 671097343) else
    (if i.val < 1331 then 939532799 else 532991)) else (if i.val < 1334 then (if i.val < 1333 then
    134750719 else 671621631) else (if i.val < 1335 then 940057087 else 57855))) else (if i.val <
    1340 then (if i.val < 1338 then (if i.val < 1337 then 134275583 else 671146495) else (if i.val
    < 1339 then 939581951 else 1535)) else (if i.val < 1342 then (if i.val < 1341 then 134219263
    else 671090175) else (if i.val < 1343 then 939525631 else 525823)))))) else (if i.val < 1376
    then (if i.val < 1360 then (if i.val < 1352 then (if i.val < 1348 then (if i.val < 1346 then
    (if i.val < 1345 then 134743551 else 671614463) else (if i.val < 1347 then 940049919 else
    591359)) else (if i.val < 1350 then (if i.val < 1349 then 134809087 else 671679999) else (if
    i.val < 1351 then 722431 else 134940159))) else (if i.val < 1356 then (if i.val < 1354 then (if
    i.val < 1353 then 671811071 else 9727) else (if i.val < 1355 then 134227455 else 671098367))
    else (if i.val < 1358 then (if i.val < 1357 then 939533823 else 534015) else (if i.val < 1359
    then 134751743 else 671622655)))) else (if i.val < 1368 then (if i.val < 1364 then (if i.val <
    1362 then (if i.val < 1361 then 940058111 else 7679) else (if i.val < 1363 then 134225407 else
    671096319)) else (if i.val < 1366 then (if i.val < 1365 then 939531775 else 15871) else (if
    i.val < 1367 then 134233599 else 671104511))) else (if i.val < 1372 then (if i.val < 1370 then
    (if i.val < 1369 then 939539967 else 65023) else (if i.val < 1371 then 134282751 else
    671153663)) else (if i.val < 1374 then (if i.val < 1373 then 939589119 else 134218751) else (if
    i.val < 1375 then 671089663 else 939525119))))) else (if i.val < 1392 then (if i.val < 1384
    then (if i.val < 1380 then (if i.val < 1378 then (if i.val < 1377 then 704644095 else
    771752959) else (if i.val < 1379 then 1040188415 else 134743039)) else (if i.val < 1382 then
    (if i.val < 1381 then 671613951 else 940049407) else (if i.val < 1383 then 705168383 else
    772277247))) else (if i.val < 1388 then (if i.val < 1386 then (if i.val < 1385 then 1040712703
    else 135791615) else (if i.val < 1387 then 672662527 else 706216959)) else (if i.val < 1390
    then (if i.val < 1389 then 773325823 else 144180223) else (if i.val < 1391 then 137888767 else
    674759679)))) else (if i.val < 1400 then (if i.val < 1396 then (if i.val < 1394 then (if i.val
    < 1393 then 708314111 else 775422975) else (if i.val < 1395 then 146277375 else 142083071))
    else (if i.val < 1398 then (if i.val < 1397 then 678953983 else 947389439) else (if i.val <
    1399 then 712508415 else 779617279))) else (if i.val < 1404 then (if i.val < 1402 then (if
    i.val < 1401 then 1048052735 else 150471679) else (if i.val < 1403 then 687342591 else
    788005887)) else (if i.val < 1406 then (if i.val < 1405 then 1056441343 else 134226943) else
    (if i.val < 1407 then 671097855 else 939533311)))))))
/-- Chunk 11 of `rowValue` covering candidate indices `1408` to `1466`. -/
def rowValueChunk11 (i : Fin 1467) : Nat := (if i.val < 1437 then (if i.val < 1422 then (if i.val
    < 1415 then (if i.val < 1411 then (if i.val < 1409 then 704652287 else (if i.val < 1410 then
    134751231 else 671622143)) else (if i.val < 1413 then (if i.val < 1412 then 940057599 else
    705176575) else (if i.val < 1414 then 134276095 else 671147007))) else (if i.val < 1418 then
    (if i.val < 1416 then 939582463 else (if i.val < 1417 then 704701439 else 771810303)) else (if
    i.val < 1420 then (if i.val < 1419 then 1040245759 else 804840447) else (if i.val < 1421 then
    1073275903 else 134219775)))) else (if i.val < 1429 then (if i.val < 1425 then (if i.val < 1423
    then 671090687 else (if i.val < 1424 then 939526143 else 704645119)) else (if i.val < 1427 then
    (if i.val < 1426 then 771753983 else 1040189439) else (if i.val < 1428 then 134744063 else
    671614975))) else (if i.val < 1433 then (if i.val < 1431 then (if i.val < 1430 then 940050431
    else 705169407) else (if i.val < 1432 then 772278271 else 1040713727)) else (if i.val < 1435
    then (if i.val < 1434 then 134809599 else 671680511) else (if i.val < 1436 then 705234943 else
    772343807))))) else (if i.val < 1452 then (if i.val < 1444 then (if i.val < 1440 then (if i.val
    < 1438 then 134940671 else (if i.val < 1439 then 671811583 else 705366015)) else (if i.val <
    1442 then (if i.val < 1441 then 772474879 else 134227967) else (if i.val < 1443 then 671098879
    else 939534335))) else (if i.val < 1448 then (if i.val < 1446 then (if i.val < 1445 then
    704653311 else 134752255) else (if i.val < 1447 then 671623167 else 940058623)) else (if i.val
    < 1450 then (if i.val < 1449 then 705177599 else 134225919) else (if i.val < 1451 then
    671096831 else 939532287)))) else (if i.val < 1459 then (if i.val < 1455 then (if i.val < 1453
    then 704651263 else (if i.val < 1454 then 771760127 else 1040195583)) else (if i.val < 1457
    then (if i.val < 1456 then 134234111 else 671105023) else (if i.val < 1458 then 939540479 else
    704659455))) else (if i.val < 1463 then (if i.val < 1461 then (if i.val < 1460 then 134283263
    else 671154175) else (if i.val < 1462 then 939589631 else 704708607)) else (if i.val < 1465
    then (if i.val < 1464 then 771817471 else 1040252927) else (if i.val < 1466 then 1073610751
    else 1073741823))))))
/-- The natural-number encoding of each candidate, with the first coordinate as bit zero. -/
def rowValue (i : Fin 1467) : Nat := (if i.val < 768 then (if i.val < 384 then (if i.val < 128
    then rowValueChunk0 i else (if i.val < 256 then rowValueChunk1 i else rowValueChunk2 i)) else
    (if i.val < 512 then rowValueChunk3 i else (if i.val < 640 then rowValueChunk4 i else
    rowValueChunk5 i))) else (if i.val < 1152 then (if i.val < 896 then rowValueChunk6 i else (if
    i.val < 1024 then rowValueChunk7 i else rowValueChunk8 i)) else (if i.val < 1280 then
    rowValueChunk9 i else (if i.val < 1408 then rowValueChunk10 i else rowValueChunk11 i))))
/-- The finite table of candidate assignments to the projected study coordinates. -/
def candidates (i : Fin 1467) (j : Fin 30) : Bool := (rowValue i).testBit j.val
/-- The inclusion of the ordered study coordinates into the full Boolean theory. -/
def projection (i : Fin 30) : Fin 149 := (if i.val < 15 then (if i.val < 7 then (if i.val < 3 then
    (if i.val < 1 then ⟨128, of_decide_eq_true rfl⟩ else (if i.val < 2 then ⟨129, of_decide_eq_true
    rfl⟩ else ⟨130, of_decide_eq_true rfl⟩)) else (if i.val < 5 then (if i.val < 4 then ⟨141,
    of_decide_eq_true rfl⟩ else ⟨65, of_decide_eq_true rfl⟩) else (if i.val < 6 then ⟨106,
    of_decide_eq_true rfl⟩ else ⟨26, of_decide_eq_true rfl⟩))) else (if i.val < 11 then (if i.val <
    9 then (if i.val < 8 then ⟨92, of_decide_eq_true rfl⟩ else ⟨25, of_decide_eq_true rfl⟩) else
    (if i.val < 10 then ⟨99, of_decide_eq_true rfl⟩ else ⟨27, of_decide_eq_true rfl⟩)) else (if
    i.val < 13 then (if i.val < 12 then ⟨98, of_decide_eq_true rfl⟩ else ⟨7, of_decide_eq_true
    rfl⟩) else (if i.val < 14 then ⟨86, of_decide_eq_true rfl⟩ else ⟨87, of_decide_eq_true rfl⟩))))
    else (if i.val < 22 then (if i.val < 18 then (if i.val < 16 then ⟨84, of_decide_eq_true rfl⟩
    else (if i.val < 17 then ⟨11, of_decide_eq_true rfl⟩ else ⟨69, of_decide_eq_true rfl⟩)) else
    (if i.val < 20 then (if i.val < 19 then ⟨123, of_decide_eq_true rfl⟩ else ⟨135,
    of_decide_eq_true rfl⟩) else (if i.val < 21 then ⟨134, of_decide_eq_true rfl⟩ else ⟨136,
    of_decide_eq_true rfl⟩))) else (if i.val < 26 then (if i.val < 24 then (if i.val < 23 then
    ⟨146, of_decide_eq_true rfl⟩ else ⟨108, of_decide_eq_true rfl⟩) else (if i.val < 25 then ⟨45,
    of_decide_eq_true rfl⟩ else ⟨90, of_decide_eq_true rfl⟩)) else (if i.val < 28 then (if i.val <
    27 then ⟨24, of_decide_eq_true rfl⟩ else ⟨40, of_decide_eq_true rfl⟩) else (if i.val < 29 then
    ⟨22, of_decide_eq_true rfl⟩ else ⟨97, of_decide_eq_true rfl⟩)))))
end

/-- Clause indices `0` through `60` of `clauses`. -/
@[expose]
noncomputable def clausesChunk0 (i : Fin 991) : List (Literal 149) :=
  (if i.val < 30 then (if i.val < 15 then (if
    i.val < 7 then (if i.val < 3 then (if i.val < 1 then [(⟨2, of_decide_eq_true rfl⟩, false),
    (⟨27, of_decide_eq_true rfl⟩, true)] else (if i.val < 2 then [(⟨2, of_decide_eq_true rfl⟩,
    false), (⟨58, of_decide_eq_true rfl⟩, true)] else [(⟨2, of_decide_eq_true rfl⟩, false), (⟨104,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 5 then (if i.val < 4 then [(⟨2,
    of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, true)] else [(⟨2,
    of_decide_eq_true rfl⟩, false), (⟨137, of_decide_eq_true rfl⟩, true)]) else (if i.val < 6 then
    [(⟨3, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] else [(⟨3, of_decide_eq_true rfl⟩, false), (⟨66,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 11 then (if i.val < 9 then (if i.val < 8
    then [(⟨3, of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] else [(⟨3, of_decide_eq_true rfl⟩, false), (⟨12,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 10 then [(⟨4, of_decide_eq_true rfl⟩, false),
    (⟨9, of_decide_eq_true rfl⟩, true)] else [(⟨4, of_decide_eq_true rfl⟩, false), (⟨60,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 13 then (if i.val < 12 then [(⟨4,
    of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨4,
    of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)]) else (if i.val < 14 then
    [(⟨4, of_decide_eq_true rfl⟩, false), (⟨96, of_decide_eq_true rfl⟩, true)] else [(⟨128,
    of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, false), (⟨127, of_decide_eq_true
    rfl⟩, true)])))) else (if i.val < 22 then (if i.val < 18 then (if i.val < 16 then [(⟨4,
    of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)] else (if i.val < 17 then [(⟨5, of_decide_eq_true rfl⟩, false), (⟨32,
    of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨5,
    of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)])) else (if i.val < 20 then
    (if i.val < 19 then [(⟨5, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, true)]
    else [(⟨5, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, false)]) else (if
    i.val < 21 then [(⟨5, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, false)]
    else [(⟨5, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)]))) else (if
    i.val < 26 then (if i.val < 24 then (if i.val < 23 then [(⟨5, of_decide_eq_true rfl⟩, false),
    (⟨112, of_decide_eq_true rfl⟩, true), (⟨50, of_decide_eq_true rfl⟩, true)] else [(⟨6,
    of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 25 then [(⟨6, of_decide_eq_true rfl⟩, false), (⟨117,
    of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨6,
    of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨80, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 28 then (if i.val < 27 then [(⟨6, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, true)] else [(⟨6,
    of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true
    rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]) else (if i.val < 29 then [(⟨7,
    of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨7,
    of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true)]))))) else (if i.val < 45 then (if i.val < 37 then (if i.val < 33 then (if i.val <
    31 then [(⟨7, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] else (if i.val < 32 then [(⟨22, of_decide_eq_true rfl⟩, false),
    (⟨130, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨15,
    of_decide_eq_true rfl⟩, true)] else [(⟨9, of_decide_eq_true rfl⟩, false), (⟨13,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 35 then (if i.val < 34 then [(⟨9,
    of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, true)] else [(⟨10,
    of_decide_eq_true rfl⟩, false), (⟨110, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true
    rfl⟩, false)]) else (if i.val < 36 then [(⟨10, of_decide_eq_true rfl⟩, false), (⟨110,
    of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨11,
    of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true)]))) else (if i.val < 41 then (if i.val < 39 then (if i.val < 38 then [(⟨11,
    of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)] else [(⟨11,
    of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 40 then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨86,
    of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else [(⟨11,
    of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨108, of_decide_eq_true
    rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])) else (if i.val < 43 then (if i.val < 42
    then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨108,
    of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨11,
    of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true), (⟨25, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 44 then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨128,
    of_decide_eq_true rfl⟩, true), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨11,
    of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true
    rfl⟩, true)])))) else (if i.val < 53 then (if i.val < 49 then (if i.val < 47 then (if i.val <
    46 then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123,
    of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨11,
    of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, true)]) else (if i.val < 48 then
    [(⟨11, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨135,
    of_decide_eq_true rfl⟩, true)] else [(⟨11, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 51 then (if i.val < 50 then [(⟨11, of_decide_eq_true rfl⟩,
    false), (⟨139, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else
    [(⟨12, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨133,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 52 then [(⟨12, of_decide_eq_true rfl⟩, false),
    (⟨77, of_decide_eq_true rfl⟩, true)] else [(⟨13, of_decide_eq_true rfl⟩, false), (⟨20,
    of_decide_eq_true rfl⟩, false), (⟨9, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 57 then
    (if i.val < 55 then (if i.val < 54 then [(⟨13, of_decide_eq_true rfl⟩, false), (⟨43,
    of_decide_eq_true rfl⟩, false), (⟨109, of_decide_eq_true rfl⟩, true)] else [(⟨13,
    of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 56 then [(⟨13, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, true)] else [(⟨15, of_decide_eq_true rfl⟩, false), (⟨14,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 59 then (if i.val < 58 then [(⟨15,
    of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, true), (⟨16, of_decide_eq_true
    rfl⟩, true)] else [(⟨16, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 60 then [(⟨16, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩,
    true)] else [(⟨16, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, false)]))))))

/-- Clause indices `61` through `122` of `clauses`. -/
@[expose]
noncomputable def clausesChunk1 (i : Fin 991) : List (Literal 149) :=
  (if i.val < 92 then (if i.val < 76 then (if i.val < 68 then (if i.val < 64 then (if i.val
    < 62 then [(⟨17, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)] else (if
    i.val < 63 then [(⟨17, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)]
    else [(⟨33, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨113,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if i.val < 66
    then (if i.val < 65 then [(⟨18, of_decide_eq_true rfl⟩, false), (⟨35, of_decide_eq_true rfl⟩,
    false)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false),
    (⟨108, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    67 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨115,
    of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨48,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true
    rfl⟩, true)]))) else (if i.val < 72 then (if i.val < 70 then (if i.val < 69 then [(⟨22,
    of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true
    rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false),
    (⟨48, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)]) else (if i.val < 71
    then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨22,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 74 then (if i.val < 73 then [(⟨22, of_decide_eq_true rfl⟩,
    false), (⟨39, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨88,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 75 then [(⟨22, of_decide_eq_true rfl⟩, false),
    (⟨97, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨117,
    of_decide_eq_true rfl⟩, true)])))) else (if i.val < 84 then (if i.val < 80 then (if i.val < 78
    then (if i.val < 77 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩,
    true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨60,
    of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, true)]) else (if i.val < 79 then
    [(⟨22, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨74,
    of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] else [(⟨22,
    of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨23, of_decide_eq_true
    rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)])) else (if i.val < 82 then (if i.val < 81
    then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨46,
    of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨90,
    of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)]) else (if i.val < 83 then
    [(⟨22, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨11,
    of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else [(⟨20,
    of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 88
    then (if i.val < 86 then (if i.val < 85 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨101,
    of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)] else [(⟨22,
    of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 87 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨128,
    of_decide_eq_true rfl⟩, false), (⟨67, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true
    rfl⟩, false)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩,
    false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if
    i.val < 90 then (if i.val < 89 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true
    rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false),
    (⟨32, of_decide_eq_true rfl⟩, false), (⟨28, of_decide_eq_true rfl⟩, true), (⟨144,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 91 then [(⟨22, of_decide_eq_true rfl⟩, false),
    (⟨130, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, false), (⟨114,
    of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)] else [(⟨22,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true
    rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 107 then (if i.val <
    99 then (if i.val < 95 then (if i.val < 93 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true
    rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)] else (if i.val < 94 then [(⟨22,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true
    rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else
    [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨74,
    of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)])) else (if i.val < 97 then
    (if i.val < 96 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩,
    false), (⟨74, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨47,
    of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true
    rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]) else (if i.val < 98 then [(⟨22,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true
    rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false),
    (⟨92, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 103 then (if i.val < 101 then (if
    i.val < 100 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false),
    (⟨90, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨83,
    of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true
    rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)]) else (if i.val < 102 then [(⟨22,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true
    rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else
    [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨108,
    of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)])) else (if i.val < 105
    then (if i.val < 104 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩,
    false), (⟨115, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨144,
    of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨138,
    of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)]) else (if i.val < 106
    then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111,
    of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true
    rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else
    [(⟨22, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111,
    of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true
    rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]))))
    else (if i.val < 115 then (if i.val < 111 then (if i.val < 109 then (if i.val < 108 then [(⟨22,
    of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true
    rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true),
    (⟨107, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨23,
    of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]) else (if i.val < 110 then
    [(⟨23, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨24,
    of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 113 then (if i.val < 112 then [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, true)] else [(⟨24, of_decide_eq_true rfl⟩, false), (⟨90,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 114 then [(⟨24, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] else [(⟨25,
    of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true
    rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 119 then (if i.val <
    117 then (if i.val < 116 then [(⟨25, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true
    rfl⟩, true)] else [(⟨25, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false),
    (⟨108, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    118 then [(⟨26, of_decide_eq_true rfl⟩, false), (⟨51, of_decide_eq_true rfl⟩, false), (⟨32,
    of_decide_eq_true rfl⟩, false), (⟨50, of_decide_eq_true rfl⟩, true)] else [(⟨26,
    of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)])) else (if i.val < 121
    then (if i.val < 120 then [(⟨26, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩,
    false), (⟨65, of_decide_eq_true rfl⟩, true)] else [(⟨26, of_decide_eq_true rfl⟩, false), (⟨128,
    of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 122 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true
    rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false),
    (⟨22, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨61,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]))))))

/-- Clause indices `123` through `184` of `clauses`. -/
@[expose]
noncomputable def clausesChunk2 (i : Fin 991) : List (Literal 149) :=
  (if i.val < 154 then (if i.val < 138 then (if i.val < 130 then (if i.val < 126 then
    (if i.val < 124 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩,
    false), (⟨123, of_decide_eq_true rfl⟩, true)] else (if i.val < 125 then [(⟨27,
    of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true
    rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false),
    (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨69,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 128 then (if i.val < 127 then [(⟨27,
    of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true
    rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false),
    (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨3,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 129 then [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨27,
    of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true
    rfl⟩, true)]))) else (if i.val < 134 then (if i.val < 132 then (if i.val < 131 then [(⟨27,
    of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true
    rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, false),
    (⟨123, of_decide_eq_true rfl⟩, true)]) else (if i.val < 133 then [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨48,
    of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨84,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 136 then (if i.val < 135 then [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨117,
    of_decide_eq_true rfl⟩, true)] else [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113,
    of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true
    rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨12, of_decide_eq_true rfl⟩, true)]) else
    (if i.val < 137 then [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨33,
    of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨27,
    of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true
    rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 146 then (if i.val <
    142 then (if i.val < 140 then (if i.val < 139 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨87,
    of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨27,
    of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true
    rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]) else (if i.val < 141 then [(⟨27,
    of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true
    rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else
    [(⟨27, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨10,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 144 then (if i.val < 143 then [(⟨27, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true
    rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 145 then [(⟨27,
    of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, false),
    (⟨126, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 150 then (if i.val < 148 then (if
    i.val < 147 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false),
    (⟨79, of_decide_eq_true rfl⟩, true)] else [(⟨28, of_decide_eq_true rfl⟩, false), (⟨15,
    of_decide_eq_true rfl⟩, false)]) else (if i.val < 149 then [(⟨28, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, false)] else [(⟨28, of_decide_eq_true rfl⟩, false), (⟨37,
    of_decide_eq_true rfl⟩, false)])) else (if i.val < 152 then (if i.val < 151 then [(⟨28,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true
    rfl⟩, false)] else [(⟨29, of_decide_eq_true rfl⟩, false), (⟨2, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 153 then [(⟨29, of_decide_eq_true rfl⟩, false), (⟨8, of_decide_eq_true rfl⟩,
    true)] else [(⟨29, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)])))))
    else (if i.val < 169 then (if i.val < 161 then (if i.val < 157 then (if i.val < 155 then [(⟨29,
    of_decide_eq_true rfl⟩, false), (⟨104, of_decide_eq_true rfl⟩, true)] else (if i.val < 156 then
    [(⟨29, of_decide_eq_true rfl⟩, false), (⟨120, of_decide_eq_true rfl⟩, true)] else [(⟨31,
    of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true
    rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)])) else (if i.val < 159 then (if i.val < 158
    then [(⟨31, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨31,
    of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)]) else (if i.val < 160 then
    [(⟨31, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨31,
    of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true
    rfl⟩, true)]))) else (if i.val < 165 then (if i.val < 163 then (if i.val < 162 then [(⟨31,
    of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true
    rfl⟩, true)] else [(⟨31, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false),
    (⟨90, of_decide_eq_true rfl⟩, true)]) else (if i.val < 164 then [(⟨31, of_decide_eq_true rfl⟩,
    false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨38,
    of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 167 then (if i.val < 166 then [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨13, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨9,
    of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨13,
    of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]) else (if i.val < 168
    then [(⟨32, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨38,
    of_decide_eq_true rfl⟩, true)] else [(⟨32, of_decide_eq_true rfl⟩, false), (⟨119,
    of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 177
    then (if i.val < 173 then (if i.val < 171 then (if i.val < 170 then [(⟨38, of_decide_eq_true
    rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else
    [(⟨111, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, false), (⟨34,
    of_decide_eq_true rfl⟩, false), (⟨142, of_decide_eq_true rfl⟩, true)]) else (if i.val < 172
    then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨111,
    of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨65,
    of_decide_eq_true rfl⟩, false), (⟨125, of_decide_eq_true rfl⟩, true)])) else (if i.val < 175
    then (if i.val < 174 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩,
    true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)]) else
    (if i.val < 176 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩,
    true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨75, of_decide_eq_true rfl⟩, true)]))) else
    (if i.val < 181 then (if i.val < 179 then (if i.val < 178 then [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨113,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 180 then [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨117, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 183 then (if i.val < 182 then [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, false)]) else (if i.val < 184 then
    [(⟨38, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, false), (⟨19, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true
    rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false),
    (⟨89, of_decide_eq_true rfl⟩, true)]))))))

/-- Clause indices `185` through `246` of `clauses`. -/
@[expose]
noncomputable def clausesChunk3 (i : Fin 991) : List (Literal 149) :=
  (if i.val < 216 then (if i.val < 200 then (if
    i.val < 192 then (if i.val < 188 then (if i.val < 186 then [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else (if
    i.val < 187 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false),
    (⟨91, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨56,
    of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 190 then (if i.val < 189 then [(⟨38, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨110, of_decide_eq_true rfl⟩, false), (⟨70,
    of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨145,
    of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 191 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨145,
    of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true
    rfl⟩, true)] else [(⟨39, of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, false),
    (⟨22, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 196 then (if i.val < 194 then (if
    i.val < 193 then [(⟨39, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)]
    else [(⟨39, of_decide_eq_true rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, true)]) else (if
    i.val < 195 then [(⟨39, of_decide_eq_true rfl⟩, false), (⟨100, of_decide_eq_true rfl⟩, true)]
    else [(⟨39, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, false), (⟨60,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 198 then (if i.val < 197 then [(⟨39,
    of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true
    rfl⟩, true)] else [(⟨39, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, false),
    (⟨111, of_decide_eq_true rfl⟩, true)]) else (if i.val < 199 then [(⟨41, of_decide_eq_true rfl⟩,
    false), (⟨78, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] else [(⟨41,
    of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 208
    then (if i.val < 204 then (if i.val < 202 then (if i.val < 201 then [(⟨42, of_decide_eq_true
    rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true
    rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false),
    (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨49,
    of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, true)]) else (if i.val < 203 then
    [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨49, of_decide_eq_true
    rfl⟩, false), (⟨120, of_decide_eq_true rfl⟩, false)] else [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true), (⟨49, of_decide_eq_true rfl⟩, true)])) else (if i.val < 206 then (if i.val < 205
    then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true
    rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, true)] else
    [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true
    rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨120, of_decide_eq_true rfl⟩, false)])
    else (if i.val < 207 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨8,
    of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27,
    of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true
    rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 212 then (if i.val <
    210 then (if i.val < 209 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true
    rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨29,
    of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true), (⟨61, of_decide_eq_true
    rfl⟩, false)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false),
    (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨137,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨29, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 211 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, false), (⟨66, of_decide_eq_true
    rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false),
    (⟨44, of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    214 then (if i.val < 213 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true
    rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, true)] else
    [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨58,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 215 then [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨57, of_decide_eq_true rfl⟩, true)] else [(⟨42,
    of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true
    rfl⟩, true)]))))) else (if i.val < 231 then (if i.val < 223 then (if i.val < 219 then (if i.val
    < 217 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, true)] else (if i.val < 218 then [(⟨42, of_decide_eq_true rfl⟩, false),
    (⟨22, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨42,
    of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 221 then (if i.val < 220 then [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true), (⟨107, of_decide_eq_true rfl⟩, false)] else [(⟨42,
    of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 222 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27,
    of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true
    rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false),
    (⟨85, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨61,
    of_decide_eq_true rfl⟩, false)]))) else (if i.val < 227 then (if i.val < 225 then (if i.val <
    224 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, false), (⟨77,
    of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨42,
    of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true
    rfl⟩, false), (⟨124, of_decide_eq_true rfl⟩, true)]) else (if i.val < 226 then [(⟨42,
    of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨42,
    of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)])) else (if i.val < 229
    then (if i.val < 228 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩,
    true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨21,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 230 then [(⟨42, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, false), (⟨58,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨57, of_decide_eq_true
    rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false),
    (⟨0, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true), (⟨131, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 239
    then (if i.val < 235 then (if i.val < 233 then (if i.val < 232 then [(⟨42, of_decide_eq_true
    rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, false), (⟨137,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨120, of_decide_eq_true
    rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false),
    (⟨54, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true), (⟨137, of_decide_eq_true rfl⟩, true)]) else (if i.val < 234 then
    [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨54,
    of_decide_eq_true rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true), (⟨120, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false),
    (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨24,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 237 then (if i.val < 236 then [(⟨43,
    of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)] else [(⟨44,
    of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, true)]) else (if i.val < 238 then
    [(⟨45, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨56,
    of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨16,
    of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 243
    then (if i.val < 241 then (if i.val < 240 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨45,
    of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 242 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨35,
    of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨45,
    of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 245 then (if i.val < 244 then [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨45,
    of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)]) else (if i.val < 246 then
    [(⟨45, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)] else [(⟨45,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, true)]))))))

/-- Clause indices `247` through `370` of `clauses`. -/
@[expose]
noncomputable def clausesChunk4 (i : Fin 991) : List (Literal 149) :=
  (if i.val < 309 then (if i.val < 278 then (if i.val < 262 then (if i.val < 254 then
    (if i.val < 250 then (if i.val < 248 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨50,
    of_decide_eq_true rfl⟩, true)] else (if i.val < 249 then [(⟨45, of_decide_eq_true rfl⟩, false),
    (⟨52, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨64,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 252 then (if i.val < 251 then [(⟨45,
    of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨45,
    of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, true)]) else (if i.val < 253 then
    [(⟨45, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨45,
    of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 258
    then (if i.val < 256 then (if i.val < 255 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨96,
    of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨108,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 257 then [(⟨45, of_decide_eq_true rfl⟩,
    false), (⟨119, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false),
    (⟨124, of_decide_eq_true rfl⟩, true)])) else (if i.val < 260 then (if i.val < 259 then [(⟨45,
    of_decide_eq_true rfl⟩, false), (⟨122, of_decide_eq_true rfl⟩, true)] else [(⟨45,
    of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true)]) else (if i.val < 261
    then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨45,
    of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true)])))) else (if i.val < 270 then (if i.val < 266 then (if i.val < 264 then (if i.val
    < 263 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, false)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨133,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]) else (if i.val < 265 then
    [(⟨45, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩, false), (⟨1,
    of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨140,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])) else (if i.val < 268
    then (if i.val < 267 then [(⟨69, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩,
    true)] else [(⟨69, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)]) else
    (if i.val < 269 then [(⟨69, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, true)] else [(⟨69, of_decide_eq_true rfl⟩, false), (⟨86,
    of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 274
    then (if i.val < 272 then (if i.val < 271 then [(⟨69, of_decide_eq_true rfl⟩, false), (⟨86,
    of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else [(⟨69,
    of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true), (⟨79, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 273 then [(⟨46, of_decide_eq_true rfl⟩, false), (⟨25,
    of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨46,
    of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 276 then (if i.val < 275 then [(⟨46, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨46,
    of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, true)]) else (if i.val < 277 then
    [(⟨46, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨46,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 293
    then (if i.val < 285 then (if i.val < 281 then (if i.val < 279 then [(⟨46, of_decide_eq_true
    rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true), (⟨71, of_decide_eq_true rfl⟩, true)] else
    (if i.val < 280 then [(⟨46, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩,
    true), (⟨28, of_decide_eq_true rfl⟩, true)] else [(⟨46, of_decide_eq_true rfl⟩, false), (⟨103,
    of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)])) else (if i.val < 283
    then (if i.val < 282 then [(⟨46, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩,
    false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨46, of_decide_eq_true rfl⟩, false), (⟨144,
    of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]) else (if i.val < 284
    then [(⟨47, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨90,
    of_decide_eq_true rfl⟩, true)] else [(⟨47, of_decide_eq_true rfl⟩, false), (⟨31,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 289 then (if i.val < 287 then (if i.val <
    286 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134,
    of_decide_eq_true rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, true)] else [(⟨48,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true
    rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, true)]) else (if i.val < 288 then [(⟨48,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true
    rfl⟩, true), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false),
    (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨85,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 291 then (if i.val < 290 then [(⟨48,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true
    rfl⟩, true), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false),
    (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨22,
    of_decide_eq_true rfl⟩, false)]) else (if i.val < 292 then [(⟨48, of_decide_eq_true rfl⟩,
    false), (⟨34, of_decide_eq_true rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, true)])))) else (if i.val < 301 then (if i.val < 297 then (if i.val <
    295 then (if i.val < 294 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true
    rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 296 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩,
    true), (⟨107, of_decide_eq_true rfl⟩, false)] else [(⟨48, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)])) else (if i.val < 299
    then (if i.val < 298 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩,
    false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false),
    (⟨135, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    300 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, true)] else [(⟨50, of_decide_eq_true rfl⟩, false), (⟨27,
    of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 305
    then (if i.val < 303 then (if i.val < 302 then [(⟨50, of_decide_eq_true rfl⟩, false), (⟨51,
    of_decide_eq_true rfl⟩, true)] else [(⟨50, of_decide_eq_true rfl⟩, false), (⟨112,
    of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]) else (if i.val < 304
    then [(⟨50, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨116,
    of_decide_eq_true rfl⟩, true)] else [(⟨50, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true rfl⟩, true)])) else (if i.val < 307
    then (if i.val < 306 then [(⟨51, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true), (⟨28,
    of_decide_eq_true rfl⟩, true)] else [(⟨51, of_decide_eq_true rfl⟩, false), (⟨26,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨71, of_decide_eq_true
    rfl⟩, false)]) else (if i.val < 308 then [(⟨52, of_decide_eq_true rfl⟩, false), (⟨108,
    of_decide_eq_true rfl⟩, true)] else [(⟨53, of_decide_eq_true rfl⟩, false), (⟨111,
    of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨34, of_decide_eq_true
    rfl⟩, true)])))))) else (if i.val < 340 then (if i.val < 324 then (if i.val < 316 then (if
    i.val < 312 then (if i.val < 310 then [(⟨54, of_decide_eq_true rfl⟩, false), (⟨57,
    of_decide_eq_true rfl⟩, true)] else (if i.val < 311 then [(⟨55, of_decide_eq_true rfl⟩, false),
    (⟨59, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨55,
    of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true rfl⟩, true)])) else (if i.val < 314
    then (if i.val < 313 then [(⟨55, of_decide_eq_true rfl⟩, false), (⟨133, of_decide_eq_true rfl⟩,
    true)] else [(⟨55, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨95,
    of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]) else (if i.val < 315 then
    [(⟨55, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] else [(⟨56,
    of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 320
    then (if i.val < 318 then (if i.val < 317 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨21,
    of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 319 then [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨51,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 322 then (if i.val < 321 then [(⟨56,
    of_decide_eq_true rfl⟩, false), (⟨55, of_decide_eq_true rfl⟩, true)] else [(⟨56,
    of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, true)]) else (if i.val < 323 then
    [(⟨56, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, true)] else [(⟨56,
    of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 332
    then (if i.val < 328 then (if i.val < 326 then (if i.val < 325 then [(⟨56, of_decide_eq_true
    rfl⟩, false), (⟨71, of_decide_eq_true rfl⟩, false)] else [(⟨56, of_decide_eq_true rfl⟩, false),
    (⟨109, of_decide_eq_true rfl⟩, true)]) else (if i.val < 327 then [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨111, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false),
    (⟨128, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 330 then (if i.val < 329 then [(⟨56,
    of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨52, of_decide_eq_true
    rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false),
    (⟨108, of_decide_eq_true rfl⟩, true)]) else (if i.val < 331 then [(⟨56, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)] else
    [(⟨56, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨83,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 336 then (if i.val < 334 then (if i.val <
    333 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨46,
    of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)]) else (if i.val < 335 then
    [(⟨59, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨56,
    of_decide_eq_true rfl⟩, true)] else [(⟨60, of_decide_eq_true rfl⟩, false), (⟨62,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 338 then (if i.val < 337 then [(⟨60,
    of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true
    rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨60, of_decide_eq_true rfl⟩, false),
    (⟨130, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨106,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 339 then [(⟨60, of_decide_eq_true rfl⟩,
    false), (⟨139, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else
    [(⟨128, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨145,
    of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 355
    then (if i.val < 347 then (if i.val < 343 then (if i.val < 341 then [(⟨61, of_decide_eq_true
    rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else
    (if i.val < 342 then [(⟨61, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩,
    true)] else [(⟨61, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, true)])) else
    (if i.val < 345 then (if i.val < 344 then [(⟨62, of_decide_eq_true rfl⟩, false), (⟨103,
    of_decide_eq_true rfl⟩, true)] else [(⟨62, of_decide_eq_true rfl⟩, false), (⟨114,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 346 then [(⟨63, of_decide_eq_true rfl⟩,
    false), (⟨64, of_decide_eq_true rfl⟩, true)] else [(⟨63, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 351 then (if i.val < 349 then (if i.val <
    348 then [(⟨64, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] else
    [(⟨64, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    350 then [(⟨64, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨63,
    of_decide_eq_true rfl⟩, true)] else [(⟨65, of_decide_eq_true rfl⟩, false), (⟨141,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 353 then (if i.val < 352 then [(⟨69,
    of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)] else [(⟨70,
    of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false)]) else (if i.val < 354
    then [(⟨130, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, false), (⟨84,
    of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨98,
    of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 363
    then (if i.val < 359 then (if i.val < 357 then (if i.val < 356 then [(⟨72, of_decide_eq_true
    rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else
    [(⟨72, of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 358 then [(⟨72, of_decide_eq_true rfl⟩,
    false), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨72, of_decide_eq_true rfl⟩, false), (⟨78,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 361 then (if i.val < 360 then [(⟨72,
    of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] else [(⟨72,
    of_decide_eq_true rfl⟩, false), (⟨138, of_decide_eq_true rfl⟩, true)]) else (if i.val < 362
    then [(⟨73, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, true)] else [(⟨73,
    of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 367
    then (if i.val < 365 then (if i.val < 364 then [(⟨73, of_decide_eq_true rfl⟩, false), (⟨106,
    of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, true)] else [(⟨73,
    of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 366 then [(⟨74, of_decide_eq_true rfl⟩, false), (⟨32,
    of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true
    rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)] else [(⟨74, of_decide_eq_true rfl⟩, false),
    (⟨97, of_decide_eq_true rfl⟩, true)])) else (if i.val < 369 then (if i.val < 368 then [(⟨74,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true
    rfl⟩, true)] else [(⟨75, of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 370 then [(⟨75, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩,
    true)] else [(⟨77, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨140,
    of_decide_eq_true rfl⟩, true)])))))))

/-- Clause indices `371` through `432` of `clauses`. -/
@[expose]
noncomputable def clausesChunk5 (i : Fin 991) : List (Literal 149) :=
  (if i.val < 402 then (if i.val
    < 386 then (if i.val < 378 then (if i.val < 374 then (if i.val < 372 then [(⟨77,
    of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true
    rfl⟩, true)] else (if i.val < 373 then [(⟨77, of_decide_eq_true rfl⟩, false), (⟨55,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨77,
    of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true
    rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if i.val < 376 then (if i.val < 375
    then [(⟨77, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] else [(⟨77, of_decide_eq_true rfl⟩, false), (⟨59,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 377 then [(⟨77, of_decide_eq_true rfl⟩,
    false), (⟨95, of_decide_eq_true rfl⟩, true)] else [(⟨77, of_decide_eq_true rfl⟩, false), (⟨143,
    of_decide_eq_true rfl⟩, true), (⟨93, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 382
    then (if i.val < 380 then (if i.val < 379 then [(⟨77, of_decide_eq_true rfl⟩, false), (⟨107,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨77,
    of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 381 then [(⟨77, of_decide_eq_true rfl⟩, false), (⟨117,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true
    rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false),
    (⟨25, of_decide_eq_true rfl⟩, false), (⟨72, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    384 then (if i.val < 383 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true
    rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false), (⟨50, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 385 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩,
    true)] else [(⟨78, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨87,
    of_decide_eq_true rfl⟩, true)])))) else (if i.val < 394 then (if i.val < 390 then (if i.val <
    388 then (if i.val < 387 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true
    rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false),
    (⟨70, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    389 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨88, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false), (⟨106,
    of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)])) else (if i.val < 392
    then (if i.val < 391 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨112, of_decide_eq_true rfl⟩,
    false), (⟨79, of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 393
    then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, false), (⟨84,
    of_decide_eq_true rfl⟩, true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨27,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 398 then (if i.val < 396 then (if i.val <
    395 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else
    [(⟨79, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    397 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] else
    [(⟨79, of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    400 then (if i.val < 399 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true
    rfl⟩, true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 401 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩,
    true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨122, of_decide_eq_true rfl⟩, true)])))))
    else (if i.val < 417 then (if i.val < 409 then (if i.val < 405 then (if i.val < 403 then [(⟨79,
    of_decide_eq_true rfl⟩, false), (⟨124, of_decide_eq_true rfl⟩, true)] else (if i.val < 404 then
    [(⟨79, of_decide_eq_true rfl⟩, false), (⟨138, of_decide_eq_true rfl⟩, true)] else [(⟨79,
    of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)])) else (if i.val < 407
    then (if i.val < 406 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩,
    false), (⟨7, of_decide_eq_true rfl⟩, true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨3,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]) else (if i.val < 408
    then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨67,
    of_decide_eq_true rfl⟩, false)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨99,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 413 then (if i.val < 411 then (if i.val <
    410 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨126,
    of_decide_eq_true rfl⟩, true)] else [(⟨70, of_decide_eq_true rfl⟩, false), (⟨110,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 412 then [(⟨113, of_decide_eq_true rfl⟩,
    false), (⟨18, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, false)] else
    [(⟨113, of_decide_eq_true rfl⟩, false), (⟨18, of_decide_eq_true rfl⟩, false), (⟨92,
    of_decide_eq_true rfl⟩, false)])) else (if i.val < 415 then (if i.val < 414 then [(⟨80,
    of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true
    rfl⟩, true)] else [(⟨80, of_decide_eq_true rfl⟩, false), (⟨19, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 416 then [(⟨80, of_decide_eq_true rfl⟩, false), (⟨139, of_decide_eq_true rfl⟩,
    true)] else [(⟨80, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, true)]))))
    else (if i.val < 425 then (if i.val < 421 then (if i.val < 419 then (if i.val < 418 then [(⟨85,
    of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨146, of_decide_eq_true
    rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false),
    (⟨70, of_decide_eq_true rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, true)] else [(⟨85,
    of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨146, of_decide_eq_true
    rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false),
    (⟨70, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, true)]) else (if i.val < 420
    then [(⟨85, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨146,
    of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true
    rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨107, of_decide_eq_true rfl⟩, false)] else
    [(⟨81, of_decide_eq_true rfl⟩, false), (⟨35, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    423 then (if i.val < 422 then [(⟨82, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true
    rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨82, of_decide_eq_true rfl⟩, false),
    (⟨40, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    424 then [(⟨82, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, false), (⟨97,
    of_decide_eq_true rfl⟩, true)] else [(⟨82, of_decide_eq_true rfl⟩, false), (⟨35,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 429 then (if i.val < 427 then (if i.val <
    426 then [(⟨90, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨113,
    of_decide_eq_true rfl⟩, true)] else [(⟨82, of_decide_eq_true rfl⟩, false), (⟨99,
    of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩, true)]) else (if i.val < 428 then
    [(⟨82, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨117,
    of_decide_eq_true rfl⟩, true)] else [(⟨83, of_decide_eq_true rfl⟩, false), (⟨32,
    of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)])) else (if i.val < 431
    then (if i.val < 430 then [(⟨83, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩,
    false), (⟨73, of_decide_eq_true rfl⟩, true)] else [(⟨83, of_decide_eq_true rfl⟩, false), (⟨27,
    of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)]) else (if i.val < 432 then
    [(⟨27, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨83,
    of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)] else [(⟨83,
    of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true
    rfl⟩, true)]))))))

/-- Clause indices `433` through `494` of `clauses`. -/
@[expose]
noncomputable def clausesChunk6 (i : Fin 991) : List (Literal 149) :=
  (if i.val < 464 then (if i.val < 448 then (if i.val < 440 then (if
    i.val < 436 then (if i.val < 434 then [(⟨83, of_decide_eq_true rfl⟩, false), (⟨39,
    of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)] else (if i.val < 435 then
    [(⟨83, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨83,
    of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, true)])) else (if i.val < 438
    then (if i.val < 437 then [(⟨83, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩,
    true)] else [(⟨83, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨87,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 439 then [(⟨83, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨75, of_decide_eq_true rfl⟩, true)] else [(⟨84,
    of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 444
    then (if i.val < 442 then (if i.val < 441 then [(⟨84, of_decide_eq_true rfl⟩, false), (⟨17,
    of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨84,
    of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 443 then [(⟨85, of_decide_eq_true rfl⟩, false), (⟨30,
    of_decide_eq_true rfl⟩, true)] else [(⟨85, of_decide_eq_true rfl⟩, false), (⟨143,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 446 then (if i.val < 445 then [(⟨85,
    of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true
    rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] else [(⟨85, of_decide_eq_true rfl⟩, false),
    (⟨130, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨134,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 447 then [(⟨85, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)] else [(⟨24,
    of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true
    rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 456 then (if i.val <
    452 then (if i.val < 450 then (if i.val < 449 then [(⟨86, of_decide_eq_true rfl⟩, false), (⟨48,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true
    rfl⟩, true), (⟨77, of_decide_eq_true rfl⟩, true)] else [(⟨86, of_decide_eq_true rfl⟩, false),
    (⟨48, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    451 then [(⟨86, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] else [(⟨86, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)])) else (if i.val < 454 then
    (if i.val < 453 then [(⟨86, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, true)] else [(⟨86, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)]) else (if i.val < 455 then
    [(⟨86, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨99,
    of_decide_eq_true rfl⟩, true)] else [(⟨87, of_decide_eq_true rfl⟩, false), (⟨86,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 460 then (if i.val < 458 then (if i.val <
    457 then [(⟨88, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true)] else
    [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨38,
    of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)]) else (if i.val < 459 then
    [(⟨89, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, true)] else [(⟨89, of_decide_eq_true rfl⟩, false), (⟨40,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 462 then (if i.val < 461 then [(⟨90,
    of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] else [(⟨90,
    of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, true)]) else (if i.val < 463 then
    [(⟨90, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)] else [(⟨90,
    of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 479
    then (if i.val < 471 then (if i.val < 467 then (if i.val < 465 then [(⟨90, of_decide_eq_true
    rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)] else (if i.val < 466 then [(⟨90,
    of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, true)] else [(⟨90,
    of_decide_eq_true rfl⟩, false), (⟨125, of_decide_eq_true rfl⟩, true)])) else (if i.val < 469
    then (if i.val < 468 then [(⟨90, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩,
    true)] else [(⟨90, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 470 then [(⟨90, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)] else [(⟨24,
    of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true
    rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, false)]))) else (if i.val < 475 then (if i.val < 473 then (if i.val <
    472 then [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true
    rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨24, of_decide_eq_true rfl⟩, false),
    (⟨113, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 474 then [(⟨91, of_decide_eq_true rfl⟩, false), (⟨4,
    of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true
    rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true rfl⟩, false),
    (⟨13, of_decide_eq_true rfl⟩, false), (⟨9, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    477 then (if i.val < 476 then [(⟨91, of_decide_eq_true rfl⟩, false), (⟨19, of_decide_eq_true
    rfl⟩, true)] else [(⟨91, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 478 then [(⟨91, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩,
    true)] else [(⟨91, of_decide_eq_true rfl⟩, false), (⟨80, of_decide_eq_true rfl⟩, false), (⟨56,
    of_decide_eq_true rfl⟩, true)])))) else (if i.val < 487 then (if i.val < 483 then (if i.val <
    481 then (if i.val < 480 then [(⟨128, of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true
    rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else
    [(⟨91, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, false), (⟨60,
    of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)]) else (if i.val < 482 then
    [(⟨91, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, false), (⟨127,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨91,
    of_decide_eq_true rfl⟩, false), (⟨127, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true
    rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)])) else
    (if i.val < 485 then (if i.val < 484 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨3,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true
    rfl⟩, false)]) else (if i.val < 486 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨69,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true
    rfl⟩, false)]))) else (if i.val < 491 then (if i.val < 489 then (if i.val < 488 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true
    rfl⟩, false)] else [(⟨110, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩,
    false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)]) else (if
    i.val < 490 then [(⟨92, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false),
    (⟨84, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)] else [(⟨92,
    of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 493 then (if i.val < 492 then [(⟨92, of_decide_eq_true rfl⟩,
    false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨134,
    of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨92,
    of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true
    rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 494 then [(⟨92, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩,
    false), (⟨64, of_decide_eq_true rfl⟩, true)] else [(⟨92, of_decide_eq_true rfl⟩, false), (⟨100,
    of_decide_eq_true rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, true)]))))))

/-- Clause indices `495` through `556` of `clauses`. -/
@[expose]
noncomputable def clausesChunk7 (i : Fin 991) : List (Literal 149) :=
  (if i.val < 526 then (if i.val < 510 then
    (if i.val < 502 then (if i.val < 498 then (if i.val < 496 then [(⟨92, of_decide_eq_true rfl⟩,
    false), (⟨102, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)] else (if
    i.val < 497 then [(⟨92, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, false),
    (⟨138, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨71,
    of_decide_eq_true rfl⟩, true), (⟨116, of_decide_eq_true rfl⟩, true)])) else (if i.val < 500
    then (if i.val < 499 then [(⟨24, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩,
    false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true), (⟨83,
    of_decide_eq_true rfl⟩, true)] else [(⟨113, of_decide_eq_true rfl⟩, true), (⟨33,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 501 then [(⟨129, of_decide_eq_true rfl⟩,
    true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨25,
    of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, true), (⟨11,
    of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨56, of_decide_eq_true
    rfl⟩, true)]))) else (if i.val < 506 then (if i.val < 504 then (if i.val < 503 then [(⟨129,
    of_decide_eq_true rfl⟩, true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true
    rfl⟩, true), (⟨86, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] else
    [(⟨129, of_decide_eq_true rfl⟩, true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69,
    of_decide_eq_true rfl⟩, true), (⟨86, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 505 then [(⟨129, of_decide_eq_true rfl⟩, true), (⟨11,
    of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨98, of_decide_eq_true
    rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, true),
    (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨98,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])) else (if i.val < 508
    then (if i.val < 507 then [(⟨94, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩,
    true)] else [(⟨95, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨59,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 509 then [(⟨95, of_decide_eq_true rfl⟩,
    false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, true)] else [(⟨95,
    of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true)])))) else (if i.val < 518 then (if i.val < 514 then (if i.val < 512 then (if i.val
    < 511 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else
    [(⟨96, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨123,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 513 then [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] else [(⟨96, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 516 then (if i.val < 515 then [(⟨96, of_decide_eq_true rfl⟩,
    false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)] else [(⟨96, of_decide_eq_true rfl⟩, false), (⟨65,
    of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true rfl⟩, true)]) else (if i.val < 517
    then [(⟨96, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨82,
    of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] else [(⟨96,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true
    rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 522 then (if i.val <
    520 then (if i.val < 519 then [(⟨96, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true
    rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨96, of_decide_eq_true rfl⟩, false),
    (⟨129, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    521 then [(⟨96, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨6,
    of_decide_eq_true rfl⟩, true)] else [(⟨96, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 524 then (if i.val < 523 then [(⟨97, of_decide_eq_true rfl⟩,
    false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨97,
    of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 525 then [(⟨97, of_decide_eq_true rfl⟩, false), (⟨41,
    of_decide_eq_true rfl⟩, true)] else [(⟨97, of_decide_eq_true rfl⟩, false), (⟨89,
    of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 541 then (if i.val < 533 then (if i.val <
    529 then (if i.val < 527 then [(⟨97, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true
    rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] else (if i.val < 528 then [(⟨97,
    of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true
    rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨97, of_decide_eq_true rfl⟩, false),
    (⟨130, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    531 then (if i.val < 530 then [(⟨97, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true
    rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else
    [(⟨98, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩, false), (⟨131,
    of_decide_eq_true rfl⟩, false), (⟨120, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true
    rfl⟩, false)]) else (if i.val < 532 then [(⟨98, of_decide_eq_true rfl⟩, false), (⟨66,
    of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, true)] else [(⟨98,
    of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 537
    then (if i.val < 535 then (if i.val < 534 then [(⟨98, of_decide_eq_true rfl⟩, false), (⟨108,
    of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else [(⟨98,
    of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true
    rfl⟩, true), (⟨138, of_decide_eq_true rfl⟩, true)]) else (if i.val < 536 then [(⟨98,
    of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true
    rfl⟩, true), (⟨138, of_decide_eq_true rfl⟩, true)] else [(⟨99, of_decide_eq_true rfl⟩, false),
    (⟨25, of_decide_eq_true rfl⟩, true)])) else (if i.val < 539 then (if i.val < 538 then [(⟨99,
    of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] else [(⟨99,
    of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true rfl⟩, true)]) else (if i.val < 540
    then [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨11,
    of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)] else [(⟨24,
    of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true
    rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨61,
    of_decide_eq_true rfl⟩, false)])))) else (if i.val < 549 then (if i.val < 545 then (if i.val <
    543 then (if i.val < 542 then [(⟨26, of_decide_eq_true rfl⟩, false), (⟨100, of_decide_eq_true
    rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] else
    [(⟨101, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    544 then [(⟨102, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, true)] else [(⟨103, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 547 then (if i.val < 546 then [(⟨103, of_decide_eq_true rfl⟩,
    false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)] else [(⟨104,
    of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)]) else (if i.val < 548 then
    [(⟨104, of_decide_eq_true rfl⟩, false), (⟨49, of_decide_eq_true rfl⟩, false)] else [(⟨104,
    of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, false), (⟨2, of_decide_eq_true
    rfl⟩, true)]))) else (if i.val < 553 then (if i.val < 551 then (if i.val < 550 then [(⟨105,
    of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)] else [(⟨105,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)]) else (if i.val < 552
    then [(⟨105, of_decide_eq_true rfl⟩, false), (⟨100, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨73,
    of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)])) else (if i.val < 555
    then (if i.val < 554 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true
    rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨112, of_decide_eq_true rfl⟩,
    true)]) else (if i.val < 556 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨82,
    of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] else [(⟨106,
    of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true
    rfl⟩, true)]))))))

/-- Clause indices `557` through `618` of `clauses`. -/
@[expose]
noncomputable def clausesChunk8 (i : Fin 991) : List (Literal 149) :=
  (if i.val < 588 then (if i.val < 572 then (if i.val < 564 then (if
    i.val < 560 then (if i.val < 558 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨92,
    of_decide_eq_true rfl⟩, false), (⟨52, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true
    rfl⟩, true)] else (if i.val < 559 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨92,
    of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true
    rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, false),
    (⟨84, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    562 then (if i.val < 561 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true
    rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false),
    (⟨119, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    563 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨119,
    of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨106,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true
    rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 568 then (if i.val < 566
    then (if i.val < 565 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true
    rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false),
    (⟨143, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    567 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨143,
    of_decide_eq_true rfl⟩, false), (⟨88, of_decide_eq_true rfl⟩, true)])) else (if i.val < 570
    then (if i.val < 569 then [(⟨107, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩,
    true)] else [(⟨107, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)]) else
    (if i.val < 571 then [(⟨107, of_decide_eq_true rfl⟩, false), (⟨55, of_decide_eq_true rfl⟩,
    true)] else [(⟨107, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)]))))
    else (if i.val < 580 then (if i.val < 576 then (if i.val < 574 then (if i.val < 573 then
    [(⟨107, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, true), (⟨3,
    of_decide_eq_true rfl⟩, false)] else [(⟨107, of_decide_eq_true rfl⟩, false), (⟨76,
    of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 575 then
    [(⟨108, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨113,
    of_decide_eq_true rfl⟩, true)] else [(⟨108, of_decide_eq_true rfl⟩, false), (⟨10,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 578 then (if i.val < 577 then [(⟨108,
    of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)] else [(⟨108,
    of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 579 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨90,
    of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨108,
    of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨29, of_decide_eq_true
    rfl⟩, false)]))) else (if i.val < 584 then (if i.val < 582 then (if i.val < 581 then [(⟨108,
    of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨69, of_decide_eq_true
    rfl⟩, false)] else [(⟨108, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true),
    (⟨61, of_decide_eq_true rfl⟩, false)]) else (if i.val < 583 then [(⟨108, of_decide_eq_true
    rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, false)] else
    [(⟨108, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨93,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 586 then (if i.val < 585 then [(⟨108,
    of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true
    rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩,
    false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]) else (if
    i.val < 587 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false),
    (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨108,
    of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 603
    then (if i.val < 595 then (if i.val < 591 then (if i.val < 589 then [(⟨108, of_decide_eq_true
    rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)] else
    (if i.val < 590 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩,
    false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else
    [(⟨108, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨107,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if i.val < 593
    then (if i.val < 592 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true
    rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false),
    (⟨33, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    594 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] else
    [(⟨111, of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩, true)]))) else (if i.val
    < 599 then (if i.val < 597 then (if i.val < 596 then [(⟨111, of_decide_eq_true rfl⟩, false),
    (⟨75, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨82,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 598 then [(⟨111, of_decide_eq_true rfl⟩,
    false), (⟨113, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false),
    (⟨119, of_decide_eq_true rfl⟩, true)])) else (if i.val < 601 then (if i.val < 600 then [(⟨111,
    of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)] else [(⟨111,
    of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 602 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨128,
    of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)] else [(⟨111,
    of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true
    rfl⟩, true)])))) else (if i.val < 611 then (if i.val < 607 then (if i.val < 605 then (if i.val
    < 604 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨17,
    of_decide_eq_true rfl⟩, true), (⟨16, of_decide_eq_true rfl⟩, true)] else [(⟨113,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 606 then [(⟨113, of_decide_eq_true rfl⟩, false), (⟨64,
    of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨113,
    of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, true)])) else (if i.val < 609
    then (if i.val < 608 then [(⟨113, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩,
    false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨90, of_decide_eq_true rfl⟩, false), (⟨113,
    of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]) else (if i.val < 610
    then [(⟨113, of_decide_eq_true rfl⟩, false), (⟨94, of_decide_eq_true rfl⟩, false), (⟨22,
    of_decide_eq_true rfl⟩, true)] else [(⟨113, of_decide_eq_true rfl⟩, false), (⟨106,
    of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 615
    then (if i.val < 613 then (if i.val < 612 then [(⟨113, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨133, of_decide_eq_true
    rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨113, of_decide_eq_true rfl⟩, false),
    (⟨130, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    614 then [(⟨114, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨115,
    of_decide_eq_true rfl⟩, true)] else [(⟨114, of_decide_eq_true rfl⟩, false), (⟨37,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 617 then (if i.val < 616 then [(⟨114,
    of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)] else [(⟨115, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 618 then [(⟨115, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩,
    true), (⟨71, of_decide_eq_true rfl⟩, true)] else [(⟨116, of_decide_eq_true rfl⟩, false), (⟨62,
    of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]))))))

/-- Clause indices `619` through `742` of `clauses`. -/
@[expose]
noncomputable def clausesChunk9 (i : Fin 991) : List (Literal 149) :=
  (if i.val <
    681 then (if i.val < 650 then (if i.val < 634 then (if i.val < 626 then (if i.val < 622 then
    (if i.val < 620 then [(⟨116, of_decide_eq_true rfl⟩, false), (⟨71, of_decide_eq_true rfl⟩,
    false)] else (if i.val < 621 then [(⟨116, of_decide_eq_true rfl⟩, false), (⟨135,
    of_decide_eq_true rfl⟩, true)] else [(⟨116, of_decide_eq_true rfl⟩, false), (⟨115,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])) else (if i.val < 624
    then (if i.val < 623 then [(⟨117, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩,
    true)] else [(⟨117, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false),
    (⟨129, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 625 then [(⟨117, of_decide_eq_true rfl⟩,
    false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨101,
    of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨117,
    of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true
    rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 630 then (if i.val < 628 then (if i.val <
    627 then [(⟨117, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true
    rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false),
    (⟨117, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨29,
    of_decide_eq_true rfl⟩, false)]) else (if i.val < 629 then [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, false)] else [(⟨130,
    of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true
    rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, false)])) else
    (if i.val < 632 then (if i.val < 631 then [(⟨130, of_decide_eq_true rfl⟩, false), (⟨10,
    of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true
    rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false)] else [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 633
    then [(⟨117, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨89,
    of_decide_eq_true rfl⟩, true)] else [(⟨117, of_decide_eq_true rfl⟩, false), (⟨130,
    of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true
    rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 642 then (if i.val <
    638 then (if i.val < 636 then (if i.val < 635 then [(⟨117, of_decide_eq_true rfl⟩, false),
    (⟨143, of_decide_eq_true rfl⟩, false), (⟨118, of_decide_eq_true rfl⟩, true)] else [(⟨118,
    of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)]) else (if i.val < 637
    then [(⟨118, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true)] else [(⟨119,
    of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)])) else (if i.val < 640
    then (if i.val < 639 then [(⟨120, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩,
    true)] else [(⟨120, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)]) else
    (if i.val < 641 then [(⟨120, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩,
    true)] else [(⟨120, of_decide_eq_true rfl⟩, false), (⟨57, of_decide_eq_true rfl⟩, true)])))
    else (if i.val < 646 then (if i.val < 644 then (if i.val < 643 then [(⟨120, of_decide_eq_true
    rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨120, of_decide_eq_true rfl⟩, false),
    (⟨131, of_decide_eq_true rfl⟩, true)]) else (if i.val < 645 then [(⟨120, of_decide_eq_true
    rfl⟩, false), (⟨137, of_decide_eq_true rfl⟩, true)] else [(⟨124, of_decide_eq_true rfl⟩,
    false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 648 then (if i.val < 647 then [(⟨124,
    of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, true)] else [(⟨124,
    of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true
    rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true), (⟨98, of_decide_eq_true rfl⟩, true)]) else
    (if i.val < 649 then [(⟨124, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩,
    false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else
    [(⟨121, of_decide_eq_true rfl⟩, false), (⟨30, of_decide_eq_true rfl⟩, false), (⟨85,
    of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 665 then (if i.val < 657 then (if i.val <
    653 then (if i.val < 651 then [(⟨121, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true
    rfl⟩, true)] else (if i.val < 652 then [(⟨121, of_decide_eq_true rfl⟩, false), (⟨145,
    of_decide_eq_true rfl⟩, true)] else [(⟨122, of_decide_eq_true rfl⟩, false), (⟨1,
    of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 655 then (if i.val < 654 then [(⟨122, of_decide_eq_true rfl⟩,
    false), (⟨12, of_decide_eq_true rfl⟩, true)] else [(⟨122, of_decide_eq_true rfl⟩, false), (⟨27,
    of_decide_eq_true rfl⟩, true), (⟨136, of_decide_eq_true rfl⟩, true)]) else (if i.val < 656 then
    [(⟨122, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true), (⟨135,
    of_decide_eq_true rfl⟩, true)] else [(⟨122, of_decide_eq_true rfl⟩, false), (⟨140,
    of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)]))) else (if i.val < 661 then (if i.val < 659 then (if i.val < 658 then [(⟨123,
    of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true
    rfl⟩, true)] else [(⟨123, of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩, false),
    (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 660 then [(⟨123, of_decide_eq_true
    rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)] else [(⟨123, of_decide_eq_true rfl⟩, false),
    (⟨51, of_decide_eq_true rfl⟩, true)])) else (if i.val < 663 then (if i.val < 662 then [(⟨123,
    of_decide_eq_true rfl⟩, false), (⟨100, of_decide_eq_true rfl⟩, true)] else [(⟨125,
    of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true
    rfl⟩, false), (⟨105, of_decide_eq_true rfl⟩, true)]) else (if i.val < 664 then [(⟨125,
    of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true
    rfl⟩, true)] else [(⟨125, of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩,
    true)])))) else (if i.val < 673 then (if i.val < 669 then (if i.val < 667 then (if i.val < 666
    then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨2, of_decide_eq_true rfl⟩, false), (⟨29,
    of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨3,
    of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, true)]) else (if i.val < 668 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨66, of_decide_eq_true rfl⟩, false), (⟨29,
    of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨76,
    of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, true)])) else (if i.val < 671 then
    (if i.val < 670 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩,
    false), (⟨29, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨0,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 672 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨1, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨7,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 677 then (if i.val < 675 then (if i.val <
    674 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨8, of_decide_eq_true rfl⟩, true)] else
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    676 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] else
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    679 then (if i.val < 678 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true
    rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 680 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨55, of_decide_eq_true rfl⟩,
    true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]))))))
    else (if i.val < 712 then (if i.val < 696 then (if i.val < 688 then (if i.val < 684 then (if
    i.val < 682 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨58, of_decide_eq_true rfl⟩, true)]
    else (if i.val < 683 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩,
    true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)])) else
    (if i.val < 686 then (if i.val < 685 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨95,
    of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨122,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 687 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨124, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨131, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 692 then (if i.val < 690 then (if
    i.val < 689 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, true)]
    else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨133, of_decide_eq_true rfl⟩, true)]) else (if
    i.val < 691 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨137, of_decide_eq_true rfl⟩, true)]
    else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩, true)])) else (if
    i.val < 694 then (if i.val < 693 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨29,
    of_decide_eq_true rfl⟩, true), (⟨49, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨104, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true
    rfl⟩, true)]) else (if i.val < 695 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨120,
    of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)] else [(⟨127,
    of_decide_eq_true rfl⟩, false), (⟨13, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true
    rfl⟩, true)])))) else (if i.val < 704 then (if i.val < 700 then (if i.val < 698 then (if i.val
    < 697 then [(⟨127, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)] else
    [(⟨127, of_decide_eq_true rfl⟩, false), (⟨109, of_decide_eq_true rfl⟩, false), (⟨4,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 699 then [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨3, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨128,
    of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true
    rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)])) else (if i.val < 702 then (if i.val < 701
    then [(⟨128, of_decide_eq_true rfl⟩, false), (⟨12, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨92,
    of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true
    rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)]) else (if i.val < 703 then [(⟨128,
    of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true
    rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, true)] else
    [(⟨128, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨69,
    of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true
    rfl⟩, true)]))) else (if i.val < 708 then (if i.val < 706 then (if i.val < 705 then [(⟨128,
    of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨141, of_decide_eq_true
    rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false),
    (⟨135, of_decide_eq_true rfl⟩, true)]) else (if i.val < 707 then [(⟨129, of_decide_eq_true
    rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else
    [(⟨129, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨5,
    of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)])) else (if i.val < 710
    then (if i.val < 709 then [(⟨129, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩,
    true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true rfl⟩, true)]) else
    (if i.val < 711 then [(⟨129, of_decide_eq_true rfl⟩, false), (⟨127, of_decide_eq_true rfl⟩,
    true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)])))))
    else (if i.val < 727 then (if i.val < 719 then (if i.val < 715 then (if i.val < 713 then
    [(⟨129, of_decide_eq_true rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, false), (⟨39,
    of_decide_eq_true rfl⟩, true)] else (if i.val < 714 then [(⟨129, of_decide_eq_true rfl⟩,
    false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨78,
    of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨67,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)])) else (if i.val < 717
    then (if i.val < 716 then [(⟨129, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true
    rfl⟩, false), (⟨19, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false),
    (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨80,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 718 then [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨121, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false),
    (⟨129, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 723 then (if i.val < 721 then (if
    i.val < 720 then [(⟨130, of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, false),
    (⟨113, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨130,
    of_decide_eq_true rfl⟩, false), (⟨114, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true
    rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)]) else (if i.val < 722 then [(⟨130,
    of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true
    rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩,
    false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)])) else (if
    i.val < 725 then (if i.val < 724 then [(⟨134, of_decide_eq_true rfl⟩, false), (⟨68,
    of_decide_eq_true rfl⟩, true)] else [(⟨134, of_decide_eq_true rfl⟩, false), (⟨68,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 726 then [(⟨134, of_decide_eq_true rfl⟩,
    false), (⟨101, of_decide_eq_true rfl⟩, true)] else [(⟨134, of_decide_eq_true rfl⟩, false),
    (⟨129, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 735 then (if i.val < 731 then (if
    i.val < 729 then (if i.val < 728 then [(⟨134, of_decide_eq_true rfl⟩, false), (⟨135,
    of_decide_eq_true rfl⟩, true)] else [(⟨135, of_decide_eq_true rfl⟩, false), (⟨129,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 730 then [(⟨135, of_decide_eq_true rfl⟩,
    false), (⟨87, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨135,
    of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 733 then (if i.val < 732 then [(⟨136, of_decide_eq_true rfl⟩,
    false), (⟨65, of_decide_eq_true rfl⟩, true)] else [(⟨136, of_decide_eq_true rfl⟩, false),
    (⟨130, of_decide_eq_true rfl⟩, true)]) else (if i.val < 734 then [(⟨136, of_decide_eq_true
    rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)] else [(⟨136, of_decide_eq_true rfl⟩,
    false), (⟨141, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 739 then (if i.val < 737 then
    (if i.val < 736 then [(⟨138, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩,
    false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨138,
    of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true
    rfl⟩, true), (⟨56, of_decide_eq_true rfl⟩, true)]) else (if i.val < 738 then [(⟨138,
    of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true
    rfl⟩, true)] else [(⟨138, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false),
    (⟨22, of_decide_eq_true rfl⟩, true)])) else (if i.val < 741 then (if i.val < 740 then [(⟨138,
    of_decide_eq_true rfl⟩, false), (⟨67, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true
    rfl⟩, true)] else [(⟨138, of_decide_eq_true rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 742 then [(⟨138, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩,
    true)] else [(⟨138, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩,
    true)])))))))

/-- Clause indices `743` through `866` of `clauses`. -/
@[expose]
noncomputable def clausesChunk10 (i : Fin 991) : List (Literal 149) :=
  (if i.val < 805 then (if i.val < 774 then (if i.val <
    758 then (if i.val < 750 then (if i.val < 746 then (if i.val < 744 then [(⟨138,
    of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else (if i.val < 745 then
    [(⟨138, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨7,
    of_decide_eq_true rfl⟩, true)] else [(⟨138, of_decide_eq_true rfl⟩, false), (⟨89,
    of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)])) else (if i.val < 748
    then (if i.val < 747 then [(⟨138, of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true
    rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)] else [(⟨139, of_decide_eq_true rfl⟩, false),
    (⟨129, of_decide_eq_true rfl⟩, true)]) else (if i.val < 749 then [(⟨140, of_decide_eq_true
    rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else
    [(⟨140, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, true)]))) else (if i.val
    < 754 then (if i.val < 752 then (if i.val < 751 then [(⟨141, of_decide_eq_true rfl⟩, false),
    (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨143, of_decide_eq_true rfl⟩, false), (⟨99,
    of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)]) else (if i.val < 753 then
    [(⟨143, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨11,
    of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨128,
    of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true
    rfl⟩, true)])) else (if i.val < 756 then (if i.val < 755 then [(⟨145, of_decide_eq_true rfl⟩,
    false), (⟨30, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨128,
    of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨30, of_decide_eq_true
    rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)]) else (if i.val < 757 then [(⟨128,
    of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true
    rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩,
    false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, true)])))) else
    (if i.val < 766 then (if i.val < 762 then (if i.val < 760 then (if i.val < 759 then [(⟨146,
    of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true
    rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else
    [(⟨146, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    761 then [(⟨146, of_decide_eq_true rfl⟩, false), (⟨34, of_decide_eq_true rfl⟩, true)] else
    [(⟨82, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨44,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 764 then (if i.val < 763 then [(⟨146,
    of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true
    rfl⟩, true)] else [(⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩,
    false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, true)]) else (if
    i.val < 765 then [(⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false),
    (⟨129, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨146,
    of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true
    rfl⟩, true)]))) else (if i.val < 770 then (if i.val < 768 then (if i.val < 767 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, true)]) else (if i.val < 769 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨5, of_decide_eq_true rfl⟩, false)])) else (if i.val < 772
    then (if i.val < 771 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨6, of_decide_eq_true rfl⟩,
    true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)]) else
    (if i.val < 773 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨8, of_decide_eq_true rfl⟩,
    true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨9, of_decide_eq_true rfl⟩, true)])))))
    else (if i.val < 789 then (if i.val < 781 then (if i.val < 777 then (if i.val < 775 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)] else (if i.val <
    776 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, true)] else
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨12, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    779 then (if i.val < 778 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨13, of_decide_eq_true
    rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 780 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩,
    true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨16, of_decide_eq_true rfl⟩, false)])))
    else (if i.val < 785 then (if i.val < 783 then (if i.val < 782 then [(⟨126, of_decide_eq_true
    rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨18, of_decide_eq_true rfl⟩, false)]) else (if i.val < 784 then [(⟨126, of_decide_eq_true
    rfl⟩, false), (⟨19, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨20, of_decide_eq_true rfl⟩, true)])) else (if i.val < 787 then (if i.val < 786 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]) else (if i.val < 788 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 797
    then (if i.val < 793 then (if i.val < 791 then (if i.val < 790 then [(⟨126, of_decide_eq_true
    rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨27, of_decide_eq_true rfl⟩, true)]) else (if i.val < 792 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨28, of_decide_eq_true rfl⟩, false)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨30, of_decide_eq_true rfl⟩, true)])) else (if i.val < 795 then (if i.val < 794 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨31, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, true)]) else (if i.val < 796 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨34, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 801
    then (if i.val < 799 then (if i.val < 798 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨35,
    of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨36,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 800 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨37, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨38,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 803 then (if i.val < 802 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, true)]) else (if i.val < 804 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨42, of_decide_eq_true rfl⟩, true)])))))) else (if i.val < 836
    then (if i.val < 820 then (if i.val < 812 then (if i.val < 808 then (if i.val < 806 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, true)] else (if i.val <
    807 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, true)] else
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    810 then (if i.val < 809 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨46, of_decide_eq_true
    rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 811 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩,
    true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨50, of_decide_eq_true rfl⟩, true)])))
    else (if i.val < 816 then (if i.val < 814 then (if i.val < 813 then [(⟨126, of_decide_eq_true
    rfl⟩, false), (⟨51, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨52, of_decide_eq_true rfl⟩, true)]) else (if i.val < 815 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨53, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨54,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 818 then (if i.val < 817 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨55, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]) else (if i.val < 819 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨57, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨58, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 828
    then (if i.val < 824 then (if i.val < 822 then (if i.val < 821 then [(⟨126, of_decide_eq_true
    rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨60, of_decide_eq_true rfl⟩, true)]) else (if i.val < 823 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨62, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨63,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 826 then (if i.val < 825 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩, true)]) else (if i.val < 827 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨71, of_decide_eq_true rfl⟩, false)]))) else (if i.val < 832
    then (if i.val < 830 then (if i.val < 829 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨72,
    of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨73,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 831 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨74, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨75,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 834 then (if i.val < 833 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true)]) else (if i.val < 835 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨80, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 851
    then (if i.val < 843 then (if i.val < 839 then (if i.val < 837 then [(⟨126, of_decide_eq_true
    rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, true)] else (if i.val < 838 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)])) else (if i.val < 841
    then (if i.val < 840 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩,
    true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)]) else
    (if i.val < 842 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩,
    true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)])))
    else (if i.val < 847 then (if i.val < 845 then (if i.val < 844 then [(⟨126, of_decide_eq_true
    rfl⟩, false), (⟨88, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨89, of_decide_eq_true rfl⟩, true)]) else (if i.val < 846 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨91,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 849 then (if i.val < 848 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, true)]) else (if i.val < 850 then
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨96, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 859
    then (if i.val < 855 then (if i.val < 853 then (if i.val < 852 then [(⟨126, of_decide_eq_true
    rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨99, of_decide_eq_true rfl⟩, true)]) else (if i.val < 854 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨100, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨101, of_decide_eq_true rfl⟩, true)])) else (if i.val < 857 then (if i.val < 856 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, true)]) else (if i.val < 858
    then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 863
    then (if i.val < 861 then (if i.val < 860 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨107,
    of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨108,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 862 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨109, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨111, of_decide_eq_true rfl⟩, true)])) else (if i.val < 865 then (if i.val < 864 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨112, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]) else (if i.val < 866
    then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨114, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)])))))))

/-- Clause indices `867` through `990` of `clauses`. -/
@[expose]
noncomputable def clausesChunk11 (i : Fin 991) : List (Literal 149) :=
  (if i.val <
    929 then (if i.val < 898 then (if i.val < 882 then (if i.val < 874 then (if i.val < 870 then
    (if i.val < 868 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩,
    true)] else (if i.val < 869 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨117,
    of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨118,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 872 then (if i.val < 871 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)]) else (if i.val < 873
    then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨122, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 878
    then (if i.val < 876 then (if i.val < 875 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨124,
    of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨125,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 877 then [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨127, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false),
    (⟨128, of_decide_eq_true rfl⟩, true)])) else (if i.val < 880 then (if i.val < 879 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)]) else (if i.val < 881
    then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 890
    then (if i.val < 886 then (if i.val < 884 then (if i.val < 883 then [(⟨126, of_decide_eq_true
    rfl⟩, false), (⟨133, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩,
    false), (⟨134, of_decide_eq_true rfl⟩, true)]) else (if i.val < 885 then [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else [(⟨126,
    of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true rfl⟩, true)])) else (if i.val < 888
    then (if i.val < 887 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨137, of_decide_eq_true
    rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨138, of_decide_eq_true rfl⟩,
    true)]) else (if i.val < 889 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨139,
    of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨140,
    of_decide_eq_true rfl⟩, true)]))) else (if i.val < 894 then (if i.val < 892 then (if i.val <
    891 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨141, of_decide_eq_true rfl⟩, true)] else
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨142, of_decide_eq_true rfl⟩, true)]) else (if i.val <
    893 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true)] else
    [(⟨126, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)])) else (if i.val
    < 896 then (if i.val < 895 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨145,
    of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨146,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 897 then [(⟨60, of_decide_eq_true rfl⟩, true),
    (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 913 then (if i.val < 905 then (if i.val <
    901 then (if i.val < 899 then [(⟨113, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true
    rfl⟩, true)] else (if i.val < 900 then [(⟨82, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, true)] else [(⟨90, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 903 then (if i.val < 902 then [(⟨130,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨22,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 904 then
    [(⟨117, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨39,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 909
    then (if i.val < 907 then (if i.val < 906 then [(⟨115, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, true)] else [(⟨143, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 908 then [(⟨128, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 911 then (if i.val < 910 then [(⟨141,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨106,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 912 then
    [(⟨26, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨92,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 921
    then (if i.val < 917 then (if i.val < 915 then (if i.val < 914 then [(⟨25, of_decide_eq_true
    rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨99, of_decide_eq_true rfl⟩, true),
    (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 916 then [(⟨27, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨98, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 919 then (if i.val < 918 then [(⟨86,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨87,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 920 then
    [(⟨134, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨136,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 925
    then (if i.val < 923 then (if i.val < 922 then [(⟨146, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, true)] else [(⟨81, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 924 then [(⟨32, of_decide_eq_true rfl⟩, true),
    (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, true), (⟨147,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 927 then (if i.val < 926 then [(⟨65,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨112,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 928 then
    [(⟨100, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨88,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])))))) else (if i.val < 960
    then (if i.val < 944 then (if i.val < 936 then (if i.val < 932 then (if i.val < 930 then
    [(⟨118, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else (if i.val <
    931 then [(⟨97, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else
    [(⟨41, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])) else (if i.val <
    934 then (if i.val < 933 then [(⟨78, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true
    rfl⟩, true)] else [(⟨138, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])
    else (if i.val < 935 then [(⟨123, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩,
    true)] else [(⟨135, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])))
    else (if i.val < 940 then (if i.val < 938 then (if i.val < 937 then [(⟨50, of_decide_eq_true
    rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨108, of_decide_eq_true rfl⟩, true),
    (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 939 then [(⟨24, of_decide_eq_true rfl⟩,
    true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨110, of_decide_eq_true rfl⟩, false),
    (⟨147, of_decide_eq_true rfl⟩, true)])) else (if i.val < 942 then (if i.val < 941 then [(⟨4,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨72,
    of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 943 then
    [(⟨6, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨5,
    of_decide_eq_true rfl⟩, false), (⟨147, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 952
    then (if i.val < 948 then (if i.val < 946 then (if i.val < 945 then [(⟨60, of_decide_eq_true
    rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, true),
    (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 947 then [(⟨113, of_decide_eq_true
    rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨82, of_decide_eq_true rfl⟩, true),
    (⟨148, of_decide_eq_true rfl⟩, true)])) else (if i.val < 950 then (if i.val < 949 then [(⟨90,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨130,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 951 then
    [(⟨22, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨117,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 956
    then (if i.val < 954 then (if i.val < 953 then [(⟨39, of_decide_eq_true rfl⟩, true), (⟨148,
    of_decide_eq_true rfl⟩, true)] else [(⟨115, of_decide_eq_true rfl⟩, true), (⟨148,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 955 then [(⟨143, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, true), (⟨148,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 958 then (if i.val < 957 then [(⟨129,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨141,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 959 then
    [(⟨106, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨26,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 975
    then (if i.val < 967 then (if i.val < 963 then (if i.val < 961 then [(⟨92, of_decide_eq_true
    rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else (if i.val < 962 then [(⟨25,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨99,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)])) else (if i.val < 965
    then (if i.val < 964 then [(⟨27, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩,
    true)] else [(⟨98, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else
    (if i.val < 966 then [(⟨86, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩,
    true)] else [(⟨87, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]))) else
    (if i.val < 971 then (if i.val < 969 then (if i.val < 968 then [(⟨134, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨136, of_decide_eq_true rfl⟩, true), (⟨148,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 970 then [(⟨146, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨81, of_decide_eq_true rfl⟩, true), (⟨148,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 973 then (if i.val < 972 then [(⟨32,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨45,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 974 then
    [(⟨65, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨112,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 983
    then (if i.val < 979 then (if i.val < 977 then (if i.val < 976 then [(⟨100, of_decide_eq_true
    rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨88, of_decide_eq_true rfl⟩, true),
    (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 978 then [(⟨118, of_decide_eq_true
    rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨97, of_decide_eq_true rfl⟩, true),
    (⟨148, of_decide_eq_true rfl⟩, true)])) else (if i.val < 981 then (if i.val < 980 then [(⟨41,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨78,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 982 then
    [(⟨138, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨123,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 987
    then (if i.val < 985 then (if i.val < 984 then [(⟨135, of_decide_eq_true rfl⟩, true), (⟨148,
    of_decide_eq_true rfl⟩, true)] else [(⟨50, of_decide_eq_true rfl⟩, true), (⟨148,
    of_decide_eq_true rfl⟩, true)]) else (if i.val < 986 then [(⟨108, of_decide_eq_true rfl⟩,
    true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨24, of_decide_eq_true rfl⟩, true), (⟨148,
    of_decide_eq_true rfl⟩, true)])) else (if i.val < 989 then (if i.val < 988 then [(⟨4,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨72,
    of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 990 then
    [(⟨6, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨5,
    of_decide_eq_true rfl⟩, false), (⟨148, of_decide_eq_true rfl⟩, true)])))))))

/-- The clauses of the encoded Boolean theory, indexed in certificate order. -/
@[expose]
noncomputable def clauses (i : Fin 991) : List (Literal 149) :=
  (if i.val < 495 then
    (if i.val < 247 then
      (if i.val < 123 then
        (if i.val < 61 then
          clausesChunk0 i
        else
          clausesChunk1 i)
      else
        (if i.val < 185 then
          clausesChunk2 i
        else
          clausesChunk3 i))
    else
      (if i.val < 371 then
        clausesChunk4 i
      else
        (if i.val < 433 then
          clausesChunk5 i
        else
          clausesChunk6 i)))
  else
    (if i.val < 743 then
      (if i.val < 619 then
        (if i.val < 557 then
          clausesChunk7 i
        else
          clausesChunk8 i)
      else
        clausesChunk9 i)
    else
      (if i.val < 867 then
        clausesChunk10 i
      else
        clausesChunk11 i)))

end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
