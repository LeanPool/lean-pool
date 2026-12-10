/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Slices.Sparse

/-!
Generated candidate coverage for an encoded Boolean theory. Clause satisfaction
is an assumption; this file does not assert topological realizability.

The generator was written by Codex (OpenAI's AI model) and Claude (Anthropic's AI model)
working under the direction of David R. MacIver, who reviews it and is responsible for it.
-/
-- Generated expressions and proof tables are not manually line-wrapped.
-- Exhaustive finite tables and case proofs can exceed the hand-written declaration limit.
-- Per-command style linters for hand-written source are a large share of this module's cost.
open TopologyByExample.Slices TopologyByExample.Slices.Sparse
public section
namespace TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
@[expose] section
/-- Chunk 0 of `rowValue` covering candidate indices `0` to `127`. -/
def rowValueChunk0 (i : Fin 1467) : Nat := (if i.val < 64 then (if i.val < 32 then (if i.val < 16 then (if i.val < 8 then (if i.val < 4 then (if i.val < 2 then (if i.val < 1 then 0 else 134217728) else (if i.val < 3 then 671088640 else 939524096)) else (if i.val < 6 then (if i.val < 5 then 8192 else 134225920) else (if i.val < 7 then 671096832 else 939532288))) else (if i.val < 12 then (if i.val < 10 then (if i.val < 9 then 24576 else 134242304) else (if i.val < 11 then 671113216 else 939548672)) else (if i.val < 14 then (if i.val < 13 then 57344 else 134275072) else (if i.val < 15 then 671145984 else 939581440)))) else (if i.val < 24 then (if i.val < 20 then (if i.val < 18 then (if i.val < 17 then 1024 else 134218752) else (if i.val < 19 then 671089664 else 939525120)) else (if i.val < 22 then (if i.val < 21 then 263168 else 134480896) else (if i.val < 23 then 671351808 else 939787264))) else (if i.val < 28 then (if i.val < 26 then (if i.val < 25 then 9216 else 134226944) else (if i.val < 27 then 671097856 else 939533312)) else (if i.val < 30 then (if i.val < 29 then 271360 else 134489088) else (if i.val < 31 then 671360000 else 939795456))))) else (if i.val < 48 then (if i.val < 40 then (if i.val < 36 then (if i.val < 34 then (if i.val < 33 then 3072 else 134220800) else (if i.val < 35 then 671091712 else 939527168)) else (if i.val < 38 then (if i.val < 37 then 265216 else 134482944) else (if i.val < 39 then 671353856 else 939789312))) else (if i.val < 44 then (if i.val < 42 then (if i.val < 41 then 11264 else 134228992) else (if i.val < 43 then 671099904 else 939535360)) else (if i.val < 46 then (if i.val < 45 then 273408 else 134491136) else (if i.val < 47 then 671362048 else 939797504)))) else (if i.val < 56 then (if i.val < 52 then (if i.val < 50 then (if i.val < 49 then 27648 else 134245376) else (if i.val < 51 then 671116288 else 939551744)) else (if i.val < 54 then (if i.val < 53 then 289792 else 134507520) else (if i.val < 55 then 671378432 else 939813888))) else (if i.val < 60 then (if i.val < 58 then (if i.val < 57 then 60416 else 134278144) else (if i.val < 59 then 671149056 else 939584512)) else (if i.val < 62 then (if i.val < 61 then 322560 else 134540288) else (if i.val < 63 then 671411200 else 939846656)))))) else (if i.val < 96 then (if i.val < 80 then (if i.val < 72 then (if i.val < 68 then (if i.val < 66 then (if i.val < 65 then 7168 else 134224896) else (if i.val < 67 then 671095808 else 939531264)) else (if i.val < 70 then (if i.val < 69 then 269312 else 134487040) else (if i.val < 71 then 671357952 else 939793408))) else (if i.val < 76 then (if i.val < 74 then (if i.val < 73 then 15360 else 134233088) else (if i.val < 75 then 671104000 else 939539456)) else (if i.val < 78 then (if i.val < 77 then 277504 else 134495232) else (if i.val < 79 then 671366144 else 939801600)))) else (if i.val < 88 then (if i.val < 84 then (if i.val < 82 then (if i.val < 81 then 31744 else 134249472) else (if i.val < 83 then 671120384 else 939555840)) else (if i.val < 86 then (if i.val < 85 then 293888 else 134511616) else (if i.val < 87 then 671382528 else 939817984))) else (if i.val < 92 then (if i.val < 90 then (if i.val < 89 then 64512 else 134282240) else (if i.val < 91 then 671153152 else 939588608)) else (if i.val < 94 then (if i.val < 93 then 326656 else 134544384) else (if i.val < 95 then 671415296 else 939850752))))) else (if i.val < 112 then (if i.val < 104 then (if i.val < 100 then (if i.val < 98 then (if i.val < 97 then 128 else 134217856) else (if i.val < 99 then 671088768 else 939524224)) else (if i.val < 102 then (if i.val < 101 then 8320 else 134226048) else (if i.val < 103 then 671096960 else 939532416))) else (if i.val < 108 then (if i.val < 106 then (if i.val < 105 then 24704 else 134242432) else (if i.val < 107 then 671113344 else 939548800)) else (if i.val < 110 then (if i.val < 109 then 57472 else 134275200) else (if i.val < 111 then 671146112 else 939581568)))) else (if i.val < 120 then (if i.val < 116 then (if i.val < 114 then (if i.val < 113 then 1152 else 134218880) else (if i.val < 115 then 671089792 else 939525248)) else (if i.val < 118 then (if i.val < 117 then 9344 else 134227072) else (if i.val < 119 then 671097984 else 939533440))) else (if i.val < 124 then (if i.val < 122 then (if i.val < 121 then 3200 else 134220928) else (if i.val < 123 then 671091840 else 939527296)) else (if i.val < 126 then (if i.val < 125 then 265344 else 134483072) else (if i.val < 127 then 939789440 else 11392)))))))
/-- Chunk 1 of `rowValue` covering candidate indices `128` to `255`. -/
def rowValueChunk1 (i : Fin 1467) : Nat := (if i.val < 192 then (if i.val < 160 then (if i.val < 144 then (if i.val < 136 then (if i.val < 132 then (if i.val < 130 then (if i.val < 129 then 134229120 else 671100032) else (if i.val < 131 then 939535488 else 273536)) else (if i.val < 134 then (if i.val < 133 then 134491264 else 939797632) else (if i.val < 135 then 27776 else 134245504))) else (if i.val < 140 then (if i.val < 138 then (if i.val < 137 then 671116416 else 939551872) else (if i.val < 139 then 289920 else 134507648)) else (if i.val < 142 then (if i.val < 141 then 939814016 else 7296) else (if i.val < 143 then 134225024 else 671095936)))) else (if i.val < 152 then (if i.val < 148 then (if i.val < 146 then (if i.val < 145 then 939531392 else 269440) else (if i.val < 147 then 134487168 else 939793536)) else (if i.val < 150 then (if i.val < 149 then 15488 else 134233216) else (if i.val < 151 then 671104128 else 939539584))) else (if i.val < 156 then (if i.val < 154 then (if i.val < 153 then 277632 else 134495360) else (if i.val < 155 then 939801728 else 31872)) else (if i.val < 158 then (if i.val < 157 then 134249600 else 671120512) else (if i.val < 159 then 939555968 else 294016))))) else (if i.val < 176 then (if i.val < 168 then (if i.val < 164 then (if i.val < 162 then (if i.val < 161 then 134511744 else 939818112) else (if i.val < 163 then 64640 else 134282368)) else (if i.val < 166 then (if i.val < 165 then 671153280 else 939588736) else (if i.val < 167 then 326784 else 134544512))) else (if i.val < 172 then (if i.val < 170 then (if i.val < 169 then 939850880 else 384) else (if i.val < 171 then 134218112 else 671089024)) else (if i.val < 174 then (if i.val < 173 then 939524480 else 8576) else (if i.val < 175 then 134226304 else 671097216)))) else (if i.val < 184 then (if i.val < 180 then (if i.val < 178 then (if i.val < 177 then 939532672 else 24960) else (if i.val < 179 then 134242688 else 671113600)) else (if i.val < 182 then (if i.val < 181 then 939549056 else 57728) else (if i.val < 183 then 134275456 else 671146368))) else (if i.val < 188 then (if i.val < 186 then (if i.val < 185 then 939581824 else 1408) else (if i.val < 187 then 134219136 else 671090048)) else (if i.val < 190 then (if i.val < 189 then 939525504 else 9600) else (if i.val < 191 then 134227328 else 671098240)))))) else (if i.val < 224 then (if i.val < 208 then (if i.val < 200 then (if i.val < 196 then (if i.val < 194 then (if i.val < 193 then 939533696 else 3456) else (if i.val < 195 then 134221184 else 671092096)) else (if i.val < 198 then (if i.val < 197 then 939527552 else 265600) else (if i.val < 199 then 134483328 else 939789696))) else (if i.val < 204 then (if i.val < 202 then (if i.val < 201 then 11648 else 134229376) else (if i.val < 203 then 671100288 else 939535744)) else (if i.val < 206 then (if i.val < 205 then 273792 else 134491520) else (if i.val < 207 then 939797888 else 28032)))) else (if i.val < 216 then (if i.val < 212 then (if i.val < 210 then (if i.val < 209 then 134245760 else 671116672) else (if i.val < 211 then 939552128 else 290176)) else (if i.val < 214 then (if i.val < 213 then 134507904 else 939814272) else (if i.val < 215 then 939879808 else 7552))) else (if i.val < 220 then (if i.val < 218 then (if i.val < 217 then 134225280 else 671096192) else (if i.val < 219 then 939531648 else 269696)) else (if i.val < 222 then (if i.val < 221 then 134487424 else 939793792) else (if i.val < 223 then 15744 else 134233472))))) else (if i.val < 240 then (if i.val < 232 then (if i.val < 228 then (if i.val < 226 then (if i.val < 225 then 671104384 else 939539840) else (if i.val < 227 then 277888 else 134495616)) else (if i.val < 230 then (if i.val < 229 then 939801984 else 32128) else (if i.val < 231 then 134249856 else 671120768))) else (if i.val < 236 then (if i.val < 234 then (if i.val < 233 then 939556224 else 294272) else (if i.val < 235 then 134512000 else 939818368)) else (if i.val < 238 then (if i.val < 237 then 64896 else 134282624) else (if i.val < 239 then 671153536 else 939588992)))) else (if i.val < 248 then (if i.val < 244 then (if i.val < 242 then (if i.val < 241 then 327040 else 134544768) else (if i.val < 243 then 939851136 else 32)) else (if i.val < 246 then (if i.val < 245 then 134217760 else 8224) else (if i.val < 247 then 134225952 else 24608))) else (if i.val < 252 then (if i.val < 250 then (if i.val < 249 then 134242336 else 57376) else (if i.val < 251 then 134275104 else 1056)) else (if i.val < 254 then (if i.val < 253 then 134218784 else 263200) else (if i.val < 255 then 134480928 else 9248)))))))
/-- Chunk 2 of `rowValue` covering candidate indices `256` to `383`. -/
def rowValueChunk2 (i : Fin 1467) : Nat := (if i.val < 320 then (if i.val < 288 then (if i.val < 272 then (if i.val < 264 then (if i.val < 260 then (if i.val < 258 then (if i.val < 257 then 134226976 else 271392) else (if i.val < 259 then 134489120 else 3104)) else (if i.val < 262 then (if i.val < 261 then 134220832 else 265248) else (if i.val < 263 then 134482976 else 11296))) else (if i.val < 268 then (if i.val < 266 then (if i.val < 265 then 134229024 else 273440) else (if i.val < 267 then 134491168 else 27680)) else (if i.val < 270 then (if i.val < 269 then 134245408 else 289824) else (if i.val < 271 then 134507552 else 7200)))) else (if i.val < 280 then (if i.val < 276 then (if i.val < 274 then (if i.val < 273 then 134224928 else 269344) else (if i.val < 275 then 134487072 else 15392)) else (if i.val < 278 then (if i.val < 277 then 134233120 else 277536) else (if i.val < 279 then 134495264 else 31776))) else (if i.val < 284 then (if i.val < 282 then (if i.val < 281 then 134249504 else 293920) else (if i.val < 283 then 134511648 else 64544)) else (if i.val < 286 then (if i.val < 285 then 134282272 else 326688) else (if i.val < 287 then 134544416 else 96))))) else (if i.val < 304 then (if i.val < 296 then (if i.val < 292 then (if i.val < 290 then (if i.val < 289 then 134217824 else 4194400) else (if i.val < 291 then 138412128 else 8288)) else (if i.val < 294 then (if i.val < 293 then 134226016 else 24672) else (if i.val < 295 then 134242400 else 57440))) else (if i.val < 300 then (if i.val < 298 then (if i.val < 297 then 134275168 else 1120) else (if i.val < 299 then 134218848 else 9312)) else (if i.val < 302 then (if i.val < 301 then 134227040 else 3168) else (if i.val < 303 then 134220896 else 11360)))) else (if i.val < 312 then (if i.val < 308 then (if i.val < 306 then (if i.val < 305 then 134229088 else 27744) else (if i.val < 307 then 134245472 else 7264)) else (if i.val < 310 then (if i.val < 309 then 134224992 else 15456) else (if i.val < 311 then 134233184 else 31840))) else (if i.val < 316 then (if i.val < 314 then (if i.val < 313 then 134249568 else 64608) else (if i.val < 315 then 134282336 else 224)) else (if i.val < 318 then (if i.val < 317 then 134217952 else 671088864) else (if i.val < 319 then 939524320 else 4194528)))))) else (if i.val < 352 then (if i.val < 336 then (if i.val < 328 then (if i.val < 324 then (if i.val < 322 then (if i.val < 321 then 138412256 else 675283168) else (if i.val < 323 then 943718624 else 8416)) else (if i.val < 326 then (if i.val < 325 then 134226144 else 671097056) else (if i.val < 327 then 939532512 else 24800))) else (if i.val < 332 then (if i.val < 330 then (if i.val < 329 then 134242528 else 671113440) else (if i.val < 331 then 939548896 else 57568)) else (if i.val < 334 then (if i.val < 333 then 134275296 else 671146208) else (if i.val < 335 then 939581664 else 1248)))) else (if i.val < 344 then (if i.val < 340 then (if i.val < 338 then (if i.val < 337 then 134218976 else 671089888) else (if i.val < 339 then 939525344 else 9440)) else (if i.val < 342 then (if i.val < 341 then 134227168 else 671098080) else (if i.val < 343 then 939533536 else 3296))) else (if i.val < 348 then (if i.val < 346 then (if i.val < 345 then 134221024 else 671091936) else (if i.val < 347 then 939527392 else 11488)) else (if i.val < 350 then (if i.val < 349 then 134229216 else 671100128) else (if i.val < 351 then 939535584 else 27872))))) else (if i.val < 368 then (if i.val < 360 then (if i.val < 356 then (if i.val < 354 then (if i.val < 353 then 134245600 else 671116512) else (if i.val < 355 then 939551968 else 7392)) else (if i.val < 358 then (if i.val < 357 then 134225120 else 671096032) else (if i.val < 359 then 939531488 else 15584))) else (if i.val < 364 then (if i.val < 362 then (if i.val < 361 then 134233312 else 671104224) else (if i.val < 363 then 939539680 else 31968)) else (if i.val < 366 then (if i.val < 365 then 134249696 else 671120608) else (if i.val < 367 then 939556064 else 64736)))) else (if i.val < 376 then (if i.val < 372 then (if i.val < 370 then (if i.val < 369 then 134282464 else 671153376) else (if i.val < 371 then 939588832 else 480)) else (if i.val < 374 then (if i.val < 373 then 134218208 else 671089120) else (if i.val < 375 then 939524576 else 4194784))) else (if i.val < 380 then (if i.val < 378 then (if i.val < 377 then 138412512 else 675283424) else (if i.val < 379 then 943718880 else 8672)) else (if i.val < 382 then (if i.val < 381 then 134226400 else 671097312) else (if i.val < 383 then 939532768 else 25056)))))))
/-- Chunk 3 of `rowValue` covering candidate indices `384` to `511`. -/
def rowValueChunk3 (i : Fin 1467) : Nat := (if i.val < 448 then (if i.val < 416 then (if i.val < 400 then (if i.val < 392 then (if i.val < 388 then (if i.val < 386 then (if i.val < 385 then 134242784 else 671113696) else (if i.val < 387 then 939549152 else 57824)) else (if i.val < 390 then (if i.val < 389 then 134275552 else 671146464) else (if i.val < 391 then 939581920 else 1504))) else (if i.val < 396 then (if i.val < 394 then (if i.val < 393 then 134219232 else 671090144) else (if i.val < 395 then 939525600 else 9696)) else (if i.val < 398 then (if i.val < 397 then 134227424 else 671098336) else (if i.val < 399 then 939533792 else 3552)))) else (if i.val < 408 then (if i.val < 404 then (if i.val < 402 then (if i.val < 401 then 134221280 else 671092192) else (if i.val < 403 then 939527648 else 11744)) else (if i.val < 406 then (if i.val < 405 then 134229472 else 671100384) else (if i.val < 407 then 939535840 else 28128))) else (if i.val < 412 then (if i.val < 410 then (if i.val < 409 then 134245856 else 671116768) else (if i.val < 411 then 939552224 else 7648)) else (if i.val < 414 then (if i.val < 413 then 134225376 else 671096288) else (if i.val < 415 then 939531744 else 15840))))) else (if i.val < 432 then (if i.val < 424 then (if i.val < 420 then (if i.val < 418 then (if i.val < 417 then 134233568 else 671104480) else (if i.val < 419 then 939539936 else 32224)) else (if i.val < 422 then (if i.val < 421 then 134249952 else 671120864) else (if i.val < 423 then 939556320 else 64992))) else (if i.val < 428 then (if i.val < 426 then (if i.val < 425 then 134282720 else 671153632) else (if i.val < 427 then 939589088 else 134218720)) else (if i.val < 430 then (if i.val < 429 then 671089632 else 939525088) else (if i.val < 431 then 138413024 else 675283936)))) else (if i.val < 440 then (if i.val < 436 then (if i.val < 434 then (if i.val < 433 then 943719392 else 134226912) else (if i.val < 435 then 671097824 else 939533280)) else (if i.val < 438 then (if i.val < 437 then 134243296 else 671114208) else (if i.val < 439 then 939549664 else 675308512))) else (if i.val < 444 then (if i.val < 442 then (if i.val < 441 then 943743968 else 134276064) else (if i.val < 443 then 671146976 else 939582432)) else (if i.val < 446 then (if i.val < 445 then 675341280 else 943776736) else (if i.val < 447 then 134219744 else 671090656)))))) else (if i.val < 480 then (if i.val < 464 then (if i.val < 456 then (if i.val < 452 then (if i.val < 450 then (if i.val < 449 then 939526112 else 134227936) else (if i.val < 451 then 671098848 else 939534304)) else (if i.val < 454 then (if i.val < 453 then 134221792 else 671092704) else (if i.val < 455 then 939528160 else 134229984))) else (if i.val < 460 then (if i.val < 458 then (if i.val < 457 then 671100896 else 939536352) else (if i.val < 459 then 134246368 else 671117280)) else (if i.val < 462 then (if i.val < 461 then 939552736 else 944009184) else (if i.val < 463 then 944074720 else 944205792)))) else (if i.val < 472 then (if i.val < 468 then (if i.val < 466 then (if i.val < 465 then 134225888 else 671096800) else (if i.val < 467 then 939532256 else 134234080)) else (if i.val < 470 then (if i.val < 469 then 671104992 else 939540448) else (if i.val < 471 then 134250464 else 671121376))) else (if i.val < 476 then (if i.val < 474 then (if i.val < 473 then 939556832 else 134283232) else (if i.val < 475 then 671154144 else 939589600)) else (if i.val < 478 then (if i.val < 477 then 944046048 else 1) else (if i.val < 479 then 134217729 else 671088641))))) else (if i.val < 496 then (if i.val < 488 then (if i.val < 484 then (if i.val < 482 then (if i.val < 481 then 939524097 else 8388609) else (if i.val < 483 then 142606337 else 679477249)) else (if i.val < 486 then (if i.val < 485 then 947912705 else 8193) else (if i.val < 487 then 134225921 else 671096833))) else (if i.val < 492 then (if i.val < 490 then (if i.val < 489 then 939532289 else 8396801) else (if i.val < 491 then 142614529 else 679485441)) else (if i.val < 494 then (if i.val < 493 then 947920897 else 24577) else (if i.val < 495 then 134242305 else 671113217)))) else (if i.val < 504 then (if i.val < 500 then (if i.val < 498 then (if i.val < 497 then 939548673 else 8413185) else (if i.val < 499 then 142630913 else 679501825)) else (if i.val < 502 then (if i.val < 501 then 947937281 else 57345) else (if i.val < 503 then 134275073 else 671145985))) else (if i.val < 508 then (if i.val < 506 then (if i.val < 505 then 939581441 else 1025) else (if i.val < 507 then 134218753 else 671089665)) else (if i.val < 510 then (if i.val < 509 then 939525121 else 8389633) else (if i.val < 511 then 142607361 else 679478273)))))))
/-- Chunk 4 of `rowValue` covering candidate indices `512` to `639`. -/
def rowValueChunk4 (i : Fin 1467) : Nat := (if i.val < 576 then (if i.val < 544 then (if i.val < 528 then (if i.val < 520 then (if i.val < 516 then (if i.val < 514 then (if i.val < 513 then 263169 else 134480897) else (if i.val < 515 then 671351809 else 939787265)) else (if i.val < 518 then (if i.val < 517 then 8651777 else 142869505) else (if i.val < 519 then 679740417 else 948175873))) else (if i.val < 524 then (if i.val < 522 then (if i.val < 521 then 197633 else 134415361) else (if i.val < 523 then 671286273 else 939721729)) else (if i.val < 526 then (if i.val < 525 then 459777 else 134677505) else (if i.val < 527 then 671548417 else 939983873)))) else (if i.val < 536 then (if i.val < 532 then (if i.val < 530 then (if i.val < 529 then 8848385 else 143066113) else (if i.val < 531 then 948372481 else 9217)) else (if i.val < 534 then (if i.val < 533 then 134226945 else 671097857) else (if i.val < 535 then 939533313 else 271361))) else (if i.val < 540 then (if i.val < 538 then (if i.val < 537 then 134489089 else 671360001) else (if i.val < 539 then 939795457 else 8659969)) else (if i.val < 542 then (if i.val < 541 then 142877697 else 679748609) else (if i.val < 543 then 948184065 else 3073))))) else (if i.val < 560 then (if i.val < 552 then (if i.val < 548 then (if i.val < 546 then (if i.val < 545 then 134220801 else 671091713) else (if i.val < 547 then 939527169 else 265217)) else (if i.val < 550 then (if i.val < 549 then 134482945 else 671353857) else (if i.val < 551 then 939789313 else 8653825))) else (if i.val < 556 then (if i.val < 554 then (if i.val < 553 then 142871553 else 679742465) else (if i.val < 555 then 948177921 else 11265)) else (if i.val < 558 then (if i.val < 557 then 134228993 else 671099905) else (if i.val < 559 then 939535361 else 273409)))) else (if i.val < 568 then (if i.val < 564 then (if i.val < 562 then (if i.val < 561 then 134491137 else 671362049) else (if i.val < 563 then 939797505 else 8662017)) else (if i.val < 566 then (if i.val < 565 then 142879745 else 679750657) else (if i.val < 567 then 948186113 else 27649))) else (if i.val < 572 then (if i.val < 570 then (if i.val < 569 then 134245377 else 671116289) else (if i.val < 571 then 939551745 else 289793)) else (if i.val < 574 then (if i.val < 573 then 134507521 else 671378433) else (if i.val < 575 then 939813889 else 8678401)))))) else (if i.val < 608 then (if i.val < 592 then (if i.val < 584 then (if i.val < 580 then (if i.val < 578 then (if i.val < 577 then 142896129 else 679767041) else (if i.val < 579 then 948202497 else 486401)) else (if i.val < 582 then (if i.val < 581 then 134704129 else 940010497) else (if i.val < 583 then 8875009 else 143092737))) else (if i.val < 588 then (if i.val < 586 then (if i.val < 585 then 948399105 else 60417) else (if i.val < 587 then 134278145 else 671149057)) else (if i.val < 590 then (if i.val < 589 then 939584513 else 322561) else (if i.val < 591 then 134540289 else 671411201)))) else (if i.val < 600 then (if i.val < 596 then (if i.val < 594 then (if i.val < 593 then 939846657 else 7169) else (if i.val < 595 then 134224897 else 671095809)) else (if i.val < 598 then (if i.val < 597 then 939531265 else 269313) else (if i.val < 599 then 134487041 else 671357953))) else (if i.val < 604 then (if i.val < 602 then (if i.val < 601 then 939793409 else 15361) else (if i.val < 603 then 134233089 else 671104001)) else (if i.val < 606 then (if i.val < 605 then 939539457 else 277505) else (if i.val < 607 then 134495233 else 671366145))))) else (if i.val < 624 then (if i.val < 616 then (if i.val < 612 then (if i.val < 610 then (if i.val < 609 then 939801601 else 31745) else (if i.val < 611 then 134249473 else 671120385)) else (if i.val < 614 then (if i.val < 613 then 939555841 else 293889) else (if i.val < 615 then 134511617 else 671382529))) else (if i.val < 620 then (if i.val < 618 then (if i.val < 617 then 939817985 else 64513) else (if i.val < 619 then 134282241 else 671153153)) else (if i.val < 622 then (if i.val < 621 then 939588609 else 326657) else (if i.val < 623 then 134544385 else 671415297)))) else (if i.val < 632 then (if i.val < 628 then (if i.val < 626 then (if i.val < 625 then 939850753 else 129) else (if i.val < 627 then 134217857 else 671088769)) else (if i.val < 630 then (if i.val < 629 then 939524225 else 8388737) else (if i.val < 631 then 142606465 else 679477377))) else (if i.val < 636 then (if i.val < 634 then (if i.val < 633 then 947912833 else 8321) else (if i.val < 635 then 134226049 else 671096961)) else (if i.val < 638 then (if i.val < 637 then 939532417 else 8396929) else (if i.val < 639 then 142614657 else 679485569)))))))
/-- Chunk 5 of `rowValue` covering candidate indices `640` to `767`. -/
def rowValueChunk5 (i : Fin 1467) : Nat := (if i.val < 704 then (if i.val < 672 then (if i.val < 656 then (if i.val < 648 then (if i.val < 644 then (if i.val < 642 then (if i.val < 641 then 947921025 else 24705) else (if i.val < 643 then 134242433 else 671113345)) else (if i.val < 646 then (if i.val < 645 then 939548801 else 8413313) else (if i.val < 647 then 142631041 else 679501953))) else (if i.val < 652 then (if i.val < 650 then (if i.val < 649 then 947937409 else 57473) else (if i.val < 651 then 134275201 else 671146113)) else (if i.val < 654 then (if i.val < 653 then 939581569 else 1153) else (if i.val < 655 then 134218881 else 671089793)))) else (if i.val < 664 then (if i.val < 660 then (if i.val < 658 then (if i.val < 657 then 939525249 else 8389761) else (if i.val < 659 then 142607489 else 197761)) else (if i.val < 662 then (if i.val < 661 then 134415489 else 671286401) else (if i.val < 663 then 9345 else 134227073))) else (if i.val < 668 then (if i.val < 666 then (if i.val < 665 then 671097985 else 939533441) else (if i.val < 667 then 3201 else 134220929)) else (if i.val < 670 then (if i.val < 669 then 671091841 else 939527297) else (if i.val < 671 then 265345 else 134483073))))) else (if i.val < 688 then (if i.val < 680 then (if i.val < 676 then (if i.val < 674 then (if i.val < 673 then 939789441 else 8653953) else (if i.val < 675 then 142871681 else 948178049)) else (if i.val < 678 then (if i.val < 677 then 939986049 else 948374657) else (if i.val < 679 then 11393 else 134229121))) else (if i.val < 684 then (if i.val < 682 then (if i.val < 681 then 671100033 else 939535489) else (if i.val < 683 then 273537 else 134491265)) else (if i.val < 686 then (if i.val < 685 then 939797633 else 8662145) else (if i.val < 687 then 142879873 else 948186241)))) else (if i.val < 696 then (if i.val < 692 then (if i.val < 690 then (if i.val < 689 then 27777 else 134245505) else (if i.val < 691 then 671116417 else 939551873)) else (if i.val < 694 then (if i.val < 693 then 289921 else 134507649) else (if i.val < 695 then 939814017 else 8678529))) else (if i.val < 700 then (if i.val < 698 then (if i.val < 697 then 142896257 else 948202625) else (if i.val < 699 then 7297 else 134225025)) else (if i.val < 702 then (if i.val < 701 then 671095937 else 939531393) else (if i.val < 703 then 269441 else 134487169)))))) else (if i.val < 736 then (if i.val < 720 then (if i.val < 712 then (if i.val < 708 then (if i.val < 706 then (if i.val < 705 then 939793537 else 15489) else (if i.val < 707 then 134233217 else 671104129)) else (if i.val < 710 then (if i.val < 709 then 939539585 else 277633) else (if i.val < 711 then 134495361 else 939801729))) else (if i.val < 716 then (if i.val < 714 then (if i.val < 713 then 31873 else 134249601) else (if i.val < 715 then 671120513 else 939555969)) else (if i.val < 718 then (if i.val < 717 then 294017 else 134511745) else (if i.val < 719 then 939818113 else 64641)))) else (if i.val < 728 then (if i.val < 724 then (if i.val < 722 then (if i.val < 721 then 134282369 else 671153281) else (if i.val < 723 then 939588737 else 326785)) else (if i.val < 726 then (if i.val < 725 then 134544513 else 939850881) else (if i.val < 727 then 385 else 134218113))) else (if i.val < 732 then (if i.val < 730 then (if i.val < 729 then 671089025 else 939524481) else (if i.val < 731 then 8388993 else 142606721)) else (if i.val < 734 then (if i.val < 733 then 679477633 else 947913089) else (if i.val < 735 then 8577 else 134226305))))) else (if i.val < 752 then (if i.val < 744 then (if i.val < 740 then (if i.val < 738 then (if i.val < 737 then 671097217 else 939532673) else (if i.val < 739 then 24961 else 134242689)) else (if i.val < 742 then (if i.val < 741 then 671113601 else 939549057) else (if i.val < 743 then 8413569 else 142631297))) else (if i.val < 748 then (if i.val < 746 then (if i.val < 745 then 679502209 else 947937665) else (if i.val < 747 then 57729 else 134275457)) else (if i.val < 750 then (if i.val < 749 then 671146369 else 939581825) else (if i.val < 751 then 1409 else 134219137)))) else (if i.val < 760 then (if i.val < 756 then (if i.val < 754 then (if i.val < 753 then 671090049 else 939525505) else (if i.val < 755 then 198017 else 134415745)) else (if i.val < 758 then (if i.val < 757 then 671286657 else 9601) else (if i.val < 759 then 134227329 else 671098241))) else (if i.val < 764 then (if i.val < 762 then (if i.val < 761 then 939533697 else 3457) else (if i.val < 763 then 134221185 else 671092097)) else (if i.val < 766 then (if i.val < 765 then 939527553 else 265601) else (if i.val < 767 then 134483329 else 939789697)))))))
/-- Chunk 6 of `rowValue` covering candidate indices `768` to `895`. -/
def rowValueChunk6 (i : Fin 1467) : Nat := (if i.val < 832 then (if i.val < 800 then (if i.val < 784 then (if i.val < 776 then (if i.val < 772 then (if i.val < 770 then (if i.val < 769 then 8654209 else 142871937) else (if i.val < 771 then 948178305 else 939986305)) else (if i.val < 774 then (if i.val < 773 then 948374913 else 11649) else (if i.val < 775 then 134229377 else 671100289))) else (if i.val < 780 then (if i.val < 778 then (if i.val < 777 then 939535745 else 273793) else (if i.val < 779 then 134491521 else 939797889)) else (if i.val < 782 then (if i.val < 781 then 28033 else 134245761) else (if i.val < 783 then 671116673 else 939552129)))) else (if i.val < 792 then (if i.val < 788 then (if i.val < 786 then (if i.val < 785 then 290177 else 134507905) else (if i.val < 787 then 939814273 else 8678785)) else (if i.val < 790 then (if i.val < 789 then 142896513 else 948202881) else (if i.val < 791 then 948268417 else 948399489))) else (if i.val < 796 then (if i.val < 794 then (if i.val < 793 then 7553 else 134225281) else (if i.val < 795 then 671096193 else 939531649)) else (if i.val < 798 then (if i.val < 797 then 269697 else 134487425) else (if i.val < 799 then 939793793 else 15745))))) else (if i.val < 816 then (if i.val < 808 then (if i.val < 804 then (if i.val < 802 then (if i.val < 801 then 134233473 else 671104385) else (if i.val < 803 then 939539841 else 277889)) else (if i.val < 806 then (if i.val < 805 then 134495617 else 939801985) else (if i.val < 807 then 32129 else 134249857))) else (if i.val < 812 then (if i.val < 810 then (if i.val < 809 then 671120769 else 939556225) else (if i.val < 811 then 294273 else 134512001)) else (if i.val < 814 then (if i.val < 813 then 939818369 else 64897) else (if i.val < 815 then 134282625 else 671153537)))) else (if i.val < 824 then (if i.val < 820 then (if i.val < 818 then (if i.val < 817 then 939588993 else 327041) else (if i.val < 819 then 134544769 else 939851137)) else (if i.val < 822 then (if i.val < 821 then 3 else 134217731) else (if i.val < 823 then 671088643 else 939524099))) else (if i.val < 828 then (if i.val < 826 then (if i.val < 825 then 524291 else 134742019) else (if i.val < 827 then 671612931 else 940048387)) else (if i.val < 830 then (if i.val < 829 then 1572867 else 135790595) else (if i.val < 831 then 672661507 else 941096963)))))) else (if i.val < 864 then (if i.val < 848 then (if i.val < 840 then (if i.val < 836 then (if i.val < 834 then (if i.val < 833 then 9961475 else 144179203) else (if i.val < 835 then 681050115 else 949485571)) else (if i.val < 838 then (if i.val < 837 then 8195 else 134225923) else (if i.val < 839 then 671096835 else 939532291))) else (if i.val < 844 then (if i.val < 842 then (if i.val < 841 then 532483 else 134750211) else (if i.val < 843 then 671621123 else 940056579)) else (if i.val < 846 then (if i.val < 845 then 24579 else 134242307) else (if i.val < 847 then 671113219 else 939548675)))) else (if i.val < 856 then (if i.val < 852 then (if i.val < 850 then (if i.val < 849 then 57347 else 134275075) else (if i.val < 851 then 671145987 else 939581443)) else (if i.val < 854 then (if i.val < 853 then 1027 else 134218755) else (if i.val < 855 then 671089667 else 939525123))) else (if i.val < 860 then (if i.val < 858 then (if i.val < 857 then 525315 else 134743043) else (if i.val < 859 then 671613955 else 940049411)) else (if i.val < 862 then (if i.val < 861 then 263171 else 134480899) else (if i.val < 863 then 671351811 else 939787267))))) else (if i.val < 880 then (if i.val < 872 then (if i.val < 868 then (if i.val < 866 then (if i.val < 865 then 787459 else 135005187) else (if i.val < 867 then 671876099 else 940311555)) else (if i.val < 870 then (if i.val < 869 then 590851 else 134808579) else (if i.val < 871 then 671679491 else 940114947))) else (if i.val < 876 then (if i.val < 874 then (if i.val < 873 then 852995 else 135070723) else (if i.val < 875 then 671941635 else 940377091)) else (if i.val < 878 then (if i.val < 877 then 721923 else 134939651) else (if i.val < 879 then 671810563 else 940246019)))) else (if i.val < 888 then (if i.val < 884 then (if i.val < 882 then (if i.val < 881 then 984067 else 135201795) else (if i.val < 883 then 672072707 else 940508163)) else (if i.val < 886 then (if i.val < 885 then 9219 else 134226947) else (if i.val < 887 then 671097859 else 939533315))) else (if i.val < 892 then (if i.val < 890 then (if i.val < 889 then 533507 else 134751235) else (if i.val < 891 then 671622147 else 940057603)) else (if i.val < 894 then (if i.val < 893 then 271363 else 134489091) else (if i.val < 895 then 671360003 else 939795459)))))))
/-- Chunk 7 of `rowValue` covering candidate indices `896` to `1023`. -/
def rowValueChunk7 (i : Fin 1467) : Nat := (if i.val < 960 then (if i.val < 928 then (if i.val < 912 then (if i.val < 904 then (if i.val < 900 then (if i.val < 898 then (if i.val < 897 then 795651 else 135013379) else (if i.val < 899 then 671884291 else 940319747)) else (if i.val < 902 then (if i.val < 901 then 861187 else 135078915) else (if i.val < 903 then 940385283 else 3075))) else (if i.val < 908 then (if i.val < 906 then (if i.val < 905 then 134220803 else 671091715) else (if i.val < 907 then 939527171 else 265219)) else (if i.val < 910 then (if i.val < 909 then 134482947 else 671353859) else (if i.val < 911 then 939789315 else 11267)))) else (if i.val < 920 then (if i.val < 916 then (if i.val < 914 then (if i.val < 913 then 134228995 else 671099907) else (if i.val < 915 then 939535363 else 273411)) else (if i.val < 918 then (if i.val < 917 then 134491139 else 671362051) else (if i.val < 919 then 939797507 else 27651))) else (if i.val < 924 then (if i.val < 922 then (if i.val < 921 then 134245379 else 671116291) else (if i.val < 923 then 939551747 else 289795)) else (if i.val < 926 then (if i.val < 925 then 134507523 else 671378435) else (if i.val < 927 then 939813891 else 60419))))) else (if i.val < 944 then (if i.val < 936 then (if i.val < 932 then (if i.val < 930 then (if i.val < 929 then 134278147 else 671149059) else (if i.val < 931 then 939584515 else 322563)) else (if i.val < 934 then (if i.val < 933 then 134540291 else 671411203) else (if i.val < 935 then 939846659 else 7171))) else (if i.val < 940 then (if i.val < 938 then (if i.val < 937 then 134224899 else 671095811) else (if i.val < 939 then 939531267 else 269315)) else (if i.val < 942 then (if i.val < 941 then 134487043 else 671357955) else (if i.val < 943 then 939793411 else 15363)))) else (if i.val < 952 then (if i.val < 948 then (if i.val < 946 then (if i.val < 945 then 134233091 else 671104003) else (if i.val < 947 then 939539459 else 277507)) else (if i.val < 950 then (if i.val < 949 then 134495235 else 671366147) else (if i.val < 951 then 939801603 else 31747))) else (if i.val < 956 then (if i.val < 954 then (if i.val < 953 then 134249475 else 671120387) else (if i.val < 955 then 939555843 else 293891)) else (if i.val < 958 then (if i.val < 957 then 134511619 else 671382531) else (if i.val < 959 then 939817987 else 64515)))))) else (if i.val < 992 then (if i.val < 976 then (if i.val < 968 then (if i.val < 964 then (if i.val < 962 then (if i.val < 961 then 134282243 else 671153155) else (if i.val < 963 then 939588611 else 326659)) else (if i.val < 966 then (if i.val < 965 then 134544387 else 671415299) else (if i.val < 967 then 939850755 else 7))) else (if i.val < 972 then (if i.val < 970 then (if i.val < 969 then 134217735 else 524295) else (if i.val < 971 then 134742023 else 1572871)) else (if i.val < 974 then (if i.val < 973 then 135790599 else 9961479) else (if i.val < 975 then 144179207 else 8199)))) else (if i.val < 984 then (if i.val < 980 then (if i.val < 978 then (if i.val < 977 then 134225927 else 532487) else (if i.val < 979 then 134750215 else 57351)) else (if i.val < 982 then (if i.val < 981 then 134275079 else 1031) else (if i.val < 983 then 134218759 else 525319))) else (if i.val < 988 then (if i.val < 986 then (if i.val < 985 then 134743047 else 263175) else (if i.val < 987 then 134480903 else 787463)) else (if i.val < 990 then (if i.val < 989 then 135005191 else 590855) else (if i.val < 991 then 134808583 else 852999))))) else (if i.val < 1008 then (if i.val < 1000 then (if i.val < 996 then (if i.val < 994 then (if i.val < 993 then 135070727 else 721927) else (if i.val < 995 then 134939655 else 984071)) else (if i.val < 998 then (if i.val < 997 then 135201799 else 9223) else (if i.val < 999 then 134226951 else 533511))) else (if i.val < 1004 then (if i.val < 1002 then (if i.val < 1001 then 134751239 else 271367) else (if i.val < 1003 then 134489095 else 795655)) else (if i.val < 1006 then (if i.val < 1005 then 135013383 else 7175) else (if i.val < 1007 then 134224903 else 269319)))) else (if i.val < 1016 then (if i.val < 1012 then (if i.val < 1010 then (if i.val < 1009 then 134487047 else 15367) else (if i.val < 1011 then 134233095 else 277511)) else (if i.val < 1014 then (if i.val < 1013 then 134495239 else 64519) else (if i.val < 1015 then 134282247 else 326663))) else (if i.val < 1020 then (if i.val < 1018 then (if i.val < 1017 then 134544391 else 15) else (if i.val < 1019 then 134217743 else 524303)) else (if i.val < 1022 then (if i.val < 1021 then 134742031 else 1572879) else (if i.val < 1023 then 135790607 else 9961487)))))))
/-- Chunk 8 of `rowValue` covering candidate indices `1024` to `1151`. -/
def rowValueChunk8 (i : Fin 1467) : Nat := (if i.val < 1088 then (if i.val < 1056 then (if i.val < 1040 then (if i.val < 1032 then (if i.val < 1028 then (if i.val < 1026 then (if i.val < 1025 then 144179215 else 8207) else (if i.val < 1027 then 134225935 else 532495)) else (if i.val < 1030 then (if i.val < 1029 then 134750223 else 57359) else (if i.val < 1031 then 134275087 else 1039))) else (if i.val < 1036 then (if i.val < 1034 then (if i.val < 1033 then 134218767 else 525327) else (if i.val < 1035 then 134743055 else 263183)) else (if i.val < 1038 then (if i.val < 1037 then 134480911 else 787471) else (if i.val < 1039 then 135005199 else 590863)))) else (if i.val < 1048 then (if i.val < 1044 then (if i.val < 1042 then (if i.val < 1041 then 134808591 else 853007) else (if i.val < 1043 then 135070735 else 721935)) else (if i.val < 1046 then (if i.val < 1045 then 134939663 else 984079) else (if i.val < 1047 then 135201807 else 9231))) else (if i.val < 1052 then (if i.val < 1050 then (if i.val < 1049 then 134226959 else 533519) else (if i.val < 1051 then 134751247 else 271375)) else (if i.val < 1054 then (if i.val < 1053 then 134489103 else 795663) else (if i.val < 1055 then 135013391 else 7183))))) else (if i.val < 1072 then (if i.val < 1064 then (if i.val < 1060 then (if i.val < 1058 then (if i.val < 1057 then 134224911 else 269327) else (if i.val < 1059 then 134487055 else 15375)) else (if i.val < 1062 then (if i.val < 1061 then 134233103 else 277519) else (if i.val < 1063 then 134495247 else 64527))) else (if i.val < 1068 then (if i.val < 1066 then (if i.val < 1065 then 134282255 else 326671) else (if i.val < 1067 then 134544399 else 47)) else (if i.val < 1070 then (if i.val < 1069 then 134217775 else 524335) else (if i.val < 1071 then 134742063 else 1572911)))) else (if i.val < 1080 then (if i.val < 1076 then (if i.val < 1074 then (if i.val < 1073 then 135790639 else 9961519) else (if i.val < 1075 then 144179247 else 8239)) else (if i.val < 1078 then (if i.val < 1077 then 134225967 else 532527) else (if i.val < 1079 then 134750255 else 57391))) else (if i.val < 1084 then (if i.val < 1082 then (if i.val < 1081 then 134275119 else 1071) else (if i.val < 1083 then 134218799 else 525359)) else (if i.val < 1086 then (if i.val < 1085 then 134743087 else 263215) else (if i.val < 1087 then 134480943 else 787503)))))) else (if i.val < 1120 then (if i.val < 1104 then (if i.val < 1096 then (if i.val < 1092 then (if i.val < 1090 then (if i.val < 1089 then 135005231 else 590895) else (if i.val < 1091 then 134808623 else 853039)) else (if i.val < 1094 then (if i.val < 1093 then 135070767 else 721967) else (if i.val < 1095 then 134939695 else 984111))) else (if i.val < 1100 then (if i.val < 1098 then (if i.val < 1097 then 135201839 else 9263) else (if i.val < 1099 then 134226991 else 533551)) else (if i.val < 1102 then (if i.val < 1101 then 134751279 else 271407) else (if i.val < 1103 then 134489135 else 795695)))) else (if i.val < 1112 then (if i.val < 1108 then (if i.val < 1106 then (if i.val < 1105 then 135013423 else 7215) else (if i.val < 1107 then 134224943 else 269359)) else (if i.val < 1110 then (if i.val < 1109 then 134487087 else 15407) else (if i.val < 1111 then 134233135 else 277551))) else (if i.val < 1116 then (if i.val < 1114 then (if i.val < 1113 then 134495279 else 64559) else (if i.val < 1115 then 134282287 else 326703)) else (if i.val < 1118 then (if i.val < 1117 then 134544431 else 31) else (if i.val < 1119 then 134217759 else 524319))))) else (if i.val < 1136 then (if i.val < 1128 then (if i.val < 1124 then (if i.val < 1122 then (if i.val < 1121 then 134742047 else 1572895) else (if i.val < 1123 then 135790623 else 9961503)) else (if i.val < 1126 then (if i.val < 1125 then 144179231 else 3670047) else (if i.val < 1127 then 137887775 else 12058655))) else (if i.val < 1132 then (if i.val < 1130 then (if i.val < 1129 then 146276383 else 8223) else (if i.val < 1131 then 134225951 else 532511)) else (if i.val < 1134 then (if i.val < 1133 then 134750239 else 57375) else (if i.val < 1135 then 134275103 else 1055)))) else (if i.val < 1144 then (if i.val < 1140 then (if i.val < 1138 then (if i.val < 1137 then 134218783 else 525343) else (if i.val < 1139 then 134743071 else 590879)) else (if i.val < 1142 then (if i.val < 1141 then 134808607 else 721951) else (if i.val < 1143 then 134939679 else 9247))) else (if i.val < 1148 then (if i.val < 1146 then (if i.val < 1145 then 134226975 else 533535) else (if i.val < 1147 then 134751263 else 7199)) else (if i.val < 1150 then (if i.val < 1149 then 134224927 else 15391) else (if i.val < 1151 then 134233119 else 64543)))))))
/-- Chunk 9 of `rowValue` covering candidate indices `1152` to `1279`. -/
def rowValueChunk9 (i : Fin 1467) : Nat := (if i.val < 1216 then (if i.val < 1184 then (if i.val < 1168 then (if i.val < 1160 then (if i.val < 1156 then (if i.val < 1154 then (if i.val < 1153 then 134282271 else 63) else (if i.val < 1155 then 134217791 else 524351)) else (if i.val < 1158 then (if i.val < 1157 then 134742079 else 1572927) else (if i.val < 1159 then 135790655 else 9961535))) else (if i.val < 1164 then (if i.val < 1162 then (if i.val < 1161 then 144179263 else 3670079) else (if i.val < 1163 then 137887807 else 12058687)) else (if i.val < 1166 then (if i.val < 1165 then 146276415 else 8255) else (if i.val < 1167 then 134225983 else 532543)))) else (if i.val < 1176 then (if i.val < 1172 then (if i.val < 1170 then (if i.val < 1169 then 134750271 else 57407) else (if i.val < 1171 then 134275135 else 1087)) else (if i.val < 1174 then (if i.val < 1173 then 134218815 else 525375) else (if i.val < 1175 then 134743103 else 590911))) else (if i.val < 1180 then (if i.val < 1178 then (if i.val < 1177 then 134808639 else 721983) else (if i.val < 1179 then 134939711 else 9279)) else (if i.val < 1182 then (if i.val < 1181 then 134227007 else 533567) else (if i.val < 1183 then 134751295 else 7231))))) else (if i.val < 1200 then (if i.val < 1192 then (if i.val < 1188 then (if i.val < 1186 then (if i.val < 1185 then 134224959 else 15423) else (if i.val < 1187 then 134233151 else 64575)) else (if i.val < 1190 then (if i.val < 1189 then 134282303 else 127) else (if i.val < 1191 then 134217855 else 524415))) else (if i.val < 1196 then (if i.val < 1194 then (if i.val < 1193 then 134742143 else 1572991) else (if i.val < 1195 then 135790719 else 9961599)) else (if i.val < 1198 then (if i.val < 1197 then 144179327 else 3670143) else (if i.val < 1199 then 137887871 else 12058751)))) else (if i.val < 1208 then (if i.val < 1204 then (if i.val < 1202 then (if i.val < 1201 then 146276479 else 7864447) else (if i.val < 1203 then 142082175 else 16253055)) else (if i.val < 1206 then (if i.val < 1205 then 150470783 else 8319) else (if i.val < 1207 then 134226047 else 532607))) else (if i.val < 1212 then (if i.val < 1210 then (if i.val < 1209 then 134750335 else 57471) else (if i.val < 1211 then 134275199 else 1151)) else (if i.val < 1214 then (if i.val < 1213 then 134218879 else 525439) else (if i.val < 1215 then 134743167 else 590975)))))) else (if i.val < 1248 then (if i.val < 1232 then (if i.val < 1224 then (if i.val < 1220 then (if i.val < 1218 then (if i.val < 1217 then 134808703 else 722047) else (if i.val < 1219 then 134939775 else 9343)) else (if i.val < 1222 then (if i.val < 1221 then 134227071 else 533631) else (if i.val < 1223 then 134751359 else 7295))) else (if i.val < 1228 then (if i.val < 1226 then (if i.val < 1225 then 134225023 else 15487) else (if i.val < 1227 then 134233215 else 64639)) else (if i.val < 1230 then (if i.val < 1229 then 134282367 else 255) else (if i.val < 1231 then 134217983 else 671088895)))) else (if i.val < 1240 then (if i.val < 1236 then (if i.val < 1234 then (if i.val < 1233 then 939524351 else 524543) else (if i.val < 1235 then 134742271 else 671613183)) else (if i.val < 1238 then (if i.val < 1237 then 940048639 else 1573119) else (if i.val < 1239 then 135790847 else 672661759))) else (if i.val < 1244 then (if i.val < 1242 then (if i.val < 1241 then 9961727 else 144179455) else (if i.val < 1243 then 3670271 else 137887999)) else (if i.val < 1246 then (if i.val < 1245 then 674758911 else 12058879) else (if i.val < 1247 then 146276607 else 7864575))))) else (if i.val < 1264 then (if i.val < 1256 then (if i.val < 1252 then (if i.val < 1250 then (if i.val < 1249 then 142082303 else 678953215) else (if i.val < 1251 then 947388671 else 16253183)) else (if i.val < 1254 then (if i.val < 1253 then 150470911 else 687341823) else (if i.val < 1255 then 955777279 else 8447))) else (if i.val < 1260 then (if i.val < 1258 then (if i.val < 1257 then 134226175 else 671097087) else (if i.val < 1259 then 939532543 else 532735)) else (if i.val < 1262 then (if i.val < 1261 then 134750463 else 671621375) else (if i.val < 1263 then 940056831 else 57599)))) else (if i.val < 1272 then (if i.val < 1268 then (if i.val < 1266 then (if i.val < 1265 then 134275327 else 671146239) else (if i.val < 1267 then 939581695 else 1279)) else (if i.val < 1270 then (if i.val < 1269 then 134219007 else 671089919) else (if i.val < 1271 then 939525375 else 525567))) else (if i.val < 1276 then (if i.val < 1274 then (if i.val < 1273 then 134743295 else 671614207) else (if i.val < 1275 then 940049663 else 591103)) else (if i.val < 1278 then (if i.val < 1277 then 134808831 else 671679743) else (if i.val < 1279 then 722175 else 134939903)))))))
/-- Chunk 10 of `rowValue` covering candidate indices `1280` to `1407`. -/
def rowValueChunk10 (i : Fin 1467) : Nat := (if i.val < 1344 then (if i.val < 1312 then (if i.val < 1296 then (if i.val < 1288 then (if i.val < 1284 then (if i.val < 1282 then (if i.val < 1281 then 671810815 else 9471) else (if i.val < 1283 then 134227199 else 671098111)) else (if i.val < 1286 then (if i.val < 1285 then 939533567 else 533759) else (if i.val < 1287 then 134751487 else 671622399))) else (if i.val < 1292 then (if i.val < 1290 then (if i.val < 1289 then 940057855 else 7423) else (if i.val < 1291 then 134225151 else 671096063)) else (if i.val < 1294 then (if i.val < 1293 then 939531519 else 15615) else (if i.val < 1295 then 134233343 else 671104255)))) else (if i.val < 1304 then (if i.val < 1300 then (if i.val < 1298 then (if i.val < 1297 then 939539711 else 64767) else (if i.val < 1299 then 134282495 else 671153407)) else (if i.val < 1302 then (if i.val < 1301 then 939588863 else 511) else (if i.val < 1303 then 134218239 else 671089151))) else (if i.val < 1308 then (if i.val < 1306 then (if i.val < 1305 then 939524607 else 524799) else (if i.val < 1307 then 134742527 else 671613439)) else (if i.val < 1310 then (if i.val < 1309 then 940048895 else 1573375) else (if i.val < 1311 then 135791103 else 672662015))))) else (if i.val < 1328 then (if i.val < 1320 then (if i.val < 1316 then (if i.val < 1314 then (if i.val < 1313 then 9961983 else 144179711) else (if i.val < 1315 then 3670527 else 137888255)) else (if i.val < 1318 then (if i.val < 1317 then 674759167 else 12059135) else (if i.val < 1319 then 146276863 else 7864831))) else (if i.val < 1324 then (if i.val < 1322 then (if i.val < 1321 then 142082559 else 678953471) else (if i.val < 1323 then 947388927 else 16253439)) else (if i.val < 1326 then (if i.val < 1325 then 150471167 else 687342079) else (if i.val < 1327 then 955777535 else 8703)))) else (if i.val < 1336 then (if i.val < 1332 then (if i.val < 1330 then (if i.val < 1329 then 134226431 else 671097343) else (if i.val < 1331 then 939532799 else 532991)) else (if i.val < 1334 then (if i.val < 1333 then 134750719 else 671621631) else (if i.val < 1335 then 940057087 else 57855))) else (if i.val < 1340 then (if i.val < 1338 then (if i.val < 1337 then 134275583 else 671146495) else (if i.val < 1339 then 939581951 else 1535)) else (if i.val < 1342 then (if i.val < 1341 then 134219263 else 671090175) else (if i.val < 1343 then 939525631 else 525823)))))) else (if i.val < 1376 then (if i.val < 1360 then (if i.val < 1352 then (if i.val < 1348 then (if i.val < 1346 then (if i.val < 1345 then 134743551 else 671614463) else (if i.val < 1347 then 940049919 else 591359)) else (if i.val < 1350 then (if i.val < 1349 then 134809087 else 671679999) else (if i.val < 1351 then 722431 else 134940159))) else (if i.val < 1356 then (if i.val < 1354 then (if i.val < 1353 then 671811071 else 9727) else (if i.val < 1355 then 134227455 else 671098367)) else (if i.val < 1358 then (if i.val < 1357 then 939533823 else 534015) else (if i.val < 1359 then 134751743 else 671622655)))) else (if i.val < 1368 then (if i.val < 1364 then (if i.val < 1362 then (if i.val < 1361 then 940058111 else 7679) else (if i.val < 1363 then 134225407 else 671096319)) else (if i.val < 1366 then (if i.val < 1365 then 939531775 else 15871) else (if i.val < 1367 then 134233599 else 671104511))) else (if i.val < 1372 then (if i.val < 1370 then (if i.val < 1369 then 939539967 else 65023) else (if i.val < 1371 then 134282751 else 671153663)) else (if i.val < 1374 then (if i.val < 1373 then 939589119 else 134218751) else (if i.val < 1375 then 671089663 else 939525119))))) else (if i.val < 1392 then (if i.val < 1384 then (if i.val < 1380 then (if i.val < 1378 then (if i.val < 1377 then 704644095 else 771752959) else (if i.val < 1379 then 1040188415 else 134743039)) else (if i.val < 1382 then (if i.val < 1381 then 671613951 else 940049407) else (if i.val < 1383 then 705168383 else 772277247))) else (if i.val < 1388 then (if i.val < 1386 then (if i.val < 1385 then 1040712703 else 135791615) else (if i.val < 1387 then 672662527 else 706216959)) else (if i.val < 1390 then (if i.val < 1389 then 773325823 else 144180223) else (if i.val < 1391 then 137888767 else 674759679)))) else (if i.val < 1400 then (if i.val < 1396 then (if i.val < 1394 then (if i.val < 1393 then 708314111 else 775422975) else (if i.val < 1395 then 146277375 else 142083071)) else (if i.val < 1398 then (if i.val < 1397 then 678953983 else 947389439) else (if i.val < 1399 then 712508415 else 779617279))) else (if i.val < 1404 then (if i.val < 1402 then (if i.val < 1401 then 1048052735 else 150471679) else (if i.val < 1403 then 687342591 else 788005887)) else (if i.val < 1406 then (if i.val < 1405 then 1056441343 else 134226943) else (if i.val < 1407 then 671097855 else 939533311)))))))
/-- Chunk 11 of `rowValue` covering candidate indices `1408` to `1466`. -/
def rowValueChunk11 (i : Fin 1467) : Nat := (if i.val < 1437 then (if i.val < 1422 then (if i.val < 1415 then (if i.val < 1411 then (if i.val < 1409 then 704652287 else (if i.val < 1410 then 134751231 else 671622143)) else (if i.val < 1413 then (if i.val < 1412 then 940057599 else 705176575) else (if i.val < 1414 then 134276095 else 671147007))) else (if i.val < 1418 then (if i.val < 1416 then 939582463 else (if i.val < 1417 then 704701439 else 771810303)) else (if i.val < 1420 then (if i.val < 1419 then 1040245759 else 804840447) else (if i.val < 1421 then 1073275903 else 134219775)))) else (if i.val < 1429 then (if i.val < 1425 then (if i.val < 1423 then 671090687 else (if i.val < 1424 then 939526143 else 704645119)) else (if i.val < 1427 then (if i.val < 1426 then 771753983 else 1040189439) else (if i.val < 1428 then 134744063 else 671614975))) else (if i.val < 1433 then (if i.val < 1431 then (if i.val < 1430 then 940050431 else 705169407) else (if i.val < 1432 then 772278271 else 1040713727)) else (if i.val < 1435 then (if i.val < 1434 then 134809599 else 671680511) else (if i.val < 1436 then 705234943 else 772343807))))) else (if i.val < 1452 then (if i.val < 1444 then (if i.val < 1440 then (if i.val < 1438 then 134940671 else (if i.val < 1439 then 671811583 else 705366015)) else (if i.val < 1442 then (if i.val < 1441 then 772474879 else 134227967) else (if i.val < 1443 then 671098879 else 939534335))) else (if i.val < 1448 then (if i.val < 1446 then (if i.val < 1445 then 704653311 else 134752255) else (if i.val < 1447 then 671623167 else 940058623)) else (if i.val < 1450 then (if i.val < 1449 then 705177599 else 134225919) else (if i.val < 1451 then 671096831 else 939532287)))) else (if i.val < 1459 then (if i.val < 1455 then (if i.val < 1453 then 704651263 else (if i.val < 1454 then 771760127 else 1040195583)) else (if i.val < 1457 then (if i.val < 1456 then 134234111 else 671105023) else (if i.val < 1458 then 939540479 else 704659455))) else (if i.val < 1463 then (if i.val < 1461 then (if i.val < 1460 then 134283263 else 671154175) else (if i.val < 1462 then 939589631 else 704708607)) else (if i.val < 1465 then (if i.val < 1464 then 771817471 else 1040252927) else (if i.val < 1466 then 1073610751 else 1073741823))))))
/-- The natural-number encoding of each candidate, with the first coordinate as bit zero. -/
def rowValue (i : Fin 1467) : Nat := (if i.val < 768 then (if i.val < 384 then (if i.val < 128 then rowValueChunk0 i else (if i.val < 256 then rowValueChunk1 i else rowValueChunk2 i)) else (if i.val < 512 then rowValueChunk3 i else (if i.val < 640 then rowValueChunk4 i else rowValueChunk5 i))) else (if i.val < 1152 then (if i.val < 896 then rowValueChunk6 i else (if i.val < 1024 then rowValueChunk7 i else rowValueChunk8 i)) else (if i.val < 1280 then rowValueChunk9 i else (if i.val < 1408 then rowValueChunk10 i else rowValueChunk11 i))))
/-- The finite table of candidate assignments to the projected study coordinates. -/
def candidates (i : Fin 1467) (j : Fin 30) : Bool := (rowValue i).testBit j.val
/-- The inclusion of the ordered study coordinates into the full Boolean theory. -/
def projection (i : Fin 30) : Fin 149 := (if i.val < 15 then (if i.val < 7 then (if i.val < 3 then (if i.val < 1 then ⟨128, of_decide_eq_true rfl⟩ else (if i.val < 2 then ⟨129, of_decide_eq_true rfl⟩ else ⟨130, of_decide_eq_true rfl⟩)) else (if i.val < 5 then (if i.val < 4 then ⟨141, of_decide_eq_true rfl⟩ else ⟨65, of_decide_eq_true rfl⟩) else (if i.val < 6 then ⟨106, of_decide_eq_true rfl⟩ else ⟨26, of_decide_eq_true rfl⟩))) else (if i.val < 11 then (if i.val < 9 then (if i.val < 8 then ⟨92, of_decide_eq_true rfl⟩ else ⟨25, of_decide_eq_true rfl⟩) else (if i.val < 10 then ⟨99, of_decide_eq_true rfl⟩ else ⟨27, of_decide_eq_true rfl⟩)) else (if i.val < 13 then (if i.val < 12 then ⟨98, of_decide_eq_true rfl⟩ else ⟨7, of_decide_eq_true rfl⟩) else (if i.val < 14 then ⟨86, of_decide_eq_true rfl⟩ else ⟨87, of_decide_eq_true rfl⟩)))) else (if i.val < 22 then (if i.val < 18 then (if i.val < 16 then ⟨84, of_decide_eq_true rfl⟩ else (if i.val < 17 then ⟨11, of_decide_eq_true rfl⟩ else ⟨69, of_decide_eq_true rfl⟩)) else (if i.val < 20 then (if i.val < 19 then ⟨123, of_decide_eq_true rfl⟩ else ⟨135, of_decide_eq_true rfl⟩) else (if i.val < 21 then ⟨134, of_decide_eq_true rfl⟩ else ⟨136, of_decide_eq_true rfl⟩))) else (if i.val < 26 then (if i.val < 24 then (if i.val < 23 then ⟨146, of_decide_eq_true rfl⟩ else ⟨108, of_decide_eq_true rfl⟩) else (if i.val < 25 then ⟨45, of_decide_eq_true rfl⟩ else ⟨90, of_decide_eq_true rfl⟩)) else (if i.val < 28 then (if i.val < 27 then ⟨24, of_decide_eq_true rfl⟩ else ⟨40, of_decide_eq_true rfl⟩) else (if i.val < 29 then ⟨22, of_decide_eq_true rfl⟩ else ⟨97, of_decide_eq_true rfl⟩)))))
end
/-- The clauses of the encoded Boolean theory, indexed in certificate order. -/
@[expose]
noncomputable def clauses (i : Fin 991) : List (Literal 149) := (if i.val < 495 then (if i.val < 247 then (if i.val < 123 then (if i.val < 61 then (if i.val < 30 then (if i.val < 15 then (if i.val < 7 then (if i.val < 3 then (if i.val < 1 then [(⟨2, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)] else (if i.val < 2 then [(⟨2, of_decide_eq_true rfl⟩, false), (⟨58, of_decide_eq_true rfl⟩, true)] else [(⟨2, of_decide_eq_true rfl⟩, false), (⟨104, of_decide_eq_true rfl⟩, true)])) else (if i.val < 5 then (if i.val < 4 then [(⟨2, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, true)] else [(⟨2, of_decide_eq_true rfl⟩, false), (⟨137, of_decide_eq_true rfl⟩, true)]) else (if i.val < 6 then [(⟨3, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨3, of_decide_eq_true rfl⟩, false), (⟨66, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 11 then (if i.val < 9 then (if i.val < 8 then [(⟨3, of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨3, of_decide_eq_true rfl⟩, false), (⟨12, of_decide_eq_true rfl⟩, true)]) else (if i.val < 10 then [(⟨4, of_decide_eq_true rfl⟩, false), (⟨9, of_decide_eq_true rfl⟩, true)] else [(⟨4, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)])) else (if i.val < 13 then (if i.val < 12 then [(⟨4, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨4, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)]) else (if i.val < 14 then [(⟨4, of_decide_eq_true rfl⟩, false), (⟨96, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, false), (⟨127, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 22 then (if i.val < 18 then (if i.val < 16 then [(⟨4, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else (if i.val < 17 then [(⟨5, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨5, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)])) else (if i.val < 20 then (if i.val < 19 then [(⟨5, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, true)] else [(⟨5, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, false)]) else (if i.val < 21 then [(⟨5, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, false)] else [(⟨5, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 26 then (if i.val < 24 then (if i.val < 23 then [(⟨5, of_decide_eq_true rfl⟩, false), (⟨112, of_decide_eq_true rfl⟩, true), (⟨50, of_decide_eq_true rfl⟩, true)] else [(⟨6, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]) else (if i.val < 25 then [(⟨6, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨6, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨80, of_decide_eq_true rfl⟩, true)])) else (if i.val < 28 then (if i.val < 27 then [(⟨6, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, true)] else [(⟨6, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]) else (if i.val < 29 then [(⟨7, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨7, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 45 then (if i.val < 37 then (if i.val < 33 then (if i.val < 31 then [(⟨7, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else (if i.val < 32 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨9, of_decide_eq_true rfl⟩, false), (⟨13, of_decide_eq_true rfl⟩, true)])) else (if i.val < 35 then (if i.val < 34 then [(⟨9, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, true)] else [(⟨10, of_decide_eq_true rfl⟩, false), (⟨110, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]) else (if i.val < 36 then [(⟨10, of_decide_eq_true rfl⟩, false), (⟨110, of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨11, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 41 then (if i.val < 39 then (if i.val < 38 then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)] else [(⟨11, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]) else (if i.val < 40 then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else [(⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨108, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])) else (if i.val < 43 then (if i.val < 42 then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨108, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨11, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true), (⟨25, of_decide_eq_true rfl⟩, true)]) else (if i.val < 44 then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨11, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 53 then (if i.val < 49 then (if i.val < 47 then (if i.val < 46 then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, true)]) else (if i.val < 48 then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else [(⟨11, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if i.val < 51 then (if i.val < 50 then [(⟨11, of_decide_eq_true rfl⟩, false), (⟨139, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else [(⟨12, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨133, of_decide_eq_true rfl⟩, true)]) else (if i.val < 52 then [(⟨12, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, true)] else [(⟨13, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, false), (⟨9, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 57 then (if i.val < 55 then (if i.val < 54 then [(⟨13, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨109, of_decide_eq_true rfl⟩, true)] else [(⟨13, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)]) else (if i.val < 56 then [(⟨13, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨15, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)])) else (if i.val < 59 then (if i.val < 58 then [(⟨15, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, true), (⟨16, of_decide_eq_true rfl⟩, true)] else [(⟨16, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)]) else (if i.val < 60 then [(⟨16, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨16, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, false)])))))) else (if i.val < 92 then (if i.val < 76 then (if i.val < 68 then (if i.val < 64 then (if i.val < 62 then [(⟨17, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)] else (if i.val < 63 then [(⟨17, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨33, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if i.val < 66 then (if i.val < 65 then [(⟨18, of_decide_eq_true rfl⟩, false), (⟨35, of_decide_eq_true rfl⟩, false)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]) else (if i.val < 67 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 72 then (if i.val < 70 then (if i.val < 69 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)]) else (if i.val < 71 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true rfl⟩, true)])) else (if i.val < 74 then (if i.val < 73 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨88, of_decide_eq_true rfl⟩, true)]) else (if i.val < 75 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 84 then (if i.val < 80 then (if i.val < 78 then (if i.val < 77 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, true)]) else (if i.val < 79 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨23, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)])) else (if i.val < 82 then (if i.val < 81 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨46, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)]) else (if i.val < 83 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else [(⟨20, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 88 then (if i.val < 86 then (if i.val < 85 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)]) else (if i.val < 87 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨67, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if i.val < 90 then (if i.val < 89 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨28, of_decide_eq_true rfl⟩, true), (⟨144, of_decide_eq_true rfl⟩, true)]) else (if i.val < 91 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, false), (⟨114, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 107 then (if i.val < 99 then (if i.val < 95 then (if i.val < 93 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)] else (if i.val < 94 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)])) else (if i.val < 97 then (if i.val < 96 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]) else (if i.val < 98 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 103 then (if i.val < 101 then (if i.val < 100 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)]) else (if i.val < 102 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)])) else (if i.val < 105 then (if i.val < 104 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨138, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)]) else (if i.val < 106 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)])))) else (if i.val < 115 then (if i.val < 111 then (if i.val < 109 then (if i.val < 108 then [(⟨22, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨107, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨23, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]) else (if i.val < 110 then [(⟨23, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨24, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)])) else (if i.val < 113 then (if i.val < 112 then [(⟨24, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)] else [(⟨24, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)]) else (if i.val < 114 then [(⟨24, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] else [(⟨25, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 119 then (if i.val < 117 then (if i.val < 116 then [(⟨25, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] else [(⟨25, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)]) else (if i.val < 118 then [(⟨26, of_decide_eq_true rfl⟩, false), (⟨51, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨50, of_decide_eq_true rfl⟩, true)] else [(⟨26, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)])) else (if i.val < 121 then (if i.val < 120 then [(⟨26, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩, true)] else [(⟨26, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true rfl⟩, true)]) else (if i.val < 122 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]))))))) else (if i.val < 185 then (if i.val < 154 then (if i.val < 138 then (if i.val < 130 then (if i.val < 126 then (if i.val < 124 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else (if i.val < 125 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true)])) else (if i.val < 128 then (if i.val < 127 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, true)]) else (if i.val < 129 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 134 then (if i.val < 132 then (if i.val < 131 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]) else (if i.val < 133 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)])) else (if i.val < 136 then (if i.val < 135 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)] else [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨12, of_decide_eq_true rfl⟩, true)]) else (if i.val < 137 then [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 146 then (if i.val < 142 then (if i.val < 140 then (if i.val < 139 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]) else (if i.val < 141 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, true)])) else (if i.val < 144 then (if i.val < 143 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 145 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨27, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 150 then (if i.val < 148 then (if i.val < 147 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)] else [(⟨28, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, false)]) else (if i.val < 149 then [(⟨28, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, false)] else [(⟨28, of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, false)])) else (if i.val < 152 then (if i.val < 151 then [(⟨28, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, false)] else [(⟨29, of_decide_eq_true rfl⟩, false), (⟨2, of_decide_eq_true rfl⟩, true)]) else (if i.val < 153 then [(⟨29, of_decide_eq_true rfl⟩, false), (⟨8, of_decide_eq_true rfl⟩, true)] else [(⟨29, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 169 then (if i.val < 161 then (if i.val < 157 then (if i.val < 155 then [(⟨29, of_decide_eq_true rfl⟩, false), (⟨104, of_decide_eq_true rfl⟩, true)] else (if i.val < 156 then [(⟨29, of_decide_eq_true rfl⟩, false), (⟨120, of_decide_eq_true rfl⟩, true)] else [(⟨31, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)])) else (if i.val < 159 then (if i.val < 158 then [(⟨31, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨31, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)]) else (if i.val < 160 then [(⟨31, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨31, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 165 then (if i.val < 163 then (if i.val < 162 then [(⟨31, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)] else [(⟨31, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)]) else (if i.val < 164 then [(⟨31, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if i.val < 167 then (if i.val < 166 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨13, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨9, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨13, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]) else (if i.val < 168 then [(⟨32, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨32, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 177 then (if i.val < 173 then (if i.val < 171 then (if i.val < 170 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, false), (⟨34, of_decide_eq_true rfl⟩, false), (⟨142, of_decide_eq_true rfl⟩, true)]) else (if i.val < 172 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩, false), (⟨125, of_decide_eq_true rfl⟩, true)])) else (if i.val < 175 then (if i.val < 174 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)]) else (if i.val < 176 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨75, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 181 then (if i.val < 179 then (if i.val < 178 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]) else (if i.val < 180 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)])) else (if i.val < 183 then (if i.val < 182 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, false)]) else (if i.val < 184 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨19, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, true)])))))) else (if i.val < 216 then (if i.val < 200 then (if i.val < 192 then (if i.val < 188 then (if i.val < 186 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else (if i.val < 187 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)])) else (if i.val < 190 then (if i.val < 189 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨110, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true)] else [(⟨38, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, true)]) else (if i.val < 191 then [(⟨38, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] else [(⟨39, of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 196 then (if i.val < 194 then (if i.val < 193 then [(⟨39, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] else [(⟨39, of_decide_eq_true rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, true)]) else (if i.val < 195 then [(⟨39, of_decide_eq_true rfl⟩, false), (⟨100, of_decide_eq_true rfl⟩, true)] else [(⟨39, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)])) else (if i.val < 198 then (if i.val < 197 then [(⟨39, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)] else [(⟨39, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]) else (if i.val < 199 then [(⟨41, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] else [(⟨41, of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 208 then (if i.val < 204 then (if i.val < 202 then (if i.val < 201 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨49, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, true)]) else (if i.val < 203 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨49, of_decide_eq_true rfl⟩, false), (⟨120, of_decide_eq_true rfl⟩, false)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨49, of_decide_eq_true rfl⟩, true)])) else (if i.val < 206 then (if i.val < 205 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨120, of_decide_eq_true rfl⟩, false)]) else (if i.val < 207 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨8, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 212 then (if i.val < 210 then (if i.val < 209 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true), (⟨61, of_decide_eq_true rfl⟩, false)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨137, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨29, of_decide_eq_true rfl⟩, true)]) else (if i.val < 211 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, false), (⟨66, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, true)])) else (if i.val < 214 then (if i.val < 213 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨58, of_decide_eq_true rfl⟩, true)]) else (if i.val < 215 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨57, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 231 then (if i.val < 223 then (if i.val < 219 then (if i.val < 217 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else (if i.val < 218 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)])) else (if i.val < 221 then (if i.val < 220 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨107, of_decide_eq_true rfl⟩, false)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)]) else (if i.val < 222 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨61, of_decide_eq_true rfl⟩, false)]))) else (if i.val < 227 then (if i.val < 225 then (if i.val < 224 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨124, of_decide_eq_true rfl⟩, true)]) else (if i.val < 226 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)])) else (if i.val < 229 then (if i.val < 228 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)]) else (if i.val < 230 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, false), (⟨58, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨57, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨131, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 239 then (if i.val < 235 then (if i.val < 233 then (if i.val < 232 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, false), (⟨137, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨120, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨137, of_decide_eq_true rfl⟩, true)]) else (if i.val < 234 then [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨120, of_decide_eq_true rfl⟩, true)] else [(⟨42, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)])) else (if i.val < 237 then (if i.val < 236 then [(⟨43, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)] else [(⟨44, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, true)]) else (if i.val < 238 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨16, of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 243 then (if i.val < 241 then (if i.val < 240 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 242 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨35, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])) else (if i.val < 245 then (if i.val < 244 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)]) else (if i.val < 246 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, true)])))))))) else (if i.val < 371 then (if i.val < 309 then (if i.val < 278 then (if i.val < 262 then (if i.val < 254 then (if i.val < 250 then (if i.val < 248 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨50, of_decide_eq_true rfl⟩, true)] else (if i.val < 249 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨52, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, true)])) else (if i.val < 252 then (if i.val < 251 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, true)]) else (if i.val < 253 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 258 then (if i.val < 256 then (if i.val < 255 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨96, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)]) else (if i.val < 257 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨124, of_decide_eq_true rfl⟩, true)])) else (if i.val < 260 then (if i.val < 259 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨122, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true)]) else (if i.val < 261 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 270 then (if i.val < 266 then (if i.val < 264 then (if i.val < 263 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨133, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]) else (if i.val < 265 then [(⟨45, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])) else (if i.val < 268 then (if i.val < 267 then [(⟨69, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, true)] else [(⟨69, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)]) else (if i.val < 269 then [(⟨69, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] else [(⟨69, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 274 then (if i.val < 272 then (if i.val < 271 then [(⟨69, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else [(⟨69, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true), (⟨79, of_decide_eq_true rfl⟩, true)]) else (if i.val < 273 then [(⟨46, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨46, of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)])) else (if i.val < 276 then (if i.val < 275 then [(⟨46, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨46, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, true)]) else (if i.val < 277 then [(⟨46, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨46, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 293 then (if i.val < 285 then (if i.val < 281 then (if i.val < 279 then [(⟨46, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true), (⟨71, of_decide_eq_true rfl⟩, true)] else (if i.val < 280 then [(⟨46, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true), (⟨28, of_decide_eq_true rfl⟩, true)] else [(⟨46, of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)])) else (if i.val < 283 then (if i.val < 282 then [(⟨46, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨46, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]) else (if i.val < 284 then [(⟨47, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨47, of_decide_eq_true rfl⟩, false), (⟨31, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 289 then (if i.val < 287 then (if i.val < 286 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, true)]) else (if i.val < 288 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨85, of_decide_eq_true rfl⟩, true)])) else (if i.val < 291 then (if i.val < 290 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true), (⟨22, of_decide_eq_true rfl⟩, false)]) else (if i.val < 292 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨34, of_decide_eq_true rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 301 then (if i.val < 297 then (if i.val < 295 then (if i.val < 294 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]) else (if i.val < 296 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, true), (⟨107, of_decide_eq_true rfl⟩, false)] else [(⟨48, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)])) else (if i.val < 299 then (if i.val < 298 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨48, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)]) else (if i.val < 300 then [(⟨48, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨50, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 305 then (if i.val < 303 then (if i.val < 302 then [(⟨50, of_decide_eq_true rfl⟩, false), (⟨51, of_decide_eq_true rfl⟩, true)] else [(⟨50, of_decide_eq_true rfl⟩, false), (⟨112, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]) else (if i.val < 304 then [(⟨50, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, true)] else [(⟨50, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true rfl⟩, true)])) else (if i.val < 307 then (if i.val < 306 then [(⟨51, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true), (⟨28, of_decide_eq_true rfl⟩, true)] else [(⟨51, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨71, of_decide_eq_true rfl⟩, false)]) else (if i.val < 308 then [(⟨52, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)] else [(⟨53, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨34, of_decide_eq_true rfl⟩, true)])))))) else (if i.val < 340 then (if i.val < 324 then (if i.val < 316 then (if i.val < 312 then (if i.val < 310 then [(⟨54, of_decide_eq_true rfl⟩, false), (⟨57, of_decide_eq_true rfl⟩, true)] else (if i.val < 311 then [(⟨55, of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨55, of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true rfl⟩, true)])) else (if i.val < 314 then (if i.val < 313 then [(⟨55, of_decide_eq_true rfl⟩, false), (⟨133, of_decide_eq_true rfl⟩, true)] else [(⟨55, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]) else (if i.val < 315 then [(⟨55, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 320 then (if i.val < 318 then (if i.val < 317 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]) else (if i.val < 319 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨51, of_decide_eq_true rfl⟩, true)])) else (if i.val < 322 then (if i.val < 321 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨55, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, true)]) else (if i.val < 323 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 332 then (if i.val < 328 then (if i.val < 326 then (if i.val < 325 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨71, of_decide_eq_true rfl⟩, false)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨109, of_decide_eq_true rfl⟩, true)]) else (if i.val < 327 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)])) else (if i.val < 330 then (if i.val < 329 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨52, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)]) else (if i.val < 331 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 336 then (if i.val < 334 then (if i.val < 333 then [(⟨56, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨46, of_decide_eq_true rfl⟩, true)] else [(⟨56, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)]) else (if i.val < 335 then [(⟨59, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨60, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)])) else (if i.val < 338 then (if i.val < 337 then [(⟨60, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨60, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)]) else (if i.val < 339 then [(⟨60, of_decide_eq_true rfl⟩, false), (⟨139, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 355 then (if i.val < 347 then (if i.val < 343 then (if i.val < 341 then [(⟨61, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else (if i.val < 342 then [(⟨61, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)] else [(⟨61, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, true)])) else (if i.val < 345 then (if i.val < 344 then [(⟨62, of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, true)] else [(⟨62, of_decide_eq_true rfl⟩, false), (⟨114, of_decide_eq_true rfl⟩, true)]) else (if i.val < 346 then [(⟨63, of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, true)] else [(⟨63, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 351 then (if i.val < 349 then (if i.val < 348 then [(⟨64, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] else [(⟨64, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)]) else (if i.val < 350 then [(⟨64, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨63, of_decide_eq_true rfl⟩, true)] else [(⟨65, of_decide_eq_true rfl⟩, false), (⟨141, of_decide_eq_true rfl⟩, true)])) else (if i.val < 353 then (if i.val < 352 then [(⟨69, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)] else [(⟨70, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false)]) else (if i.val < 354 then [(⟨130, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 363 then (if i.val < 359 then (if i.val < 357 then (if i.val < 356 then [(⟨72, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨72, of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]) else (if i.val < 358 then [(⟨72, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨72, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true)])) else (if i.val < 361 then (if i.val < 360 then [(⟨72, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] else [(⟨72, of_decide_eq_true rfl⟩, false), (⟨138, of_decide_eq_true rfl⟩, true)]) else (if i.val < 362 then [(⟨73, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, true)] else [(⟨73, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 367 then (if i.val < 365 then (if i.val < 364 then [(⟨73, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, true)] else [(⟨73, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)]) else (if i.val < 366 then [(⟨74, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)] else [(⟨74, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)])) else (if i.val < 369 then (if i.val < 368 then [(⟨74, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨75, of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, true)]) else (if i.val < 370 then [(⟨75, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)] else [(⟨77, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩, true)]))))))) else (if i.val < 433 then (if i.val < 402 then (if i.val < 386 then (if i.val < 378 then (if i.val < 374 then (if i.val < 372 then [(⟨77, of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else (if i.val < 373 then [(⟨77, of_decide_eq_true rfl⟩, false), (⟨55, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨77, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if i.val < 376 then (if i.val < 375 then [(⟨77, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨77, of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, true)]) else (if i.val < 377 then [(⟨77, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, true)] else [(⟨77, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true), (⟨93, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 382 then (if i.val < 380 then (if i.val < 379 then [(⟨77, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨77, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]) else (if i.val < 381 then [(⟨77, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, false), (⟨72, of_decide_eq_true rfl⟩, true)])) else (if i.val < 384 then (if i.val < 383 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false), (⟨50, of_decide_eq_true rfl⟩, true)]) else (if i.val < 385 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 394 then (if i.val < 390 then (if i.val < 388 then (if i.val < 387 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]) else (if i.val < 389 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨88, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)])) else (if i.val < 392 then (if i.val < 391 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨112, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 393 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 398 then (if i.val < 396 then (if i.val < 395 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true)]) else (if i.val < 397 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true rfl⟩, true)])) else (if i.val < 400 then (if i.val < 399 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]) else (if i.val < 401 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨122, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 417 then (if i.val < 409 then (if i.val < 405 then (if i.val < 403 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨124, of_decide_eq_true rfl⟩, true)] else (if i.val < 404 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨138, of_decide_eq_true rfl⟩, true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)])) else (if i.val < 407 then (if i.val < 406 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]) else (if i.val < 408 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true), (⟨67, of_decide_eq_true rfl⟩, false)] else [(⟨79, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 413 then (if i.val < 411 then (if i.val < 410 then [(⟨79, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨70, of_decide_eq_true rfl⟩, false), (⟨110, of_decide_eq_true rfl⟩, true)]) else (if i.val < 412 then [(⟨113, of_decide_eq_true rfl⟩, false), (⟨18, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, false)] else [(⟨113, of_decide_eq_true rfl⟩, false), (⟨18, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false)])) else (if i.val < 415 then (if i.val < 414 then [(⟨80, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨80, of_decide_eq_true rfl⟩, false), (⟨19, of_decide_eq_true rfl⟩, true)]) else (if i.val < 416 then [(⟨80, of_decide_eq_true rfl⟩, false), (⟨139, of_decide_eq_true rfl⟩, true)] else [(⟨80, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 425 then (if i.val < 421 then (if i.val < 419 then (if i.val < 418 then [(⟨85, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, true)] else [(⟨85, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, true)]) else (if i.val < 420 then [(⟨85, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨107, of_decide_eq_true rfl⟩, false)] else [(⟨81, of_decide_eq_true rfl⟩, false), (⟨35, of_decide_eq_true rfl⟩, true)])) else (if i.val < 423 then (if i.val < 422 then [(⟨82, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨82, of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, true)]) else (if i.val < 424 then [(⟨82, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)] else [(⟨82, of_decide_eq_true rfl⟩, false), (⟨35, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 429 then (if i.val < 427 then (if i.val < 426 then [(⟨90, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)] else [(⟨82, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩, true)]) else (if i.val < 428 then [(⟨82, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)] else [(⟨83, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)])) else (if i.val < 431 then (if i.val < 430 then [(⟨83, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩, true)] else [(⟨83, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)]) else (if i.val < 432 then [(⟨27, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)] else [(⟨83, of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)])))))) else (if i.val < 464 then (if i.val < 448 then (if i.val < 440 then (if i.val < 436 then (if i.val < 434 then [(⟨83, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)] else (if i.val < 435 then [(⟨83, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨83, of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, true)])) else (if i.val < 438 then (if i.val < 437 then [(⟨83, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨83, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)]) else (if i.val < 439 then [(⟨83, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨75, of_decide_eq_true rfl⟩, true)] else [(⟨84, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 444 then (if i.val < 442 then (if i.val < 441 then [(⟨84, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨84, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]) else (if i.val < 443 then [(⟨85, of_decide_eq_true rfl⟩, false), (⟨30, of_decide_eq_true rfl⟩, true)] else [(⟨85, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true)])) else (if i.val < 446 then (if i.val < 445 then [(⟨85, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] else [(⟨85, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)]) else (if i.val < 447 then [(⟨85, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)] else [(⟨24, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 456 then (if i.val < 452 then (if i.val < 450 then (if i.val < 449 then [(⟨86, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨77, of_decide_eq_true rfl⟩, true)] else [(⟨86, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)]) else (if i.val < 451 then [(⟨86, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨86, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)])) else (if i.val < 454 then (if i.val < 453 then [(⟨86, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)] else [(⟨86, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)]) else (if i.val < 455 then [(⟨86, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)] else [(⟨87, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 460 then (if i.val < 458 then (if i.val < 457 then [(⟨88, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)]) else (if i.val < 459 then [(⟨89, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨89, of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, true)])) else (if i.val < 462 then (if i.val < 461 then [(⟨90, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] else [(⟨90, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, true)]) else (if i.val < 463 then [(⟨90, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)] else [(⟨90, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 479 then (if i.val < 471 then (if i.val < 467 then (if i.val < 465 then [(⟨90, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)] else (if i.val < 466 then [(⟨90, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, true)] else [(⟨90, of_decide_eq_true rfl⟩, false), (⟨125, of_decide_eq_true rfl⟩, true)])) else (if i.val < 469 then (if i.val < 468 then [(⟨90, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨90, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]) else (if i.val < 470 then [(⟨90, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)] else [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]))) else (if i.val < 475 then (if i.val < 473 then (if i.val < 472 then [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]) else (if i.val < 474 then [(⟨91, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true rfl⟩, false), (⟨13, of_decide_eq_true rfl⟩, false), (⟨9, of_decide_eq_true rfl⟩, true)])) else (if i.val < 477 then (if i.val < 476 then [(⟨91, of_decide_eq_true rfl⟩, false), (⟨19, of_decide_eq_true rfl⟩, true)] else [(⟨91, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, true)]) else (if i.val < 478 then [(⟨91, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨91, of_decide_eq_true rfl⟩, false), (⟨80, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 487 then (if i.val < 483 then (if i.val < 481 then (if i.val < 480 then [(⟨128, of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨91, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)]) else (if i.val < 482 then [(⟨91, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, false), (⟨127, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)] else [(⟨91, of_decide_eq_true rfl⟩, false), (⟨127, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)])) else (if i.val < 485 then (if i.val < 484 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]) else (if i.val < 486 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]))) else (if i.val < 491 then (if i.val < 489 then (if i.val < 488 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)] else [(⟨110, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)]) else (if i.val < 490 then [(⟨92, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)] else [(⟨92, of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)])) else (if i.val < 493 then (if i.val < 492 then [(⟨92, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨92, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]) else (if i.val < 494 then [(⟨92, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, true)] else [(⟨92, of_decide_eq_true rfl⟩, false), (⟨100, of_decide_eq_true rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, true)]))))))))) else (if i.val < 743 then (if i.val < 619 then (if i.val < 557 then (if i.val < 526 then (if i.val < 510 then (if i.val < 502 then (if i.val < 498 then (if i.val < 496 then [(⟨92, of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)] else (if i.val < 497 then [(⟨92, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, false), (⟨138, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨71, of_decide_eq_true rfl⟩, true), (⟨116, of_decide_eq_true rfl⟩, true)])) else (if i.val < 500 then (if i.val < 499 then [(⟨24, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨113, of_decide_eq_true rfl⟩, true), (⟨33, of_decide_eq_true rfl⟩, true)]) else (if i.val < 501 then [(⟨129, of_decide_eq_true rfl⟩, true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨56, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 506 then (if i.val < 504 then (if i.val < 503 then [(⟨129, of_decide_eq_true rfl⟩, true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨86, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨86, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]) else (if i.val < 505 then [(⟨129, of_decide_eq_true rfl⟩, true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨98, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, true), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨98, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])) else (if i.val < 508 then (if i.val < 507 then [(⟨94, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] else [(⟨95, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, true)]) else (if i.val < 509 then [(⟨95, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, true)] else [(⟨95, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 518 then (if i.val < 514 then (if i.val < 512 then (if i.val < 511 then [(⟨78, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨96, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]) else (if i.val < 513 then [(⟨96, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨96, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])) else (if i.val < 516 then (if i.val < 515 then [(⟨96, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨96, of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true rfl⟩, true)]) else (if i.val < 517 then [(⟨96, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] else [(⟨96, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 522 then (if i.val < 520 then (if i.val < 519 then [(⟨96, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨96, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, true)]) else (if i.val < 521 then [(⟨96, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨6, of_decide_eq_true rfl⟩, true)] else [(⟨96, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)])) else (if i.val < 524 then (if i.val < 523 then [(⟨97, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨97, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]) else (if i.val < 525 then [(⟨97, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] else [(⟨97, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 541 then (if i.val < 533 then (if i.val < 529 then (if i.val < 527 then [(⟨97, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] else (if i.val < 528 then [(⟨97, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨97, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)])) else (if i.val < 531 then (if i.val < 530 then [(⟨97, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨98, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, false), (⟨120, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)]) else (if i.val < 532 then [(⟨98, of_decide_eq_true rfl⟩, false), (⟨66, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, true)] else [(⟨98, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 537 then (if i.val < 535 then (if i.val < 534 then [(⟨98, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else [(⟨98, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true), (⟨138, of_decide_eq_true rfl⟩, true)]) else (if i.val < 536 then [(⟨98, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true), (⟨138, of_decide_eq_true rfl⟩, true)] else [(⟨99, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)])) else (if i.val < 539 then (if i.val < 538 then [(⟨99, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] else [(⟨99, of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true rfl⟩, true)]) else (if i.val < 540 then [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)] else [(⟨24, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true), (⟨61, of_decide_eq_true rfl⟩, false)])))) else (if i.val < 549 then (if i.val < 545 then (if i.val < 543 then (if i.val < 542 then [(⟨26, of_decide_eq_true rfl⟩, false), (⟨100, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] else [(⟨101, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)]) else (if i.val < 544 then [(⟨102, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)] else [(⟨103, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)])) else (if i.val < 547 then (if i.val < 546 then [(⟨103, of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)] else [(⟨104, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)]) else (if i.val < 548 then [(⟨104, of_decide_eq_true rfl⟩, false), (⟨49, of_decide_eq_true rfl⟩, false)] else [(⟨104, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, false), (⟨2, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 553 then (if i.val < 551 then (if i.val < 550 then [(⟨105, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)] else [(⟨105, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)]) else (if i.val < 552 then [(⟨105, of_decide_eq_true rfl⟩, false), (⟨100, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)])) else (if i.val < 555 then (if i.val < 554 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨112, of_decide_eq_true rfl⟩, true)]) else (if i.val < 556 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)])))))) else (if i.val < 588 then (if i.val < 572 then (if i.val < 564 then (if i.val < 560 then (if i.val < 558 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨52, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else (if i.val < 559 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)])) else (if i.val < 562 then (if i.val < 561 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)]) else (if i.val < 563 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 568 then (if i.val < 566 then (if i.val < 565 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)]) else (if i.val < 567 then [(⟨106, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨88, of_decide_eq_true rfl⟩, true)])) else (if i.val < 570 then (if i.val < 569 then [(⟨107, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, true)] else [(⟨107, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)]) else (if i.val < 571 then [(⟨107, of_decide_eq_true rfl⟩, false), (⟨55, of_decide_eq_true rfl⟩, true)] else [(⟨107, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 580 then (if i.val < 576 then (if i.val < 574 then (if i.val < 573 then [(⟨107, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, false)] else [(⟨107, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 575 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)] else [(⟨108, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)])) else (if i.val < 578 then (if i.val < 577 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)] else [(⟨108, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)]) else (if i.val < 579 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨108, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨29, of_decide_eq_true rfl⟩, false)]))) else (if i.val < 584 then (if i.val < 582 then (if i.val < 581 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨69, of_decide_eq_true rfl⟩, false)] else [(⟨108, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨61, of_decide_eq_true rfl⟩, false)]) else (if i.val < 583 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨3, of_decide_eq_true rfl⟩, false)] else [(⟨108, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨93, of_decide_eq_true rfl⟩, true)])) else (if i.val < 586 then (if i.val < 585 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨70, of_decide_eq_true rfl⟩, true), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]) else (if i.val < 587 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 603 then (if i.val < 595 then (if i.val < 591 then (if i.val < 589 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)] else (if i.val < 590 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨108, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if i.val < 593 then (if i.val < 592 then [(⟨108, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, true)]) else (if i.val < 594 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 599 then (if i.val < 597 then (if i.val < 596 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨75, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)]) else (if i.val < 598 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, true)])) else (if i.val < 601 then (if i.val < 600 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, true)]) else (if i.val < 602 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 611 then (if i.val < 607 then (if i.val < 605 then (if i.val < 604 then [(⟨111, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, true), (⟨16, of_decide_eq_true rfl⟩, true)] else [(⟨113, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)]) else (if i.val < 606 then [(⟨113, of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨113, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, true)])) else (if i.val < 609 then (if i.val < 608 then [(⟨113, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨90, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)]) else (if i.val < 610 then [(⟨113, of_decide_eq_true rfl⟩, false), (⟨94, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨113, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 615 then (if i.val < 613 then (if i.val < 612 then [(⟨113, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨133, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨113, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)]) else (if i.val < 614 then [(⟨114, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)] else [(⟨114, of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, true)])) else (if i.val < 617 then (if i.val < 616 then [(⟨114, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨115, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)]) else (if i.val < 618 then [(⟨115, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true), (⟨71, of_decide_eq_true rfl⟩, true)] else [(⟨116, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]))))))) else (if i.val < 681 then (if i.val < 650 then (if i.val < 634 then (if i.val < 626 then (if i.val < 622 then (if i.val < 620 then [(⟨116, of_decide_eq_true rfl⟩, false), (⟨71, of_decide_eq_true rfl⟩, false)] else (if i.val < 621 then [(⟨116, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else [(⟨116, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])) else (if i.val < 624 then (if i.val < 623 then [(⟨117, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨117, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, true)]) else (if i.val < 625 then [(⟨117, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨117, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 630 then (if i.val < 628 then (if i.val < 627 then [(⟨117, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, false)]) else (if i.val < 629 then [(⟨130, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨61, of_decide_eq_true rfl⟩, false)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, false)])) else (if i.val < 632 then (if i.val < 631 then [(⟨130, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, false), (⟨93, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 633 then [(⟨117, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, true)] else [(⟨117, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 642 then (if i.val < 638 then (if i.val < 636 then (if i.val < 635 then [(⟨117, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨118, of_decide_eq_true rfl⟩, true)] else [(⟨118, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)]) else (if i.val < 637 then [(⟨118, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true)] else [(⟨119, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)])) else (if i.val < 640 then (if i.val < 639 then [(⟨120, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, true)] else [(⟨120, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)]) else (if i.val < 641 then [(⟨120, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩, true)] else [(⟨120, of_decide_eq_true rfl⟩, false), (⟨57, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 646 then (if i.val < 644 then (if i.val < 643 then [(⟨120, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨120, of_decide_eq_true rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, true)]) else (if i.val < 645 then [(⟨120, of_decide_eq_true rfl⟩, false), (⟨137, of_decide_eq_true rfl⟩, true)] else [(⟨124, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)])) else (if i.val < 648 then (if i.val < 647 then [(⟨124, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, true)] else [(⟨124, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true), (⟨98, of_decide_eq_true rfl⟩, true)]) else (if i.val < 649 then [(⟨124, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨121, of_decide_eq_true rfl⟩, false), (⟨30, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 665 then (if i.val < 657 then (if i.val < 653 then (if i.val < 651 then [(⟨121, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)] else (if i.val < 652 then [(⟨121, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, true)] else [(⟨122, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)])) else (if i.val < 655 then (if i.val < 654 then [(⟨122, of_decide_eq_true rfl⟩, false), (⟨12, of_decide_eq_true rfl⟩, true)] else [(⟨122, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true), (⟨136, of_decide_eq_true rfl⟩, true)]) else (if i.val < 656 then [(⟨122, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true), (⟨135, of_decide_eq_true rfl⟩, true)] else [(⟨122, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 661 then (if i.val < 659 then (if i.val < 658 then [(⟨123, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)] else [(⟨123, of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)]) else (if i.val < 660 then [(⟨123, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)] else [(⟨123, of_decide_eq_true rfl⟩, false), (⟨51, of_decide_eq_true rfl⟩, true)])) else (if i.val < 663 then (if i.val < 662 then [(⟨123, of_decide_eq_true rfl⟩, false), (⟨100, of_decide_eq_true rfl⟩, true)] else [(⟨125, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true rfl⟩, true)]) else (if i.val < 664 then [(⟨125, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨125, of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 673 then (if i.val < 669 then (if i.val < 667 then (if i.val < 666 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨2, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, true)]) else (if i.val < 668 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨66, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, true)])) else (if i.val < 671 then (if i.val < 670 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, true)]) else (if i.val < 672 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 677 then (if i.val < 675 then (if i.val < 674 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨8, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, true)]) else (if i.val < 676 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true rfl⟩, true)])) else (if i.val < 679 then (if i.val < 678 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩, true)]) else (if i.val < 680 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨55, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)])))))) else (if i.val < 712 then (if i.val < 696 then (if i.val < 688 then (if i.val < 684 then (if i.val < 682 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨58, of_decide_eq_true rfl⟩, true)] else (if i.val < 683 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)])) else (if i.val < 686 then (if i.val < 685 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨122, of_decide_eq_true rfl⟩, true)]) else (if i.val < 687 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨124, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 692 then (if i.val < 690 then (if i.val < 689 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨133, of_decide_eq_true rfl⟩, true)]) else (if i.val < 691 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨137, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩, true)])) else (if i.val < 694 then (if i.val < 693 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true), (⟨49, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨104, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)]) else (if i.val < 695 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨120, of_decide_eq_true rfl⟩, false), (⟨29, of_decide_eq_true rfl⟩, true)] else [(⟨127, of_decide_eq_true rfl⟩, false), (⟨13, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 704 then (if i.val < 700 then (if i.val < 698 then (if i.val < 697 then [(⟨127, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)] else [(⟨127, of_decide_eq_true rfl⟩, false), (⟨109, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)]) else (if i.val < 699 then [(⟨128, of_decide_eq_true rfl⟩, false), (⟨3, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)])) else (if i.val < 702 then (if i.val < 701 then [(⟨128, of_decide_eq_true rfl⟩, false), (⟨12, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)]) else (if i.val < 703 then [(⟨128, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 708 then (if i.val < 706 then (if i.val < 705 then [(⟨128, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, false), (⟨141, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)]) else (if i.val < 707 then [(⟨129, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, false), (⟨5, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)])) else (if i.val < 710 then (if i.val < 709 then [(⟨129, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true rfl⟩, true)]) else (if i.val < 711 then [(⟨129, of_decide_eq_true rfl⟩, false), (⟨127, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 727 then (if i.val < 719 then (if i.val < 715 then (if i.val < 713 then [(⟨129, of_decide_eq_true rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] else (if i.val < 714 then [(⟨129, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, false), (⟨67, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, false)])) else (if i.val < 717 then (if i.val < 716 then [(⟨129, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨19, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨80, of_decide_eq_true rfl⟩, true)]) else (if i.val < 718 then [(⟨130, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 723 then (if i.val < 721 then (if i.val < 720 then [(⟨130, of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨114, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)]) else (if i.val < 722 then [(⟨130, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)])) else (if i.val < 725 then (if i.val < 724 then [(⟨134, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)] else [(⟨134, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)]) else (if i.val < 726 then [(⟨134, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, true)] else [(⟨134, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 735 then (if i.val < 731 then (if i.val < 729 then (if i.val < 728 then [(⟨134, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else [(⟨135, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)]) else (if i.val < 730 then [(⟨135, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨135, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)])) else (if i.val < 733 then (if i.val < 732 then [(⟨136, of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩, true)] else [(⟨136, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)]) else (if i.val < 734 then [(⟨136, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)] else [(⟨136, of_decide_eq_true rfl⟩, false), (⟨141, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 739 then (if i.val < 737 then (if i.val < 736 then [(⟨138, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨25, of_decide_eq_true rfl⟩, true)] else [(⟨138, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, true), (⟨56, of_decide_eq_true rfl⟩, true)]) else (if i.val < 738 then [(⟨138, of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] else [(⟨138, of_decide_eq_true rfl⟩, false), (⟨69, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)])) else (if i.val < 741 then (if i.val < 740 then [(⟨138, of_decide_eq_true rfl⟩, false), (⟨67, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)] else [(⟨138, of_decide_eq_true rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, true)]) else (if i.val < 742 then [(⟨138, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] else [(⟨138, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)])))))))) else (if i.val < 867 then (if i.val < 805 then (if i.val < 774 then (if i.val < 758 then (if i.val < 750 then (if i.val < 746 then (if i.val < 744 then [(⟨138, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)] else (if i.val < 745 then [(⟨138, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)] else [(⟨138, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)])) else (if i.val < 748 then (if i.val < 747 then [(⟨138, of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)] else [(⟨139, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)]) else (if i.val < 749 then [(⟨140, of_decide_eq_true rfl⟩, false), (⟨76, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨140, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 754 then (if i.val < 752 then (if i.val < 751 then [(⟨141, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)] else [(⟨143, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)]) else (if i.val < 753 then [(⟨143, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, false), (⟨126, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)])) else (if i.val < 756 then (if i.val < 755 then [(⟨145, of_decide_eq_true rfl⟩, false), (⟨30, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨30, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)]) else (if i.val < 757 then [(⟨128, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 766 then (if i.val < 762 then (if i.val < 760 then (if i.val < 759 then [(⟨146, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)] else [(⟨146, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)]) else (if i.val < 761 then [(⟨146, of_decide_eq_true rfl⟩, false), (⟨34, of_decide_eq_true rfl⟩, true)] else [(⟨82, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, true)])) else (if i.val < 764 then (if i.val < 763 then [(⟨146, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, true)] else [(⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, true)]) else (if i.val < 765 then [(⟨146, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)] else [(⟨146, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 770 then (if i.val < 768 then (if i.val < 767 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨0, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨1, of_decide_eq_true rfl⟩, true)]) else (if i.val < 769 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨4, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨5, of_decide_eq_true rfl⟩, false)])) else (if i.val < 772 then (if i.val < 771 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨6, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨7, of_decide_eq_true rfl⟩, true)]) else (if i.val < 773 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨8, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨9, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 789 then (if i.val < 781 then (if i.val < 777 then (if i.val < 775 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨10, of_decide_eq_true rfl⟩, true)] else (if i.val < 776 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨11, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨12, of_decide_eq_true rfl⟩, true)])) else (if i.val < 779 then (if i.val < 778 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨13, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨14, of_decide_eq_true rfl⟩, true)]) else (if i.val < 780 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨15, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨16, of_decide_eq_true rfl⟩, false)]))) else (if i.val < 785 then (if i.val < 783 then (if i.val < 782 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨17, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨18, of_decide_eq_true rfl⟩, false)]) else (if i.val < 784 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨19, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨20, of_decide_eq_true rfl⟩, true)])) else (if i.val < 787 then (if i.val < 786 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨21, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨22, of_decide_eq_true rfl⟩, true)]) else (if i.val < 788 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨24, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨25, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 797 then (if i.val < 793 then (if i.val < 791 then (if i.val < 790 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨26, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨27, of_decide_eq_true rfl⟩, true)]) else (if i.val < 792 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨28, of_decide_eq_true rfl⟩, false)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨30, of_decide_eq_true rfl⟩, true)])) else (if i.val < 795 then (if i.val < 794 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨31, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨32, of_decide_eq_true rfl⟩, true)]) else (if i.val < 796 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨33, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨34, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 801 then (if i.val < 799 then (if i.val < 798 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨35, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨36, of_decide_eq_true rfl⟩, true)]) else (if i.val < 800 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨37, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨38, of_decide_eq_true rfl⟩, true)])) else (if i.val < 803 then (if i.val < 802 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨39, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨40, of_decide_eq_true rfl⟩, true)]) else (if i.val < 804 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨41, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨42, of_decide_eq_true rfl⟩, true)])))))) else (if i.val < 836 then (if i.val < 820 then (if i.val < 812 then (if i.val < 808 then (if i.val < 806 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨43, of_decide_eq_true rfl⟩, true)] else (if i.val < 807 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨44, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨45, of_decide_eq_true rfl⟩, true)])) else (if i.val < 810 then (if i.val < 809 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨46, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨47, of_decide_eq_true rfl⟩, true)]) else (if i.val < 811 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨48, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨50, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 816 then (if i.val < 814 then (if i.val < 813 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨51, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨52, of_decide_eq_true rfl⟩, true)]) else (if i.val < 815 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨53, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨54, of_decide_eq_true rfl⟩, true)])) else (if i.val < 818 then (if i.val < 817 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨55, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨56, of_decide_eq_true rfl⟩, true)]) else (if i.val < 819 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨57, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨58, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 828 then (if i.val < 824 then (if i.val < 822 then (if i.val < 821 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨59, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨60, of_decide_eq_true rfl⟩, true)]) else (if i.val < 823 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨62, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨63, of_decide_eq_true rfl⟩, true)])) else (if i.val < 826 then (if i.val < 825 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨64, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨65, of_decide_eq_true rfl⟩, true)]) else (if i.val < 827 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨68, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨71, of_decide_eq_true rfl⟩, false)]))) else (if i.val < 832 then (if i.val < 830 then (if i.val < 829 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨72, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨73, of_decide_eq_true rfl⟩, true)]) else (if i.val < 831 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨74, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨75, of_decide_eq_true rfl⟩, true)])) else (if i.val < 834 then (if i.val < 833 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨77, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨78, of_decide_eq_true rfl⟩, true)]) else (if i.val < 835 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨79, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨80, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 851 then (if i.val < 843 then (if i.val < 839 then (if i.val < 837 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨81, of_decide_eq_true rfl⟩, true)] else (if i.val < 838 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨82, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨83, of_decide_eq_true rfl⟩, true)])) else (if i.val < 841 then (if i.val < 840 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨84, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨85, of_decide_eq_true rfl⟩, true)]) else (if i.val < 842 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨86, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨87, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 847 then (if i.val < 845 then (if i.val < 844 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨88, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨89, of_decide_eq_true rfl⟩, true)]) else (if i.val < 846 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨90, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨91, of_decide_eq_true rfl⟩, true)])) else (if i.val < 849 then (if i.val < 848 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨92, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨95, of_decide_eq_true rfl⟩, true)]) else (if i.val < 850 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨96, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨97, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 859 then (if i.val < 855 then (if i.val < 853 then (if i.val < 852 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨98, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨99, of_decide_eq_true rfl⟩, true)]) else (if i.val < 854 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨100, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨101, of_decide_eq_true rfl⟩, true)])) else (if i.val < 857 then (if i.val < 856 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨102, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨103, of_decide_eq_true rfl⟩, true)]) else (if i.val < 858 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨105, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨106, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 863 then (if i.val < 861 then (if i.val < 860 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨107, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨108, of_decide_eq_true rfl⟩, true)]) else (if i.val < 862 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨109, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨111, of_decide_eq_true rfl⟩, true)])) else (if i.val < 865 then (if i.val < 864 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨112, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨113, of_decide_eq_true rfl⟩, true)]) else (if i.val < 866 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨114, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨115, of_decide_eq_true rfl⟩, true)]))))))) else (if i.val < 929 then (if i.val < 898 then (if i.val < 882 then (if i.val < 874 then (if i.val < 870 then (if i.val < 868 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨116, of_decide_eq_true rfl⟩, true)] else (if i.val < 869 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨117, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨118, of_decide_eq_true rfl⟩, true)])) else (if i.val < 872 then (if i.val < 871 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨119, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨121, of_decide_eq_true rfl⟩, true)]) else (if i.val < 873 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨122, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨123, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 878 then (if i.val < 876 then (if i.val < 875 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨124, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨125, of_decide_eq_true rfl⟩, true)]) else (if i.val < 877 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨127, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨128, of_decide_eq_true rfl⟩, true)])) else (if i.val < 880 then (if i.val < 879 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨129, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨130, of_decide_eq_true rfl⟩, true)]) else (if i.val < 881 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨131, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨132, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 890 then (if i.val < 886 then (if i.val < 884 then (if i.val < 883 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨133, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨134, of_decide_eq_true rfl⟩, true)]) else (if i.val < 885 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨135, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨136, of_decide_eq_true rfl⟩, true)])) else (if i.val < 888 then (if i.val < 887 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨137, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨138, of_decide_eq_true rfl⟩, true)]) else (if i.val < 889 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨139, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨140, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 894 then (if i.val < 892 then (if i.val < 891 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨141, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨142, of_decide_eq_true rfl⟩, true)]) else (if i.val < 893 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨143, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨144, of_decide_eq_true rfl⟩, true)])) else (if i.val < 896 then (if i.val < 895 then [(⟨126, of_decide_eq_true rfl⟩, false), (⟨145, of_decide_eq_true rfl⟩, true)] else [(⟨126, of_decide_eq_true rfl⟩, false), (⟨146, of_decide_eq_true rfl⟩, true)]) else (if i.val < 897 then [(⟨60, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 913 then (if i.val < 905 then (if i.val < 901 then (if i.val < 899 then [(⟨113, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else (if i.val < 900 then [(⟨82, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨90, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])) else (if i.val < 903 then (if i.val < 902 then [(⟨130, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨22, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 904 then [(⟨117, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨39, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 909 then (if i.val < 907 then (if i.val < 906 then [(⟨115, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨143, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 908 then [(⟨128, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨129, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])) else (if i.val < 911 then (if i.val < 910 then [(⟨141, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨106, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 912 then [(⟨26, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨92, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 921 then (if i.val < 917 then (if i.val < 915 then (if i.val < 914 then [(⟨25, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨99, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 916 then [(⟨27, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨98, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])) else (if i.val < 919 then (if i.val < 918 then [(⟨86, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨87, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 920 then [(⟨134, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨136, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 925 then (if i.val < 923 then (if i.val < 922 then [(⟨146, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨81, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 924 then [(⟨32, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])) else (if i.val < 927 then (if i.val < 926 then [(⟨65, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨112, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 928 then [(⟨100, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨88, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])))))) else (if i.val < 960 then (if i.val < 944 then (if i.val < 936 then (if i.val < 932 then (if i.val < 930 then [(⟨118, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else (if i.val < 931 then [(⟨97, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨41, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)])) else (if i.val < 934 then (if i.val < 933 then [(⟨78, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨138, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 935 then [(⟨123, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨135, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 940 then (if i.val < 938 then (if i.val < 937 then [(⟨50, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨108, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 939 then [(⟨24, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨110, of_decide_eq_true rfl⟩, false), (⟨147, of_decide_eq_true rfl⟩, true)])) else (if i.val < 942 then (if i.val < 941 then [(⟨4, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨72, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)]) else (if i.val < 943 then [(⟨6, of_decide_eq_true rfl⟩, true), (⟨147, of_decide_eq_true rfl⟩, true)] else [(⟨5, of_decide_eq_true rfl⟩, false), (⟨147, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 952 then (if i.val < 948 then (if i.val < 946 then (if i.val < 945 then [(⟨60, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨111, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 947 then [(⟨113, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨82, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)])) else (if i.val < 950 then (if i.val < 949 then [(⟨90, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨130, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 951 then [(⟨22, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨117, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 956 then (if i.val < 954 then (if i.val < 953 then [(⟨39, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨115, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 955 then [(⟨143, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨128, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)])) else (if i.val < 958 then (if i.val < 957 then [(⟨129, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨141, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 959 then [(⟨106, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨26, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]))))) else (if i.val < 975 then (if i.val < 967 then (if i.val < 963 then (if i.val < 961 then [(⟨92, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else (if i.val < 962 then [(⟨25, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨99, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)])) else (if i.val < 965 then (if i.val < 964 then [(⟨27, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨98, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 966 then [(⟨86, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨87, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 971 then (if i.val < 969 then (if i.val < 968 then [(⟨134, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨136, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 970 then [(⟨146, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨81, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)])) else (if i.val < 973 then (if i.val < 972 then [(⟨32, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨45, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 974 then [(⟨65, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨112, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)])))) else (if i.val < 983 then (if i.val < 979 then (if i.val < 977 then (if i.val < 976 then [(⟨100, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨88, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 978 then [(⟨118, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨97, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)])) else (if i.val < 981 then (if i.val < 980 then [(⟨41, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨78, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 982 then [(⟨138, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨123, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]))) else (if i.val < 987 then (if i.val < 985 then (if i.val < 984 then [(⟨135, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨50, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 986 then [(⟨108, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨24, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)])) else (if i.val < 989 then (if i.val < 988 then [(⟨4, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨72, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)]) else (if i.val < 990 then [(⟨6, of_decide_eq_true rfl⟩, true), (⟨148, of_decide_eq_true rfl⟩, true)] else [(⟨5, of_decide_eq_true rfl⟩, false), (⟨148, of_decide_eq_true rfl⟩, true)]))))))))))
/-- The coverage subtree at node 4; `checked4` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert4 : Certificate 149 1467 991 := (.reject ⟨924, of_decide_eq_true rfl⟩)
private theorem checked4 : Certificate.checkMask projection candidates clauses 0 178406046658836715366901612024873934361985024 cert4 = true := by
  decide +kernel
/-- The coverage subtree at node 6; `checked6` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert6 : Certificate 149 1467 991 := (.reject ⟨972, of_decide_eq_true rfl⟩)
private theorem checked6 : Certificate.checkMask projection candidates clauses 178405961588244985132285746181186892047843328 356812008247081700499187358206060826409828352 cert6 = true := by
  decide +kernel
/-- The coverage subtree at node 44; `checked44` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert44 : Certificate 149 1467 991 := (.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨106, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨0, of_decide_eq_true rfl⟩)
(.accept ⟨4, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1, of_decide_eq_true rfl⟩)
(.accept ⟨5, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨8, of_decide_eq_true rfl⟩)
(.accept ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨9, of_decide_eq_true rfl⟩)
(.accept ⟨13, of_decide_eq_true rfl⟩)))))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨96, of_decide_eq_true rfl⟩)
(.accept ⟨100, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨169, of_decide_eq_true rfl⟩)
(.accept ⟨173, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨104, of_decide_eq_true rfl⟩)
(.accept ⟨108, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨177, of_decide_eq_true rfl⟩)
(.accept ⟨181, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨97, of_decide_eq_true rfl⟩)
(.accept ⟨101, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨170, of_decide_eq_true rfl⟩)
(.accept ⟨174, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨105, of_decide_eq_true rfl⟩)
(.accept ⟨109, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨178, of_decide_eq_true rfl⟩)
(.accept ⟨182, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨177, of_decide_eq_true rfl⟩))
(.reject ⟨423, of_decide_eq_true rfl⟩))))
(.reject ⟨538, of_decide_eq_true rfl⟩))
(.reject ⟨495, of_decide_eq_true rfl⟩)))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨2, of_decide_eq_true rfl⟩)
(.accept ⟨6, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨10, of_decide_eq_true rfl⟩)
(.accept ⟨14, of_decide_eq_true rfl⟩))))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨98, of_decide_eq_true rfl⟩)
(.accept ⟨102, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨171, of_decide_eq_true rfl⟩)
(.accept ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨106, of_decide_eq_true rfl⟩)
(.accept ⟨110, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨179, of_decide_eq_true rfl⟩)
(.accept ⟨183, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨538, of_decide_eq_true rfl⟩))
(.reject ⟨495, of_decide_eq_true rfl⟩))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨759, of_decide_eq_true rfl⟩))
(.reject ⟨118, of_decide_eq_true rfl⟩))
(.split ⟨102, of_decide_eq_true rfl⟩
(.reject ⟨553, of_decide_eq_true rfl⟩)
(.split ⟨112, of_decide_eq_true rfl⟩
(.reject ⟨554, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨243, of_decide_eq_true rfl⟩)
(.accept ⟨245, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨287, of_decide_eq_true rfl⟩)
(.accept ⟨291, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨244, of_decide_eq_true rfl⟩)
(.accept ⟨246, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨288, of_decide_eq_true rfl⟩)
(.accept ⟨292, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨247, of_decide_eq_true rfl⟩)
(.accept ⟨249, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨293, of_decide_eq_true rfl⟩)
(.accept ⟨295, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨248, of_decide_eq_true rfl⟩)
(.accept ⟨250, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨294, of_decide_eq_true rfl⟩)
(.accept ⟨296, of_decide_eq_true rfl⟩))))))
(.reject ⟨13, of_decide_eq_true rfl⟩))
(.reject ⟨518, of_decide_eq_true rfl⟩))
(.reject ⟨302, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨759, of_decide_eq_true rfl⟩)
(.split ⟨34, of_decide_eq_true rfl⟩
(.reject ⟨760, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨289, of_decide_eq_true rfl⟩)
(.accept ⟨290, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨453, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨561, of_decide_eq_true rfl⟩))
(.reject ⟨555, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.reject ⟨526, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨495, of_decide_eq_true rfl⟩)
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨315, of_decide_eq_true rfl⟩)
(.accept ⟨323, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨371, of_decide_eq_true rfl⟩)
(.accept ⟨379, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨327, of_decide_eq_true rfl⟩)
(.accept ⟨331, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨383, of_decide_eq_true rfl⟩)
(.accept ⟨387, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨316, of_decide_eq_true rfl⟩)
(.accept ⟨324, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨372, of_decide_eq_true rfl⟩)
(.accept ⟨380, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨328, of_decide_eq_true rfl⟩)
(.accept ⟨332, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨384, of_decide_eq_true rfl⟩)
(.accept ⟨388, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨537, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨427, of_decide_eq_true rfl⟩)
(.accept ⟨433, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨436, of_decide_eq_true rfl⟩)
(.accept ⟨441, of_decide_eq_true rfl⟩))))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨317, of_decide_eq_true rfl⟩)
(.accept ⟨325, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨373, of_decide_eq_true rfl⟩)
(.accept ⟨381, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨329, of_decide_eq_true rfl⟩)
(.accept ⟨333, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨385, of_decide_eq_true rfl⟩)
(.accept ⟨389, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨428, of_decide_eq_true rfl⟩)
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨434, of_decide_eq_true rfl⟩)
(.accept ⟨437, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.accept ⟨442, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))))
(.reject ⟨191, of_decide_eq_true rfl⟩))))
(.reject ⟨13, of_decide_eq_true rfl⟩))
(.reject ⟨518, of_decide_eq_true rfl⟩))
(.reject ⟨302, of_decide_eq_true rfl⟩))
(.reject ⟨169, of_decide_eq_true rfl⟩))
(.split ⟨34, of_decide_eq_true rfl⟩
(.reject ⟨760, of_decide_eq_true rfl⟩)
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨319, of_decide_eq_true rfl⟩)
(.accept ⟨375, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨320, of_decide_eq_true rfl⟩)
(.accept ⟨376, of_decide_eq_true rfl⟩))))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨537, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨430, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨453, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨321, of_decide_eq_true rfl⟩)
(.accept ⟨377, of_decide_eq_true rfl⟩))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.accept ⟨431, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨4, of_decide_eq_true rfl⟩
(.reject ⟨451, of_decide_eq_true rfl⟩)
(.split ⟨9, of_decide_eq_true rfl⟩
(.reject ⟨9, of_decide_eq_true rfl⟩)
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨10, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.reject ⟨11, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨12, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.reject ⟨13, of_decide_eq_true rfl⟩)
(.split ⟨13, of_decide_eq_true rfl⟩
(.reject ⟨32, of_decide_eq_true rfl⟩)
(.split ⟨20, of_decide_eq_true rfl⟩
(.reject ⟨33, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨30, of_decide_eq_true rfl⟩
(.reject ⟨442, of_decide_eq_true rfl⟩)
(.split ⟨143, of_decide_eq_true rfl⟩
(.reject ⟨443, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.reject ⟨454, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨564, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨88, of_decide_eq_true rfl⟩
(.reject ⟨567, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨439, of_decide_eq_true rfl⟩)
(.accept ⟨444, of_decide_eq_true rfl⟩))))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))))))))))))))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))))
(.reject ⟨191, of_decide_eq_true rfl⟩)))))))))))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨659, of_decide_eq_true rfl⟩))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
private theorem checked44 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639620403353115670486259265162973143894048 cert44 = true := by
  decide +kernel
/-- The coverage subtree at node 48; `checked48` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert48 : Certificate 149 1467 991 := (.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨16, of_decide_eq_true rfl⟩)
(.accept ⟨24, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨17, of_decide_eq_true rfl⟩)
(.accept ⟨25, of_decide_eq_true rfl⟩)))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨112, of_decide_eq_true rfl⟩)
(.accept ⟨116, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨185, of_decide_eq_true rfl⟩)
(.accept ⟨189, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨113, of_decide_eq_true rfl⟩)
(.accept ⟨117, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨186, of_decide_eq_true rfl⟩)
(.accept ⟨190, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨423, of_decide_eq_true rfl⟩))))
(.reject ⟨538, of_decide_eq_true rfl⟩))
(.reject ⟨495, of_decide_eq_true rfl⟩)))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨18, of_decide_eq_true rfl⟩)
(.accept ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨114, of_decide_eq_true rfl⟩)
(.accept ⟨118, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨187, of_decide_eq_true rfl⟩)
(.accept ⟨191, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨538, of_decide_eq_true rfl⟩))
(.reject ⟨495, of_decide_eq_true rfl⟩))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨32, of_decide_eq_true rfl⟩)
(.accept ⟨40, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨64, of_decide_eq_true rfl⟩)
(.accept ⟨72, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨48, of_decide_eq_true rfl⟩)
(.accept ⟨56, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨80, of_decide_eq_true rfl⟩)
(.accept ⟨88, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨33, of_decide_eq_true rfl⟩)
(.accept ⟨41, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨65, of_decide_eq_true rfl⟩)
(.accept ⟨73, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨49, of_decide_eq_true rfl⟩)
(.accept ⟨57, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨81, of_decide_eq_true rfl⟩)
(.accept ⟨89, of_decide_eq_true rfl⟩))))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨34, of_decide_eq_true rfl⟩)
(.accept ⟨42, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨66, of_decide_eq_true rfl⟩)
(.accept ⟨74, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨50, of_decide_eq_true rfl⟩)
(.accept ⟨58, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨82, of_decide_eq_true rfl⟩)
(.accept ⟨90, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨120, of_decide_eq_true rfl⟩)
(.accept ⟨127, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨141, of_decide_eq_true rfl⟩)
(.accept ⟨148, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨193, of_decide_eq_true rfl⟩)
(.accept ⟨200, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨215, of_decide_eq_true rfl⟩)
(.accept ⟨222, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨134, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨155, of_decide_eq_true rfl⟩)
(.accept ⟨162, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨207, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨229, of_decide_eq_true rfl⟩)
(.accept ⟨236, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨121, of_decide_eq_true rfl⟩)
(.accept ⟨128, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨142, of_decide_eq_true rfl⟩)
(.accept ⟨149, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨194, of_decide_eq_true rfl⟩)
(.accept ⟨201, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨216, of_decide_eq_true rfl⟩)
(.accept ⟨223, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨135, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨156, of_decide_eq_true rfl⟩)
(.accept ⟨163, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨208, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨230, of_decide_eq_true rfl⟩)
(.accept ⟨237, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨423, of_decide_eq_true rfl⟩))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨122, of_decide_eq_true rfl⟩)
(.accept ⟨129, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨143, of_decide_eq_true rfl⟩)
(.accept ⟨150, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨195, of_decide_eq_true rfl⟩)
(.accept ⟨202, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨217, of_decide_eq_true rfl⟩)
(.accept ⟨224, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨136, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨157, of_decide_eq_true rfl⟩)
(.accept ⟨164, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨209, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨231, of_decide_eq_true rfl⟩)
(.accept ⟨238, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))))
(.reject ⟨191, of_decide_eq_true rfl⟩))))
(.reject ⟨538, of_decide_eq_true rfl⟩))
(.reject ⟨495, of_decide_eq_true rfl⟩))))
(.reject ⟨743, of_decide_eq_true rfl⟩))
(.reject ⟨13, of_decide_eq_true rfl⟩))
(.reject ⟨511, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨20, of_decide_eq_true rfl⟩)
(.accept ⟨28, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨21, of_decide_eq_true rfl⟩)
(.accept ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨22, of_decide_eq_true rfl⟩)
(.accept ⟨30, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩)))
(.reject ⟨198, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨36, of_decide_eq_true rfl⟩)
(.accept ⟨44, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨68, of_decide_eq_true rfl⟩)
(.accept ⟨76, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨37, of_decide_eq_true rfl⟩)
(.accept ⟨45, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨69, of_decide_eq_true rfl⟩)
(.accept ⟨77, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨52, of_decide_eq_true rfl⟩)
(.accept ⟨60, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨84, of_decide_eq_true rfl⟩)
(.accept ⟨92, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨53, of_decide_eq_true rfl⟩)
(.accept ⟨61, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨85, of_decide_eq_true rfl⟩)
(.accept ⟨93, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩))))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨38, of_decide_eq_true rfl⟩)
(.accept ⟨46, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨70, of_decide_eq_true rfl⟩)
(.accept ⟨78, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨54, of_decide_eq_true rfl⟩)
(.accept ⟨62, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨86, of_decide_eq_true rfl⟩)
(.accept ⟨94, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩)))
(.reject ⟨198, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩))))
(.reject ⟨741, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨81, of_decide_eq_true rfl⟩
(.reject ⟨494, of_decide_eq_true rfl⟩)
(.split ⟨35, of_decide_eq_true rfl⟩
(.reject ⟨420, of_decide_eq_true rfl⟩)
(.split ⟨18, of_decide_eq_true rfl⟩
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨496, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨67, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.reject ⟨742, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨124, of_decide_eq_true rfl⟩)
(.accept ⟨131, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨145, of_decide_eq_true rfl⟩)
(.accept ⟨152, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨197, of_decide_eq_true rfl⟩)
(.accept ⟨204, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨219, of_decide_eq_true rfl⟩)
(.accept ⟨226, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨381, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.reject ⟨737, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨125, of_decide_eq_true rfl⟩)
(.accept ⟨132, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨146, of_decide_eq_true rfl⟩)
(.accept ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨198, of_decide_eq_true rfl⟩)
(.accept ⟨205, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨220, of_decide_eq_true rfl⟩)
(.accept ⟨227, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨381, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨197, of_decide_eq_true rfl⟩))
(.reject ⟨191, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩)))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨177, of_decide_eq_true rfl⟩))
(.reject ⟨422, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨359, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨138, of_decide_eq_true rfl⟩)
(.accept ⟨211, of_decide_eq_true rfl⟩))
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨159, of_decide_eq_true rfl⟩)
(.accept ⟨166, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨233, of_decide_eq_true rfl⟩)
(.accept ⟨240, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.reject ⟨737, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨139, of_decide_eq_true rfl⟩)
(.accept ⟨212, of_decide_eq_true rfl⟩))
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨160, of_decide_eq_true rfl⟩)
(.accept ⟨167, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨234, of_decide_eq_true rfl⟩)
(.accept ⟨241, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨197, of_decide_eq_true rfl⟩))
(.reject ⟨191, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩)))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨177, of_decide_eq_true rfl⟩))
(.reject ⟨422, of_decide_eq_true rfl⟩)))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.reject ⟨525, of_decide_eq_true rfl⟩))
(.reject ⟨745, of_decide_eq_true rfl⟩)))
(.reject ⟨739, of_decide_eq_true rfl⟩))
(.reject ⟨538, of_decide_eq_true rfl⟩)))
(.reject ⟨495, of_decide_eq_true rfl⟩))
(.reject ⟨64, of_decide_eq_true rfl⟩))))))))
(.reject ⟨118, of_decide_eq_true rfl⟩))
private theorem checked48 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676277747712 92842601197556737875043739037733683015452704 cert48 = true := by
  decide +kernel
/-- The coverage subtree at node 49; `checked49` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert49 : Certificate 149 1467 991 := (.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨102, of_decide_eq_true rfl⟩
(.reject ⟨553, of_decide_eq_true rfl⟩)
(.split ⟨112, of_decide_eq_true rfl⟩
(.reject ⟨554, of_decide_eq_true rfl⟩)
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨251, of_decide_eq_true rfl⟩)
(.accept ⟨255, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨297, of_decide_eq_true rfl⟩)
(.accept ⟨299, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨252, of_decide_eq_true rfl⟩)
(.accept ⟨256, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨298, of_decide_eq_true rfl⟩)
(.accept ⟨300, of_decide_eq_true rfl⟩))))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨253, of_decide_eq_true rfl⟩)
(.accept ⟨257, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨254, of_decide_eq_true rfl⟩)
(.accept ⟨258, of_decide_eq_true rfl⟩)))))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.reject ⟨657, of_decide_eq_true rfl⟩)))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨259, of_decide_eq_true rfl⟩)
(.accept ⟨263, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨271, of_decide_eq_true rfl⟩)
(.accept ⟨275, of_decide_eq_true rfl⟩)))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨301, of_decide_eq_true rfl⟩)
(.accept ⟨303, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨307, of_decide_eq_true rfl⟩)
(.accept ⟨309, of_decide_eq_true rfl⟩))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨260, of_decide_eq_true rfl⟩)
(.accept ⟨264, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨272, of_decide_eq_true rfl⟩)
(.accept ⟨276, of_decide_eq_true rfl⟩)))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨302, of_decide_eq_true rfl⟩)
(.accept ⟨304, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨308, of_decide_eq_true rfl⟩)
(.accept ⟨310, of_decide_eq_true rfl⟩)))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨267, of_decide_eq_true rfl⟩)
(.reject ⟨559, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨279, of_decide_eq_true rfl⟩)
(.accept ⟨283, of_decide_eq_true rfl⟩)))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨305, of_decide_eq_true rfl⟩)
(.reject ⟨559, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨311, of_decide_eq_true rfl⟩)
(.accept ⟨313, of_decide_eq_true rfl⟩))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨268, of_decide_eq_true rfl⟩)
(.reject ⟨559, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨280, of_decide_eq_true rfl⟩)
(.accept ⟨284, of_decide_eq_true rfl⟩)))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨306, of_decide_eq_true rfl⟩)
(.reject ⟨559, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨312, of_decide_eq_true rfl⟩)
(.accept ⟨314, of_decide_eq_true rfl⟩)))))))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨261, of_decide_eq_true rfl⟩)
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨265, of_decide_eq_true rfl⟩)
(.accept ⟨269, of_decide_eq_true rfl⟩)))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨273, of_decide_eq_true rfl⟩)
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨277, of_decide_eq_true rfl⟩)
(.accept ⟨281, of_decide_eq_true rfl⟩)))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨262, of_decide_eq_true rfl⟩)
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨266, of_decide_eq_true rfl⟩)
(.accept ⟨270, of_decide_eq_true rfl⟩)))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨274, of_decide_eq_true rfl⟩)
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨278, of_decide_eq_true rfl⟩)
(.accept ⟨282, of_decide_eq_true rfl⟩)))
(.reject ⟨29, of_decide_eq_true rfl⟩))))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨559, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨285, of_decide_eq_true rfl⟩)
(.accept ⟨286, of_decide_eq_true rfl⟩))))
(.reject ⟨440, of_decide_eq_true rfl⟩))))))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨55, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.reject ⟨657, of_decide_eq_true rfl⟩))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨561, of_decide_eq_true rfl⟩))
(.reject ⟨555, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.reject ⟨526, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨495, of_decide_eq_true rfl⟩)
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨335, of_decide_eq_true rfl⟩)
(.accept ⟨339, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨391, of_decide_eq_true rfl⟩)
(.accept ⟨395, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨336, of_decide_eq_true rfl⟩)
(.accept ⟨340, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨392, of_decide_eq_true rfl⟩)
(.accept ⟨396, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨537, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨446, of_decide_eq_true rfl⟩)
(.accept ⟨449, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨343, of_decide_eq_true rfl⟩)
(.accept ⟨355, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨347, of_decide_eq_true rfl⟩)
(.accept ⟨351, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨359, of_decide_eq_true rfl⟩)
(.accept ⟨363, of_decide_eq_true rfl⟩))))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨399, of_decide_eq_true rfl⟩)
(.accept ⟨411, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨403, of_decide_eq_true rfl⟩)
(.accept ⟨407, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨415, of_decide_eq_true rfl⟩)
(.accept ⟨419, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨344, of_decide_eq_true rfl⟩)
(.accept ⟨356, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨348, of_decide_eq_true rfl⟩)
(.accept ⟨352, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨360, of_decide_eq_true rfl⟩)
(.accept ⟨364, of_decide_eq_true rfl⟩))))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨400, of_decide_eq_true rfl⟩)
(.accept ⟨412, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨404, of_decide_eq_true rfl⟩)
(.accept ⟨408, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨416, of_decide_eq_true rfl⟩)
(.accept ⟨420, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨489, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨367, of_decide_eq_true rfl⟩)
(.accept ⟨423, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨368, of_decide_eq_true rfl⟩)
(.accept ⟨424, of_decide_eq_true rfl⟩))))))))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨537, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨452, of_decide_eq_true rfl⟩)
(.accept ⟨464, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨458, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨467, of_decide_eq_true rfl⟩)
(.accept ⟨470, of_decide_eq_true rfl⟩))))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨489, of_decide_eq_true rfl⟩)
(.accept ⟨473, of_decide_eq_true rfl⟩)))))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨337, of_decide_eq_true rfl⟩)
(.accept ⟨341, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨393, of_decide_eq_true rfl⟩)
(.accept ⟨397, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨447, of_decide_eq_true rfl⟩)
(.accept ⟨450, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨345, of_decide_eq_true rfl⟩)
(.accept ⟨357, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨349, of_decide_eq_true rfl⟩)
(.accept ⟨353, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨361, of_decide_eq_true rfl⟩)
(.accept ⟨365, of_decide_eq_true rfl⟩))))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨401, of_decide_eq_true rfl⟩)
(.accept ⟨413, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨405, of_decide_eq_true rfl⟩)
(.accept ⟨409, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨417, of_decide_eq_true rfl⟩)
(.accept ⟨421, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨489, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨369, of_decide_eq_true rfl⟩)
(.accept ⟨425, of_decide_eq_true rfl⟩))))))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨453, of_decide_eq_true rfl⟩)
(.accept ⟨465, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨456, of_decide_eq_true rfl⟩)
(.accept ⟨459, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨468, of_decide_eq_true rfl⟩)
(.accept ⟨471, of_decide_eq_true rfl⟩))))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨489, of_decide_eq_true rfl⟩)
(.accept ⟨474, of_decide_eq_true rfl⟩)))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))))
(.reject ⟨191, of_decide_eq_true rfl⟩))))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨496, of_decide_eq_true rfl⟩))
(.reject ⟨169, of_decide_eq_true rfl⟩))))
(.reject ⟨746, of_decide_eq_true rfl⟩))))
(.reject ⟨13, of_decide_eq_true rfl⟩))
(.reject ⟨518, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨389, of_decide_eq_true rfl⟩))
private theorem checked49 : Certificate.checkMask projection candidates clauses 535217884764816085035271845225256465282891776 92842601197475608236629132356037894010308640 cert49 = true := by
  decide +kernel
/-- The coverage subtree at node 47; `checked47` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert47 : Certificate 149 1467 991 := .split ⟨106, of_decide_eq_true rfl⟩ cert48 cert49
private theorem checked47 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676277747712 92842601197475608236629132356037894010308640 cert47 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676277747712 92842601197475608236629132356037894010308640 535217884764816085035271845225256465282891776 92842601197556737875043739037733683015452704 ⟨106, of_decide_eq_true rfl⟩ cert48 cert49 (by decide +kernel) checked48 checked49
/-- The coverage subtree at node 50; `checked50` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert50 : Certificate 149 1467 991 := (.reject ⟨146, of_decide_eq_true rfl⟩)
private theorem checked50 : Certificate.checkMask projection candidates clauses 624420865558857447963000111634154122301669376 3639620403353115670486259265444447986386976 cert50 = true := by
  decide +kernel
/-- The coverage subtree at node 46; `checked46` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert46 : Certificate 149 1467 991 := .split ⟨146, of_decide_eq_true rfl⟩ cert47 cert50
private theorem checked46 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676277747712 3639620403353115670486259265444447986386976 cert46 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676277747712 3639620403353115670486259265444447986386976 624420865558857447963000111634154122301669376 92842601197475608236629132356037894010308640 ⟨146, of_decide_eq_true rfl⟩ cert47 cert50 (by decide +kernel) checked47 checked50
/-- The coverage subtree at node 51; `checked51` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert51 : Certificate 149 1467 991 := (.reject ⟨128, of_decide_eq_true rfl⟩)
private theorem checked51 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543842151254458368 3639620403353115670486259265162973009676320 cert51 = true := by
  decide +kernel
/-- The coverage subtree at node 45; `checked45` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert45 : Certificate 149 1467 991 := .split ⟨48, of_decide_eq_true rfl⟩ cert46 cert51
private theorem checked45 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676277747712 3639620403353115670486259265162973009676320 cert45 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676277747712 3639620403353115670486259265162973009676320 535217884764734955396857238543842151254458368 3639620403353115670486259265444447986386976 ⟨48, of_decide_eq_true rfl⟩ cert46 cert51 (by decide +kernel) checked46 checked51
/-- The coverage subtree at node 43; `checked43` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert43 : Certificate 149 1467 991 := .split ⟨27, of_decide_eq_true rfl⟩ cert44 cert45
private theorem checked43 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639620403353115670486259265162973009676320 cert43 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639620403353115670486259265162973009676320 535217884764734955396857238543560676277747712 3639620403353115670486259265162973143894048 ⟨27, of_decide_eq_true rfl⟩ cert44 cert45 (by decide +kernel) checked44 checked45
/-- The coverage subtree at node 52; `checked52` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert52 : Certificate 149 1467 991 := (.reject ⟨696, of_decide_eq_true rfl⟩)
private theorem checked52 : Certificate.checkMask projection candidates clauses 535218054905918415866088970230864392027635712 3639450262169655201254527577859257125570592 cert52 = true := by
  decide +kernel
/-- The coverage subtree at node 42; `checked42` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert42 : Certificate 149 1467 991 := .split ⟨127, of_decide_eq_true rfl⟩ cert43 cert52
private theorem checked42 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639450262169655201254527577859257125570592 cert42 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639450262169655201254527577859257125570592 535218054905918415866088970230864392027635712 3639620403353115670486259265162973009676320 ⟨127, of_decide_eq_true rfl⟩ cert43 cert52 (by decide +kernel) checked43 checked52
/-- The coverage subtree at node 53; `checked53` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert53 : Certificate 149 1467 991 := (.reject ⟨650, of_decide_eq_true rfl⟩)
private theorem checked53 : Certificate.checkMask projection candidates clauses 535217887423190946966688984351174796704219136 3639447603713663631422781770245136564881440 cert53 = true := by
  decide +kernel
/-- The coverage subtree at node 41; `checked41` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert41 : Certificate 149 1467 991 := .split ⟨121, of_decide_eq_true rfl⟩ cert42 cert53
private theorem checked41 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639447603713663631422781770245136564881440 cert41 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639447603713663631422781770245136564881440 535217887423190946966688984351174796704219136 3639450262169655201254527577859257125570592 ⟨121, of_decide_eq_true rfl⟩ cert42 cert53 (by decide +kernel) checked42 checked53
/-- The coverage subtree at node 54; `checked54` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert54 : Certificate 149 1467 991 := (.reject ⟨307, of_decide_eq_true rfl⟩)
private theorem checked54 : Certificate.checkMask projection candidates clauses 535217884764734955396857238548064275770900480 3639447603713663631422781765741536937510944 cert54 = true := by
  decide +kernel
/-- The coverage subtree at node 40; `checked40` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert40 : Certificate 149 1467 991 := .split ⟨52, of_decide_eq_true rfl⟩ cert41 cert54
private theorem checked40 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639447603713663631422781765741536937510944 cert40 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639447603713663631422781765741536937510944 535217884764734955396857238548064275770900480 3639447603713663631422781770245136564881440 ⟨52, of_decide_eq_true rfl⟩ cert41 cert54 (by decide +kernel) checked41 checked54
/-- The coverage subtree at node 55; `checked55` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert55 : Certificate 149 1467 991 := (.reject ⟨21, of_decide_eq_true rfl⟩)
private theorem checked55 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143530016 3639447603713663631422781765741536937510912 cert55 = true := by
  decide +kernel
/-- The coverage subtree at node 39; `checked39` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert39 : Certificate 149 1467 991 := .split ⟨5, of_decide_eq_true rfl⟩ cert40 cert55
private theorem checked39 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639447603713663631422781765741536937510912 cert39 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639447603713663631422781765741536937510912 535217884764734955396857238543560676143530016 3639447603713663631422781765741536937510944 ⟨5, of_decide_eq_true rfl⟩ cert40 cert55 (by decide +kernel) checked40 checked55
/-- The coverage subtree at node 56; `checked56` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert56 : Certificate 149 1467 991 := (.reject ⟨576, of_decide_eq_true rfl⟩)
private theorem checked56 : Certificate.checkMask projection candidates clauses 535217884765059473950515665270343832164106240 3639447603389145077764355038958380916934656 cert56 = true := by
  decide +kernel
/-- The coverage subtree at node 38; `checked38` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert38 : Certificate 149 1467 991 := .split ⟨108, of_decide_eq_true rfl⟩ cert39 cert56
private theorem checked38 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639447603389145077764355038958380916934656 cert38 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639447603389145077764355038958380916934656 535217884765059473950515665270343832164106240 3639447603713663631422781765741536937510912 ⟨108, of_decide_eq_true rfl⟩ cert39 cert56 (by decide +kernel) checked39 checked56
/-- The coverage subtree at node 57; `checked57` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert57 : Certificate 149 1467 991 := (.reject ⟨571, of_decide_eq_true rfl⟩)
private theorem checked57 : Certificate.checkMask projection candidates clauses 535217884764897214673686451906952254153818112 3639447603226885800935141675566802906646528 cert57 = true := by
  decide +kernel
/-- The coverage subtree at node 37; `checked37` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert37 : Certificate 149 1467 991 := .split ⟨107, of_decide_eq_true rfl⟩ cert38 cert57
private theorem checked37 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639447603226885800935141675566802906646528 cert37 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639447603226885800935141675566802906646528 535217884764897214673686451906952254153818112 3639447603389145077764355038958380916934656 ⟨107, of_decide_eq_true rfl⟩ cert38 cert57 (by decide +kernel) checked38 checked57
/-- The coverage subtree at node 58; `checked58` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert58 : Certificate 149 1467 991 := (.reject ⟨266, of_decide_eq_true rfl⟩)
private theorem checked58 : Certificate.checkMask projection candidates clauses 535217884764734955396857828839371034849181696 3639447603226885800934551379756444200994816 cert58 = true := by
  decide +kernel
/-- The coverage subtree at node 36; `checked36` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert36 : Certificate 149 1467 991 := .split ⟨69, of_decide_eq_true rfl⟩ cert37 cert58
private theorem checked36 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639447603226885800934551379756444200994816 cert36 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639447603226885800934551379756444200994816 535217884764734955396857828839371034849181696 3639447603226885800935141675566802906646528 ⟨69, of_decide_eq_true rfl⟩ cert37 cert58 (by decide +kernel) checked37 checked58
/-- The coverage subtree at node 59; `checked59` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert59 : Certificate 149 1467 991 := (.reject ⟨235, of_decide_eq_true rfl⟩)
private theorem checked59 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543569472236552192 3639447603226885800934551379747648107972608 cert59 = true := by
  decide +kernel
/-- The coverage subtree at node 35; `checked35` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert35 : Certificate 149 1467 991 := .split ⟨43, of_decide_eq_true rfl⟩ cert36 cert59
private theorem checked35 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639447603226885800934551379747648107972608 cert35 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639447603226885800934551379747648107972608 535217884764734955396857238543569472236552192 3639447603226885800934551379756444200994816 ⟨43, of_decide_eq_true rfl⟩ cert36 cert59 (by decide +kernel) checked36 checked59
/-- The coverage subtree at node 60; `checked60` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert60 : Certificate 149 1467 991 := (.reject ⟨43, of_decide_eq_true rfl⟩)
private theorem checked60 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143532032 3639447603226885800934551379747648107970560 cert60 = true := by
  decide +kernel
/-- The coverage subtree at node 34; `checked34` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert34 : Certificate 149 1467 991 := .split ⟨11, of_decide_eq_true rfl⟩ cert35 cert60
private theorem checked34 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639447603226885800934551379747648107970560 cert34 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639447603226885800934551379747648107970560 535217884764734955396857238543560676143532032 3639447603226885800934551379747648107972608 ⟨11, of_decide_eq_true rfl⟩ cert35 cert60 (by decide +kernel) checked35 checked60
/-- The coverage subtree at node 73; `checked73` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert73 : Certificate 149 1467 991 := (.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨477, of_decide_eq_true rfl⟩)
(.accept ⟨485, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨478, of_decide_eq_true rfl⟩)
(.accept ⟨486, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨493, of_decide_eq_true rfl⟩)
(.accept ⟨501, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨494, of_decide_eq_true rfl⟩)
(.accept ⟨502, of_decide_eq_true rfl⟩)))))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨625, of_decide_eq_true rfl⟩)
(.accept ⟨633, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨726, of_decide_eq_true rfl⟩)
(.accept ⟨734, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨641, of_decide_eq_true rfl⟩)
(.accept ⟨649, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨738, of_decide_eq_true rfl⟩)
(.accept ⟨746, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨626, of_decide_eq_true rfl⟩)
(.accept ⟨634, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨727, of_decide_eq_true rfl⟩)
(.accept ⟨735, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨642, of_decide_eq_true rfl⟩)
(.accept ⟨650, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨739, of_decide_eq_true rfl⟩)
(.accept ⟨747, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨177, of_decide_eq_true rfl⟩))
(.reject ⟨423, of_decide_eq_true rfl⟩)))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨479, of_decide_eq_true rfl⟩)
(.accept ⟨487, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨495, of_decide_eq_true rfl⟩)
(.accept ⟨503, of_decide_eq_true rfl⟩))))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨627, of_decide_eq_true rfl⟩)
(.accept ⟨635, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨728, of_decide_eq_true rfl⟩)
(.accept ⟨736, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨643, of_decide_eq_true rfl⟩)
(.accept ⟨651, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨740, of_decide_eq_true rfl⟩)
(.accept ⟨748, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨659, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨37, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
private theorem checked73 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 92842093432305793188051513156251183503904808 cert73 = true := by
  decide +kernel
/-- The coverage subtree at node 74; `checked74` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert74 : Certificate 149 1467 991 := (.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨505, of_decide_eq_true rfl⟩)
(.accept ⟨531, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨506, of_decide_eq_true rfl⟩)
(.accept ⟨532, of_decide_eq_true rfl⟩)))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨653, of_decide_eq_true rfl⟩)
(.accept ⟨662, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨750, of_decide_eq_true rfl⟩)
(.accept ⟨757, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨654, of_decide_eq_true rfl⟩)
(.accept ⟨663, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨751, of_decide_eq_true rfl⟩)
(.accept ⟨758, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨423, of_decide_eq_true rfl⟩)))))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨543, of_decide_eq_true rfl⟩)
(.accept ⟨555, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨593, of_decide_eq_true rfl⟩)
(.accept ⟨601, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨567, of_decide_eq_true rfl⟩)
(.accept ⟨585, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨609, of_decide_eq_true rfl⟩)
(.accept ⟨617, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨544, of_decide_eq_true rfl⟩)
(.accept ⟨556, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨594, of_decide_eq_true rfl⟩)
(.accept ⟨602, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨568, of_decide_eq_true rfl⟩)
(.accept ⟨586, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨610, of_decide_eq_true rfl⟩)
(.accept ⟨618, of_decide_eq_true rfl⟩))))))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨666, of_decide_eq_true rfl⟩)
(.accept ⟨678, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨698, of_decide_eq_true rfl⟩)
(.accept ⟨705, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨761, of_decide_eq_true rfl⟩)
(.accept ⟨773, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨792, of_decide_eq_true rfl⟩)
(.accept ⟨799, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨688, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨712, of_decide_eq_true rfl⟩)
(.accept ⟨719, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨780, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨806, of_decide_eq_true rfl⟩)
(.accept ⟨813, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨667, of_decide_eq_true rfl⟩)
(.accept ⟨679, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨699, of_decide_eq_true rfl⟩)
(.accept ⟨706, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨762, of_decide_eq_true rfl⟩)
(.accept ⟨774, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨793, of_decide_eq_true rfl⟩)
(.accept ⟨800, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨689, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨713, of_decide_eq_true rfl⟩)
(.accept ⟨720, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨781, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨807, of_decide_eq_true rfl⟩)
(.accept ⟨814, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨423, of_decide_eq_true rfl⟩))))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨507, of_decide_eq_true rfl⟩)
(.accept ⟨533, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨655, of_decide_eq_true rfl⟩)
(.accept ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨752, of_decide_eq_true rfl⟩)
(.accept ⟨759, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨545, of_decide_eq_true rfl⟩)
(.accept ⟨557, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨595, of_decide_eq_true rfl⟩)
(.accept ⟨603, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨569, of_decide_eq_true rfl⟩)
(.accept ⟨587, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨611, of_decide_eq_true rfl⟩)
(.accept ⟨619, of_decide_eq_true rfl⟩)))))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨668, of_decide_eq_true rfl⟩)
(.accept ⟨680, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨700, of_decide_eq_true rfl⟩)
(.accept ⟨707, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨763, of_decide_eq_true rfl⟩)
(.accept ⟨775, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨794, of_decide_eq_true rfl⟩)
(.accept ⟨801, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨690, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨714, of_decide_eq_true rfl⟩)
(.accept ⟨721, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨782, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨808, of_decide_eq_true rfl⟩)
(.accept ⟨815, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩))))))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨743, of_decide_eq_true rfl⟩))
(.reject ⟨13, of_decide_eq_true rfl⟩))
(.reject ⟨511, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨512, of_decide_eq_true rfl⟩)
(.accept ⟨535, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨513, of_decide_eq_true rfl⟩)
(.accept ⟨536, of_decide_eq_true rfl⟩)))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨514, of_decide_eq_true rfl⟩)
(.accept ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩)))
(.reject ⟨198, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨547, of_decide_eq_true rfl⟩)
(.accept ⟨559, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨597, of_decide_eq_true rfl⟩)
(.accept ⟨605, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨548, of_decide_eq_true rfl⟩)
(.accept ⟨560, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨598, of_decide_eq_true rfl⟩)
(.accept ⟨606, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨571, of_decide_eq_true rfl⟩)
(.accept ⟨589, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨613, of_decide_eq_true rfl⟩)
(.accept ⟨621, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨572, of_decide_eq_true rfl⟩)
(.accept ⟨590, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨614, of_decide_eq_true rfl⟩)
(.accept ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩))))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨549, of_decide_eq_true rfl⟩)
(.accept ⟨561, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨599, of_decide_eq_true rfl⟩)
(.accept ⟨607, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨573, of_decide_eq_true rfl⟩)
(.accept ⟨591, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨615, of_decide_eq_true rfl⟩)
(.accept ⟨623, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩)))
(.reject ⟨198, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩))))
(.reject ⟨741, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨81, of_decide_eq_true rfl⟩
(.reject ⟨494, of_decide_eq_true rfl⟩)
(.split ⟨35, of_decide_eq_true rfl⟩
(.reject ⟨420, of_decide_eq_true rfl⟩)
(.split ⟨18, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨496, of_decide_eq_true rfl⟩)
(.split ⟨67, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.reject ⟨742, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨670, of_decide_eq_true rfl⟩)
(.accept ⟨682, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨702, of_decide_eq_true rfl⟩)
(.accept ⟨709, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨765, of_decide_eq_true rfl⟩)
(.accept ⟨777, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨796, of_decide_eq_true rfl⟩)
(.accept ⟨803, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨381, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.reject ⟨737, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨671, of_decide_eq_true rfl⟩)
(.accept ⟨683, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨703, of_decide_eq_true rfl⟩)
(.accept ⟨710, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨766, of_decide_eq_true rfl⟩)
(.accept ⟨778, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨797, of_decide_eq_true rfl⟩)
(.accept ⟨804, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨381, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨197, of_decide_eq_true rfl⟩))
(.reject ⟨191, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩)))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨177, of_decide_eq_true rfl⟩))
(.reject ⟨422, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨359, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨692, of_decide_eq_true rfl⟩)
(.accept ⟨784, of_decide_eq_true rfl⟩))
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨716, of_decide_eq_true rfl⟩)
(.accept ⟨723, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨810, of_decide_eq_true rfl⟩)
(.accept ⟨817, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.reject ⟨737, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨693, of_decide_eq_true rfl⟩)
(.accept ⟨785, of_decide_eq_true rfl⟩))
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨717, of_decide_eq_true rfl⟩)
(.accept ⟨724, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨811, of_decide_eq_true rfl⟩)
(.accept ⟨818, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨197, of_decide_eq_true rfl⟩))
(.reject ⟨191, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩)))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨177, of_decide_eq_true rfl⟩))
(.reject ⟨422, of_decide_eq_true rfl⟩)))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.reject ⟨525, of_decide_eq_true rfl⟩))
(.reject ⟨745, of_decide_eq_true rfl⟩)))
(.reject ⟨739, of_decide_eq_true rfl⟩)))
(.reject ⟨64, of_decide_eq_true rfl⟩))))))))
(.reject ⟨501, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨266, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨520, of_decide_eq_true rfl⟩)
(.accept ⟨521, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨659, of_decide_eq_true rfl⟩)
(.accept ⟨754, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨660, of_decide_eq_true rfl⟩)
(.accept ⟨755, of_decide_eq_true rfl⟩))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨423, of_decide_eq_true rfl⟩)))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨522, of_decide_eq_true rfl⟩)
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨661, of_decide_eq_true rfl⟩)
(.accept ⟨756, of_decide_eq_true rfl⟩))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨511, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.reject ⟨44, of_decide_eq_true rfl⟩))
(.reject ⟨39, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨524, of_decide_eq_true rfl⟩)
(.accept ⟨525, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨526, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.reject ⟨268, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.split ⟨78, of_decide_eq_true rfl⟩
(.reject ⟨534, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨382, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.reject ⟨383, of_decide_eq_true rfl⟩)
(.split ⟨112, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨510, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨268, of_decide_eq_true rfl⟩)
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨579, of_decide_eq_true rfl⟩)
(.accept ⟨580, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨82, of_decide_eq_true rfl⟩
(.reject ⟨522, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.reject ⟨198, of_decide_eq_true rfl⟩))
(.reject ⟨421, of_decide_eq_true rfl⟩))))))
(.reject ⟨388, of_decide_eq_true rfl⟩))
(.reject ⟨302, of_decide_eq_true rfl⟩))))))))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨496, of_decide_eq_true rfl⟩)))
(.reject ⟨738, of_decide_eq_true rfl⟩))
(.reject ⟨355, of_decide_eq_true rfl⟩)))
(.reject ⟨38, of_decide_eq_true rfl⟩))
(.reject ⟨36, of_decide_eq_true rfl⟩))))
(.reject ⟨128, of_decide_eq_true rfl⟩))
private theorem checked74 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168108045959168 92842093432305793188051513156251183369687080 cert74 = true := by
  decide +kernel
/-- The coverage subtree at node 72; `checked72` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert72 : Certificate 149 1467 991 := .split ⟨27, of_decide_eq_true rfl⟩ cert73 cert74
private theorem checked72 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 92842093432305793188051513156251183369687080 cert72 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 92842093432305793188051513156251183369687080 535218225047101876335320701918168108045959168 92842093432305793188051513156251183503904808 ⟨27, of_decide_eq_true rfl⟩ cert73 cert74 (by decide +kernel) checked73 checked74
/-- The coverage subtree at node 75; `checked75` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert75 : Certificate 149 1467 991 := (.reject ⟨307, of_decide_eq_true rfl⟩)
private theorem checked75 : Certificate.checkMask projection candidates clauses 535218225047101876335320701922671707539111936 92842093432305793188051513151747583742316584 cert75 = true := by
  decide +kernel
/-- The coverage subtree at node 71; `checked71` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert71 : Certificate 149 1467 991 := .split ⟨52, of_decide_eq_true rfl⟩ cert72 cert75
private theorem checked71 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 92842093432305793188051513151747583742316584 cert71 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 92842093432305793188051513151747583742316584 535218225047101876335320701922671707539111936 92842093432305793188051513156251183369687080 ⟨52, of_decide_eq_true rfl⟩ cert72 cert75 (by decide +kernel) checked72 checked75
/-- The coverage subtree at node 76; `checked76` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert76 : Certificate 149 1467 991 := (.reject ⟨21, of_decide_eq_true rfl⟩)
private theorem checked76 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741472 92842093432305793188051513151747583742316552 cert76 = true := by
  decide +kernel
/-- The coverage subtree at node 70; `checked70` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert70 : Certificate 149 1467 991 := .split ⟨5, of_decide_eq_true rfl⟩ cert71 cert76
private theorem checked70 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 92842093432305793188051513151747583742316552 cert70 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 92842093432305793188051513151747583742316552 535218225047101876335320701918168107911741472 92842093432305793188051513151747583742316584 ⟨5, of_decide_eq_true rfl⟩ cert71 cert76 (by decide +kernel) checked71 checked76
/-- The coverage subtree at node 77; `checked77` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert77 : Certificate 149 1467 991 := (.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨575, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨70, of_decide_eq_true rfl⟩
(.reject ⟨584, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨27, of_decide_eq_true rfl⟩
(.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨481, of_decide_eq_true rfl⟩)
(.accept ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨629, of_decide_eq_true rfl⟩)
(.accept ⟨637, of_decide_eq_true rfl⟩)))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.accept ⟨497, of_decide_eq_true rfl⟩)
(.accept ⟨645, of_decide_eq_true rfl⟩))))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨482, of_decide_eq_true rfl⟩)
(.accept ⟨490, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨498, of_decide_eq_true rfl⟩)))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨630, of_decide_eq_true rfl⟩)
(.accept ⟨638, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨646, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨586, of_decide_eq_true rfl⟩))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨177, of_decide_eq_true rfl⟩))
(.reject ⟨423, of_decide_eq_true rfl⟩)))))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨730, of_decide_eq_true rfl⟩)
(.reject ⟨116, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨742, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨731, of_decide_eq_true rfl⟩)
(.reject ⟨116, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨743, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨586, of_decide_eq_true rfl⟩))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨177, of_decide_eq_true rfl⟩))
(.reject ⟨423, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨483, of_decide_eq_true rfl⟩)
(.accept ⟨491, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨499, of_decide_eq_true rfl⟩)))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨631, of_decide_eq_true rfl⟩)
(.accept ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨647, of_decide_eq_true rfl⟩)))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨732, of_decide_eq_true rfl⟩)
(.reject ⟨116, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨744, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨659, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨386, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨37, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.accept ⟨509, of_decide_eq_true rfl⟩)
(.accept ⟨657, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.accept ⟨510, of_decide_eq_true rfl⟩)
(.accept ⟨658, of_decide_eq_true rfl⟩)))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨511, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨492, of_decide_eq_true rfl⟩)))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨586, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨533, of_decide_eq_true rfl⟩))
(.reject ⟨511, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨364, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨137, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.reject ⟨114, of_decide_eq_true rfl⟩))
(.reject ⟨45, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨516, of_decide_eq_true rfl⟩)
(.accept ⟨539, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨517, of_decide_eq_true rfl⟩)
(.accept ⟨540, of_decide_eq_true rfl⟩)))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨385, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨551, of_decide_eq_true rfl⟩)
(.accept ⟨563, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨552, of_decide_eq_true rfl⟩)
(.accept ⟨564, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨385, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨575, of_decide_eq_true rfl⟩)
(.accept ⟨576, of_decide_eq_true rfl⟩)))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨518, of_decide_eq_true rfl⟩)
(.accept ⟨541, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨553, of_decide_eq_true rfl⟩)
(.accept ⟨565, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨577, of_decide_eq_true rfl⟩))))
(.reject ⟨616, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩)))
(.reject ⟨198, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨741, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨81, of_decide_eq_true rfl⟩
(.reject ⟨494, of_decide_eq_true rfl⟩)
(.split ⟨35, of_decide_eq_true rfl⟩
(.reject ⟨420, of_decide_eq_true rfl⟩)
(.split ⟨18, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨496, of_decide_eq_true rfl⟩)
(.split ⟨67, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.reject ⟨742, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨673, of_decide_eq_true rfl⟩)
(.accept ⟨685, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨768, of_decide_eq_true rfl⟩)
(.reject ⟨116, of_decide_eq_true rfl⟩)))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.reject ⟨737, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨674, of_decide_eq_true rfl⟩)
(.accept ⟨686, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨769, of_decide_eq_true rfl⟩)
(.reject ⟨116, of_decide_eq_true rfl⟩)))
(.reject ⟨197, of_decide_eq_true rfl⟩))
(.reject ⟨191, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨586, of_decide_eq_true rfl⟩)))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨177, of_decide_eq_true rfl⟩))
(.reject ⟨422, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨385, of_decide_eq_true rfl⟩))
(.reject ⟨359, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨695, of_decide_eq_true rfl⟩)
(.accept ⟨787, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.reject ⟨737, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨696, of_decide_eq_true rfl⟩)
(.accept ⟨788, of_decide_eq_true rfl⟩))
(.reject ⟨197, of_decide_eq_true rfl⟩))
(.reject ⟨191, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨586, of_decide_eq_true rfl⟩)))
(.reject ⟨362, of_decide_eq_true rfl⟩))
(.reject ⟨177, of_decide_eq_true rfl⟩))
(.reject ⟨422, of_decide_eq_true rfl⟩)))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.reject ⟨525, of_decide_eq_true rfl⟩))
(.reject ⟨745, of_decide_eq_true rfl⟩)))
(.reject ⟨739, of_decide_eq_true rfl⟩)))
(.reject ⟨64, of_decide_eq_true rfl⟩)))))
(.reject ⟨40, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨266, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨528, of_decide_eq_true rfl⟩)
(.accept ⟨529, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨385, of_decide_eq_true rfl⟩))
(.reject ⟨268, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.split ⟨78, of_decide_eq_true rfl⟩
(.reject ⟨534, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨382, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.reject ⟨383, of_decide_eq_true rfl⟩)
(.split ⟨112, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨385, of_decide_eq_true rfl⟩)
(.split ⟨113, of_decide_eq_true rfl⟩
(.reject ⟨387, of_decide_eq_true rfl⟩)
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨582, of_decide_eq_true rfl⟩)
(.accept ⟨583, of_decide_eq_true rfl⟩))
(.reject ⟨609, of_decide_eq_true rfl⟩)))
(.reject ⟨388, of_decide_eq_true rfl⟩))))
(.reject ⟨302, of_decide_eq_true rfl⟩))))))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨496, of_decide_eq_true rfl⟩))
(.reject ⟨738, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.reject ⟨527, of_decide_eq_true rfl⟩))
(.reject ⟨355, of_decide_eq_true rfl⟩))))))))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨128, of_decide_eq_true rfl⟩)))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨352, of_decide_eq_true rfl⟩)))))
(.reject ⟨441, of_decide_eq_true rfl⟩))
(.reject ⟨379, of_decide_eq_true rfl⟩))
(.reject ⟨30, of_decide_eq_true rfl⟩))
private theorem checked77 : Certificate.checkMask projection candidates clauses 535218225047426394888979128644951263932317696 92842093431981274634393086424964427721740296 cert77 = true := by
  decide +kernel
/-- The coverage subtree at node 69; `checked69` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert69 : Certificate 149 1467 991 := .split ⟨108, of_decide_eq_true rfl⟩ cert70 cert77
private theorem checked69 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 92842093431981274634393086424964427721740296 cert69 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 92842093431981274634393086424964427721740296 535218225047426394888979128644951263932317696 92842093432305793188051513151747583742316552 ⟨108, of_decide_eq_true rfl⟩ cert70 cert77 (by decide +kernel) checked70 checked77
/-- The coverage subtree at node 78; `checked78` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert78 : Certificate 149 1467 991 := (.reject ⟨759, of_decide_eq_true rfl⟩)
private theorem checked78 : Certificate.checkMask projection candidates clauses 624421205841224368901463575008761553935663104 3639112637858782068250213334370981697818632 cert78 = true := by
  decide +kernel
/-- The coverage subtree at node 68; `checked68` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert68 : Certificate 149 1467 991 := .split ⟨146, of_decide_eq_true rfl⟩ cert69 cert78
private theorem checked68 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 3639112637858782068250213334370981697818632 cert68 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 3639112637858782068250213334370981697818632 624421205841224368901463575008761553935663104 92842093431981274634393086424964427721740296 ⟨146, of_decide_eq_true rfl⟩ cert69 cert78 (by decide +kernel) checked69 checked78
/-- The coverage subtree at node 79; `checked79` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert79 : Certificate 149 1467 991 := (.reject ⟨653, of_decide_eq_true rfl⟩)
private theorem checked79 : Certificate.checkMask projection candidates clauses 535218230364013859474984193533396349033119744 3639107320946798928586721719142740576440328 cert79 = true := by
  decide +kernel
/-- The coverage subtree at node 67; `checked67` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert67 : Certificate 149 1467 991 := .split ⟨122, of_decide_eq_true rfl⟩ cert68 cert79
private theorem checked67 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 3639107320946798928586721719142740576440328 cert67 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 3639107320946798928586721719142740576440328 535218230364013859474984193533396349033119744 3639112637858782068250213334370981697818632 ⟨122, of_decide_eq_true rfl⟩ cert68 cert79 (by decide +kernel) checked68 checked79
/-- The coverage subtree at node 80; `checked80` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert80 : Certificate 149 1467 991 := (.reject ⟨700, of_decide_eq_true rfl⟩)
private theorem checked80 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911745536 3639107320946798928586721719142740576436232 cert80 = true := by
  decide +kernel
/-- The coverage subtree at node 66; `checked66` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert66 : Certificate 149 1467 991 := .split ⟨12, of_decide_eq_true rfl⟩ cert67 cert80
private theorem checked66 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 3639107320946798928586721719142740576436232 cert66 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 3639107320946798928586721719142740576436232 535218225047101876335320701918168107911745536 3639107320946798928586721719142740576440328 ⟨12, of_decide_eq_true rfl⟩ cert67 cert80 (by decide +kernel) checked67 checked80
/-- The coverage subtree at node 81; `checked81` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert81 : Certificate 149 1467 991 := (.reject ⟨698, of_decide_eq_true rfl⟩)
private theorem checked81 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741448 3639107320946798928586721719142740576436224 cert81 = true := by
  decide +kernel
/-- The coverage subtree at node 65; `checked65` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert65 : Certificate 149 1467 991 := .split ⟨3, of_decide_eq_true rfl⟩ cert66 cert81
private theorem checked65 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 3639107320946798928586721719142740576436224 cert65 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 3639107320946798928586721719142740576436224 535218225047101876335320701918168107911741448 3639107320946798928586721719142740576436232 ⟨3, of_decide_eq_true rfl⟩ cert66 cert81 (by decide +kernel) checked66 checked81
/-- The coverage subtree at node 82; `checked82` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert82 : Certificate 149 1467 991 := (.reject ⟨553, of_decide_eq_true rfl⟩)
private theorem checked82 : Certificate.checkMask projection candidates clauses 535218225047183005973735308599863896916885504 3639107320865669290172115037446951571292160 cert82 = true := by
  decide +kernel
/-- The coverage subtree at node 64; `checked64` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert64 : Certificate 149 1467 991 := .split ⟨106, of_decide_eq_true rfl⟩ cert65 cert82
private theorem checked64 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 3639107320865669290172115037446951571292160 cert64 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 3639107320865669290172115037446951571292160 535218225047183005973735308599863896916885504 3639107320946798928586721719142740576436224 ⟨106, of_decide_eq_true rfl⟩ cert65 cert82 (by decide +kernel) checked65 checked82
/-- The coverage subtree at node 83; `checked83` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert83 : Certificate 149 1467 991 := (.reject ⟨538, of_decide_eq_true rfl⟩)
private theorem checked83 : Certificate.checkMask projection candidates clauses 535218225047102510160620816032868856263344128 3639107320865035464872000922746203219689472 cert83 = true := by
  decide +kernel
/-- The coverage subtree at node 63; `checked63` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert63 : Certificate 149 1467 991 := .split ⟨99, of_decide_eq_true rfl⟩ cert64 cert83
private theorem checked63 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 3639107320865035464872000922746203219689472 cert63 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 3639107320865035464872000922746203219689472 535218225047102510160620816032868856263344128 3639107320865669290172115037446951571292160 ⟨99, of_decide_eq_true rfl⟩ cert64 cert83 (by decide +kernel) checked64 checked83
/-- The coverage subtree at node 84; `checked84` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert84 : Certificate 149 1467 991 := (.reject ⟨543, of_decide_eq_true rfl⟩)
private theorem checked84 : Certificate.checkMask projection candidates clauses 535218225047106946937721614835774094724562944 3639107320859964862471088005140216406867968 cert84 = true := by
  decide +kernel
/-- The coverage subtree at node 62; `checked62` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert62 : Certificate 149 1467 991 := .split ⟨102, of_decide_eq_true rfl⟩ cert63 cert84
private theorem checked62 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 3639107320859964862471088005140216406867968 cert62 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 3639107320859964862471088005140216406867968 535218225047106946937721614835774094724562944 3639107320865035464872000922746203219689472 ⟨102, of_decide_eq_true rfl⟩ cert63 cert84 (by decide +kernel) checked63 checked84
/-- The coverage subtree at node 85; `checked85` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert85 : Certificate 149 1467 991 := (.reject ⟨119, of_decide_eq_true rfl⟩)
private theorem checked85 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107978850304 3639107320859964862471088005140216339759104 cert85 = true := by
  decide +kernel
/-- The coverage subtree at node 61; `checked61` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert61 : Certificate 149 1467 991 := .split ⟨26, of_decide_eq_true rfl⟩ cert62 cert85
private theorem checked61 : Certificate.checkMask projection candidates clauses 535218225047101876335320701918168107911741440 3639107320859964862471088005140216339759104 cert61 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218225047101876335320701918168107911741440 3639107320859964862471088005140216339759104 535218225047101876335320701918168107978850304 3639107320859964862471088005140216406867968 ⟨26, of_decide_eq_true rfl⟩ cert62 cert85 (by decide +kernel) checked62 checked85
/-- The coverage subtree at node 33; `checked33` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert33 : Certificate 149 1467 991 := .split ⟨128, of_decide_eq_true rfl⟩ cert34 cert61
private theorem checked33 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639107320859964862471088005140216339759104 cert33 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639107320859964862471088005140216339759104 535218225047101876335320701918168107911741440 3639447603226885800934551379747648107970560 ⟨128, of_decide_eq_true rfl⟩ cert34 cert61 (by decide +kernel) checked34 checked61
/-- The coverage subtree at node 86; `checked86` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert86 : Certificate 149 1467 991 := (.reject ⟨664, of_decide_eq_true rfl⟩)
private theorem checked86 : Certificate.checkMask projection candidates clauses 535217927300030820514165171465386605114556416 3639064785564099745163155083314287368732672 cert86 = true := by
  decide +kernel
/-- The coverage subtree at node 32; `checked32` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert32 : Certificate 149 1467 991 := .split ⟨125, of_decide_eq_true rfl⟩ cert33 cert86
private theorem checked32 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639064785564099745163155083314287368732672 cert32 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639064785564099745163155083314287368732672 535217927300030820514165171465386605114556416 3639107320859964862471088005140216339759104 ⟨125, of_decide_eq_true rfl⟩ cert33 cert86 (by decide +kernel) checked33 checked86
/-- The coverage subtree at node 87; `checked87` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert87 : Certificate 149 1467 991 := (.reject ⟨350, of_decide_eq_true rfl⟩)
private theorem checked87 : Certificate.checkMask projection candidates clauses 535217884764734955396857275437048823562633216 3639064785564099745163118189826139949629440 cert87 = true := by
  decide +kernel
/-- The coverage subtree at node 31; `checked31` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert31 : Certificate 149 1467 991 := .split ⟨65, of_decide_eq_true rfl⟩ cert32 cert87
private theorem checked31 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 3639064785564099745163118189826139949629440 cert31 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 3639064785564099745163118189826139949629440 535217884764734955396857275437048823562633216 3639064785564099745163155083314287368732672 ⟨65, of_decide_eq_true rfl⟩ cert32 cert87 (by decide +kernel) checked32 checked87
/-- The coverage subtree at node 88; `checked88` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert88 : Certificate 149 1467 991 := (.reject ⟨750, of_decide_eq_true rfl⟩)
private theorem checked88 : Certificate.checkMask projection candidates clauses 538005477914551283289549203327641721331777536 851471635747771852471153405745094761381888 cert88 = true := by
  decide +kernel
/-- The coverage subtree at node 30; `checked30` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert30 : Certificate 149 1467 991 := .split ⟨141, of_decide_eq_true rfl⟩ cert31 cert88
private theorem checked30 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 851471635747771852471153405745094761381888 cert30 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 851471635747771852471153405745094761381888 538005477914551283289549203327641721331777536 3639064785564099745163118189826139949629440 ⟨141, of_decide_eq_true rfl⟩ cert31 cert88 (by decide +kernel) checked31 checked88
/-- The coverage subtree at node 89; `checked89` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert89 : Certificate 149 1467 991 := (.reject ⟨415, of_decide_eq_true rfl⟩)
private theorem checked89 : Certificate.checkMask projection candidates clauses 535217884764734955398066164363175305318236160 851471635747771851262227586130465586675712 cert89 = true := by
  decide +kernel
/-- The coverage subtree at node 29; `checked29` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert29 : Certificate 149 1467 991 := .split ⟨80, of_decide_eq_true rfl⟩ cert30 cert89
private theorem checked29 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 851471635747771851262227586130465586675712 cert29 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 851471635747771851262227586130465586675712 535217884764734955398066164363175305318236160 851471635747771852471153405745094761381888 ⟨80, of_decide_eq_true rfl⟩ cert30 cert89 (by decide +kernel) checked30 checked89
/-- The coverage subtree at node 90; `checked90` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert90 : Certificate 149 1467 991 := (.reject ⟨747, of_decide_eq_true rfl⟩)
private theorem checked90 : Certificate.checkMask projection candidates clauses 535914783052189037370030229739580937440591872 154573348293689878089236390110204289613824 cert90 = true := by
  decide +kernel
/-- The coverage subtree at node 28; `checked28` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert28 : Certificate 149 1467 991 := .split ⟨139, of_decide_eq_true rfl⟩ cert29 cert90
private theorem checked28 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 154573348293689878089236390110204289613824 cert28 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 154573348293689878089236390110204289613824 535914783052189037370030229739580937440591872 851471635747771851262227586130465586675712 ⟨139, of_decide_eq_true rfl⟩ cert29 cert90 (by decide +kernel) checked29 checked90
/-- The coverage subtree at node 91; `checked91` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert91 : Certificate 149 1467 991 := (.reject ⟨732, of_decide_eq_true rfl⟩)
private theorem checked91 : Certificate.checkMask projection candidates clauses 535304997050666715643503862443063208805662720 67461062361929631442612490607671627481088 cert91 = true := by
  decide +kernel
/-- The coverage subtree at node 27; `checked27` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert27 : Certificate 149 1467 991 := .split ⟨136, of_decide_eq_true rfl⟩ cert28 cert91
private theorem checked27 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 67461062361929631442612490607671627481088 cert27 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 67461062361929631442612490607671627481088 535304997050666715643503862443063208805662720 154573348293689878089236390110204289613824 ⟨136, of_decide_eq_true rfl⟩ cert28 cert91 (by decide +kernel) checked28 checked91
/-- The coverage subtree at node 92; `checked92` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert92 : Certificate 149 1467 991 := (.reject ⟨620, of_decide_eq_true rfl⟩)
private theorem checked92 : Certificate.checkMask projection candidates clauses 535217884847811705133414480600048617411051520 67460979285179894885370434119730359959552 cert92 = true := by
  decide +kernel
/-- The coverage subtree at node 26; `checked26` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert26 : Certificate 149 1467 991 := .split ⟨116, of_decide_eq_true rfl⟩ cert27 cert92
private theorem checked26 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 67460979285179894885370434119730359959552 cert26 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 67460979285179894885370434119730359959552 535217884847811705133414480600048617411051520 67461062361929631442612490607671627481088 ⟨116, of_decide_eq_true rfl⟩ cert27 cert92 (by decide +kernel) checked27 checked92
/-- The coverage subtree at node 93; `checked93` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert93 : Certificate 149 1467 991 := (.reject ⟨542, of_decide_eq_true rfl⟩)
private theorem checked93 : Certificate.checkMask projection candidates clauses 535217884764737490698057695002363669549940736 67460979282644593684913975316736953548800 cert93 = true := by
  decide +kernel
/-- The coverage subtree at node 25; `checked25` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert25 : Certificate 149 1467 991 := .split ⟨101, of_decide_eq_true rfl⟩ cert26 cert93
private theorem checked25 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 67460979282644593684913975316736953548800 cert25 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 67460979282644593684913975316736953548800 535217884764737490698057695002363669549940736 67460979285179894885370434119730359959552 ⟨101, of_decide_eq_true rfl⟩ cert26 cert93 (by decide +kernel) checked26 checked93
/-- The coverage subtree at node 94; `checked94` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert94 : Certificate 149 1467 991 := (.reject ⟨728, of_decide_eq_true rfl⟩)
private theorem checked94 : Certificate.checkMask projection candidates clauses 535261440907700835520180550493311942474596352 23904836316764470361602025565470622482432 cert94 = true := by
  decide +kernel
/-- The coverage subtree at node 24; `checked24` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert24 : Certificate 149 1467 991 := .split ⟨135, of_decide_eq_true rfl⟩ cert25 cert94
private theorem checked24 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 23904836316764470361602025565470622482432 cert24 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 23904836316764470361602025565470622482432 535261440907700835520180550493311942474596352 67460979282644593684913975316736953548800 ⟨135, of_decide_eq_true rfl⟩ cert25 cert94 (by decide +kernel) checked25 checked94
/-- The coverage subtree at node 95; `checked95` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert95 : Certificate 149 1467 991 := (.reject ⟨726, of_decide_eq_true rfl⟩)
private theorem checked95 : Certificate.checkMask projection candidates clauses 535239662836217895458518894518436309309063168 2126764833824408699946050689837456949248 cert95 = true := by
  decide +kernel
/-- The coverage subtree at node 23; `checked23` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert23 : Certificate 149 1467 991 := .split ⟨134, of_decide_eq_true rfl⟩ cert24 cert95
private theorem checked23 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 2126764833824408699946050689837456949248 cert23 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 2126764833824408699946050689837456949248 535239662836217895458518894518436309309063168 23904836316764470361602025565470622482432 ⟨134, of_decide_eq_true rfl⟩ cert24 cert95 (by decide +kernel) checked24 checked95
/-- The coverage subtree at node 96; `checked96` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert96 : Certificate 149 1467 991 := (.reject ⟨550, of_decide_eq_true rfl⟩)
private theorem checked96 : Certificate.checkMask projection candidates clauses 535217884764775520216064541884408570646102016 2126764793259589492642709841942954377216 cert96 = true := by
  decide +kernel
/-- The coverage subtree at node 22; `checked22` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert22 : Certificate 149 1467 991 := .split ⟨105, of_decide_eq_true rfl⟩ cert23 cert96
private theorem checked22 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 2126764793259589492642709841942954377216 cert22 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 2126764793259589492642709841942954377216 535217884764775520216064541884408570646102016 2126764833824408699946050689837456949248 ⟨105, of_decide_eq_true rfl⟩ cert23 cert96 (by decide +kernel) checked23 checked96
/-- The coverage subtree at node 97; `checked97` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert97 : Certificate 149 1467 991 := (.reject ⟨112, of_decide_eq_true rfl⟩)
private theorem checked97 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676160307200 2126764793259589492642709841942937600000 cert97 = true := by
  decide +kernel
/-- The coverage subtree at node 21; `checked21` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert21 : Certificate 149 1467 991 := .split ⟨24, of_decide_eq_true rfl⟩ cert22 cert97
private theorem checked21 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 2126764793259589492642709841942937600000 cert21 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 2126764793259589492642709841942937600000 535217884764734955396857238543560676160307200 2126764793259589492642709841942954377216 ⟨24, of_decide_eq_true rfl⟩ cert22 cert97 (by decide +kernel) checked22 checked97
/-- The coverage subtree at node 98; `checked98` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert98 : Certificate 149 1467 991 := (.reject ⟨467, of_decide_eq_true rfl⟩)
private theorem checked98 : Certificate.checkMask projection candidates clauses 535217884764734956634797277828940951042654208 2126764793258351552603424461668038475776 cert98 = true := by
  decide +kernel
/-- The coverage subtree at node 20; `checked20` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert20 : Certificate 149 1467 991 := .split ⟨90, of_decide_eq_true rfl⟩ cert21 cert98
private theorem checked20 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 2126764793258351552603424461668038475776 cert20 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 2126764793258351552603424461668038475776 535217884764734956634797277828940951042654208 2126764793259589492642709841942937600000 ⟨90, of_decide_eq_true rfl⟩ cert21 cert98 (by decide +kernel) checked21 checked98
/-- The coverage subtree at node 99; `checked99` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert99 : Certificate 149 1467 991 := (.reject ⟨436, of_decide_eq_true rfl⟩)
private theorem checked99 : Certificate.checkMask projection candidates clauses 535217884764734955406528645100477709541179392 2126764793258341881196867544634640826368 cert99 = true := by
  decide +kernel
/-- The coverage subtree at node 19; `checked19` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert19 : Certificate 149 1467 991 := .split ⟨83, of_decide_eq_true rfl⟩ cert20 cert99
private theorem checked19 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 2126764793258341881196867544634640826368 cert19 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 2126764793258341881196867544634640826368 535217884764734955406528645100477709541179392 2126764793258351552603424461668038475776 ⟨83, of_decide_eq_true rfl⟩ cert20 cert99 (by decide +kernel) checked20 checked99
/-- The coverage subtree at node 100; `checked100` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert100 : Certificate 149 1467 991 := (.reject ⟨227, of_decide_eq_true rfl⟩)
private theorem checked100 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543565074190041088 2126764793258341881196867540236594315264 cert100 = true := by
  decide +kernel
/-- The coverage subtree at node 18; `checked18` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert18 : Certificate 149 1467 991 := .split ⟨42, of_decide_eq_true rfl⟩ cert19 cert100
private theorem checked18 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 2126764793258341881196867540236594315264 cert18 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 2126764793258341881196867540236594315264 535217884764734955396857238543565074190041088 2126764793258341881196867544634640826368 ⟨42, of_decide_eq_true rfl⟩ cert19 cert100 (by decide +kernel) checked19 checked100
/-- The coverage subtree at node 101; `checked101` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert101 : Certificate 149 1467 991 := (.reject ⟨718, of_decide_eq_true rfl⟩)
private theorem checked101 : Certificate.checkMask projection candidates clauses 535219245894202639150711092041990403216375808 765635325574588027343369110509521469440 cert101 = true := by
  decide +kernel
/-- The coverage subtree at node 17; `checked17` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert17 : Certificate 149 1467 991 := .split ⟨130, of_decide_eq_true rfl⟩ cert18 cert101
private theorem checked17 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 765635325574588027343369110509521469440 cert17 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 765635325574588027343369110509521469440 535219245894202639150711092041990403216375808 2126764793258341881196867540236594315264 ⟨130, of_decide_eq_true rfl⟩ cert18 cert101 (by decide +kernel) checked18 checked101
/-- The coverage subtree at node 102; `checked102` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert102 : Certificate 149 1467 991 := (.reject ⟨346, of_decide_eq_true rfl⟩)
private theorem checked102 : Certificate.checkMask projection candidates clauses 535217884764734955396857247766932712998305792 765635325574588027334145738472666693632 cert102 = true := by
  decide +kernel
/-- The coverage subtree at node 16; `checked16` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert16 : Certificate 149 1467 991 := .split ⟨63, of_decide_eq_true rfl⟩ cert17 cert102
private theorem checked16 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 765635325574588027334145738472666693632 cert16 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 765635325574588027334145738472666693632 535217884764734955396857247766932712998305792 765635325574588027343369110509521469440 ⟨63, of_decide_eq_true rfl⟩ cert17 cert102 (by decide +kernel) checked17 checked102
/-- The coverage subtree at node 105; `checked105` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert105 : Certificate 149 1467 991 := (.reject ⟨708, of_decide_eq_true rfl⟩)
private theorem checked105 : Certificate.checkMask projection candidates clauses 535218565329468797273784165292775539679952896 85070591732711100407396532405223292944 cert105 = true := by
  decide +kernel
/-- The coverage subtree at node 107; `checked107` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert107 : Certificate 149 1467 991 := (.reject ⟨235, of_decide_eq_true rfl⟩)
private theorem checked107 : Certificate.checkMask projection candidates clauses 535218565329468797273784165292784335772975104 425352958653649563870771131040898482192 cert107 = true := by
  decide +kernel
/-- The coverage subtree at node 109; `checked109` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert109 : Certificate 149 1467 991 := (.reject ⟨709, of_decide_eq_true rfl⟩)
private theorem checked109 : Certificate.checkMask projection candidates clauses 535218905611835718212247628667391767541186560 85070596803313501320314129595943092240 cert109 = true := by
  decide +kernel
/-- The coverage subtree at node 111; `checked111` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert111 : Certificate 149 1467 991 := (.reject ⟨710, of_decide_eq_true rfl⟩)
private theorem checked111 : Certificate.checkMask projection candidates clauses 535218905611840788814648541584997754354008064 255211775193180332139083827325014376464 cert111 = true := by
  decide +kernel
/-- The coverage subtree at node 116; `checked116` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert116 : Certificate 149 1467 991 := (.reject ⟨714, of_decide_eq_true rfl⟩)
private theorem checked116 : Certificate.checkMask projection candidates clauses 535219075753024249283880273272301470238113792 85071240769818417408424042510847844880 cert116 = true := by
  decide +kernel
/-- The coverage subtree at node 120; `checked120` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert120 : Certificate 149 1467 991 := (.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨106, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨27, of_decide_eq_true rfl⟩
(.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨108, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨820, of_decide_eq_true rfl⟩)
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨836, of_decide_eq_true rfl⟩)
(.accept ⟨844, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.accept ⟨848, of_decide_eq_true rfl⟩))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨821, of_decide_eq_true rfl⟩)
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨837, of_decide_eq_true rfl⟩)
(.accept ⟨845, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.accept ⟨849, of_decide_eq_true rfl⟩)))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨822, of_decide_eq_true rfl⟩)
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨838, of_decide_eq_true rfl⟩)
(.accept ⟨846, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.accept ⟨850, of_decide_eq_true rfl⟩))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨519, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨185, of_decide_eq_true rfl⟩))
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨824, of_decide_eq_true rfl⟩)
(.accept ⟨840, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨825, of_decide_eq_true rfl⟩)
(.accept ⟨841, of_decide_eq_true rfl⟩)))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨826, of_decide_eq_true rfl⟩)
(.accept ⟨842, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨729, of_decide_eq_true rfl⟩))
(.reject ⟨298, of_decide_eq_true rfl⟩)))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨828, of_decide_eq_true rfl⟩)
(.accept ⟨829, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨830, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩))))
(.reject ⟨297, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨450, of_decide_eq_true rfl⟩)))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨575, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨70, of_decide_eq_true rfl⟩
(.reject ⟨584, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.reject ⟨588, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨107, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨832, of_decide_eq_true rfl⟩)
(.accept ⟨833, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨834, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨749, of_decide_eq_true rfl⟩)))
(.reject ⟨297, of_decide_eq_true rfl⟩))))
(.reject ⟨589, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨450, of_decide_eq_true rfl⟩)))
(.reject ⟨352, of_decide_eq_true rfl⟩)))))
(.reject ⟨441, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨379, of_decide_eq_true rfl⟩)))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨659, of_decide_eq_true rfl⟩))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨37, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨70, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨108, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨852, of_decide_eq_true rfl⟩)
(.accept ⟨884, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨853, of_decide_eq_true rfl⟩)
(.accept ⟨885, of_decide_eq_true rfl⟩)))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨854, of_decide_eq_true rfl⟩)
(.accept ⟨886, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨705, of_decide_eq_true rfl⟩))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨856, of_decide_eq_true rfl⟩)
(.accept ⟨868, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨888, of_decide_eq_true rfl⟩)
(.reject ⟨39, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨857, of_decide_eq_true rfl⟩)
(.accept ⟨869, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨889, of_decide_eq_true rfl⟩)
(.reject ⟨39, of_decide_eq_true rfl⟩))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨858, of_decide_eq_true rfl⟩)
(.accept ⟨870, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨890, of_decide_eq_true rfl⟩)
(.reject ⟨39, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩)))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩))))
(.reject ⟨511, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨860, of_decide_eq_true rfl⟩)
(.accept ⟨892, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨861, of_decide_eq_true rfl⟩)
(.accept ⟨893, of_decide_eq_true rfl⟩)))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨862, of_decide_eq_true rfl⟩)
(.accept ⟨894, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩)))
(.reject ⟨198, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨705, of_decide_eq_true rfl⟩))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩))
(.reject ⟨519, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨185, of_decide_eq_true rfl⟩))
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨864, of_decide_eq_true rfl⟩)
(.accept ⟨872, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨896, of_decide_eq_true rfl⟩)
(.accept ⟨900, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨865, of_decide_eq_true rfl⟩)
(.accept ⟨873, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨897, of_decide_eq_true rfl⟩)
(.accept ⟨901, of_decide_eq_true rfl⟩))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨866, of_decide_eq_true rfl⟩)
(.accept ⟨874, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨898, of_decide_eq_true rfl⟩)
(.reject ⟨713, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩)))
(.reject ⟨198, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))))))
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨266, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨705, of_decide_eq_true rfl⟩)
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨876, of_decide_eq_true rfl⟩)
(.accept ⟨877, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨878, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨511, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨880, of_decide_eq_true rfl⟩)
(.accept ⟨881, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨882, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩))))))
(.reject ⟨749, of_decide_eq_true rfl⟩)))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨373, of_decide_eq_true rfl⟩))
(.reject ⟨268, of_decide_eq_true rfl⟩)))))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨903, of_decide_eq_true rfl⟩)
(.accept ⟨911, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨935, of_decide_eq_true rfl⟩)
(.accept ⟨943, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨919, of_decide_eq_true rfl⟩)
(.accept ⟨927, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨951, of_decide_eq_true rfl⟩)
(.accept ⟨959, of_decide_eq_true rfl⟩)))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨904, of_decide_eq_true rfl⟩)
(.accept ⟨912, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨936, of_decide_eq_true rfl⟩)
(.accept ⟨944, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨920, of_decide_eq_true rfl⟩)
(.accept ⟨928, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨952, of_decide_eq_true rfl⟩)
(.accept ⟨960, of_decide_eq_true rfl⟩))))))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨907, of_decide_eq_true rfl⟩)
(.accept ⟨939, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨915, of_decide_eq_true rfl⟩)
(.accept ⟨923, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨947, of_decide_eq_true rfl⟩)
(.accept ⟨955, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨931, of_decide_eq_true rfl⟩)
(.accept ⟨963, of_decide_eq_true rfl⟩))
(.reject ⟨440, of_decide_eq_true rfl⟩)))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨908, of_decide_eq_true rfl⟩)
(.accept ⟨940, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨916, of_decide_eq_true rfl⟩)
(.accept ⟨924, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨948, of_decide_eq_true rfl⟩)
(.accept ⟨956, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨932, of_decide_eq_true rfl⟩)
(.accept ⟨964, of_decide_eq_true rfl⟩))
(.reject ⟨440, of_decide_eq_true rfl⟩)))))))))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨905, of_decide_eq_true rfl⟩)
(.accept ⟨913, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨937, of_decide_eq_true rfl⟩)
(.accept ⟨945, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨921, of_decide_eq_true rfl⟩)
(.accept ⟨929, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨953, of_decide_eq_true rfl⟩)
(.accept ⟨961, of_decide_eq_true rfl⟩)))))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨909, of_decide_eq_true rfl⟩)
(.accept ⟨917, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨941, of_decide_eq_true rfl⟩)
(.accept ⟨949, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨925, of_decide_eq_true rfl⟩)
(.accept ⟨933, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨957, of_decide_eq_true rfl⟩)
(.accept ⟨965, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩))))))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩)))
(.reject ⟨198, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨705, of_decide_eq_true rfl⟩))
(.reject ⟨519, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨185, of_decide_eq_true rfl⟩))
(.reject ⟨730, of_decide_eq_true rfl⟩)))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.reject ⟨584, of_decide_eq_true rfl⟩))
(.reject ⟨144, of_decide_eq_true rfl⟩))
(.reject ⟨142, of_decide_eq_true rfl⟩))
(.reject ⟨128, of_decide_eq_true rfl⟩)))
(.reject ⟨759, of_decide_eq_true rfl⟩))
(.reject ⟨704, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨495, of_decide_eq_true rfl⟩))
(.reject ⟨119, of_decide_eq_true rfl⟩))
(.reject ⟨350, of_decide_eq_true rfl⟩))
(.reject ⟨750, of_decide_eq_true rfl⟩))
(.reject ⟨732, of_decide_eq_true rfl⟩))
(.reject ⟨698, of_decide_eq_true rfl⟩))
(.reject ⟨550, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.reject ⟨467, of_decide_eq_true rfl⟩))
(.reject ⟨436, of_decide_eq_true rfl⟩))
(.reject ⟨227, of_decide_eq_true rfl⟩))
private theorem checked120 : Certificate.checkMask projection candidates clauses 535219075753024249283880420846254059914526720 349895344435494558862332313012648538022416 cert120 = true := by
  decide +kernel
/-- The coverage subtree at node 123; `checked123` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert123 : Certificate 149 1467 991 := (.reject ⟨716, of_decide_eq_true rfl⟩)
private theorem checked123 : Certificate.checkMask projection candidates clauses 535220436882491933037734274344683786987372544 348534214967810806519636089101207933559312 cert123 = true := by
  decide +kernel
/-- The coverage subtree at node 125; `checked125` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert125 : Certificate 149 1467 991 := (.reject ⟨414, of_decide_eq_true rfl⟩)
private theorem checked125 : Certificate.checkMask projection candidates clauses 535220436882491933038943200164298416162078720 348534214967810805310710269486578759377424 cert125 = true := by
  decide +kernel
/-- The coverage subtree at node 127; `checked127` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert127 : Certificate 149 1467 991 := (.reject ⟨415, of_decide_eq_true rfl⟩)
private theorem checked127 : Certificate.checkMask projection candidates clauses 535220436882491933038943200164298416162603008 1045432502421892778483701465506840055915024 cert127 = true := by
  decide +kernel
/-- The coverage subtree at node 129; `checked129` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert129 : Certificate 149 1467 991 := (.reject ⟨416, of_decide_eq_true rfl⟩)
private theorem checked129 : Certificate.checkMask projection candidates clauses 535917335169946015012116191360318677459664896 44950024612029057088382146814783301770813968 cert129 = true := by
  decide +kernel
/-- The coverage subtree at node 131; `checked131` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert131 : Certificate 149 1467 991 := (.reject ⟨717, of_decide_eq_true rfl⟩)
private theorem checked131 : Certificate.checkMask projection candidates clauses 580518825567007261295187627905615400471625728 348536873423802375142456077100699319542288 cert131 = true := by
  decide +kernel
/-- The coverage subtree at node 144; `checked144` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert144 : Certificate 149 1467 991 := (.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨108, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨967, of_decide_eq_true rfl⟩)
(.accept ⟨1017, of_decide_eq_true rfl⟩))
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨975, of_decide_eq_true rfl⟩)
(.accept ⟨1025, of_decide_eq_true rfl⟩))
(.reject ⟨449, of_decide_eq_true rfl⟩)))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1117, of_decide_eq_true rfl⟩)
(.accept ⟨1129, of_decide_eq_true rfl⟩))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨968, of_decide_eq_true rfl⟩)
(.accept ⟨1018, of_decide_eq_true rfl⟩))
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨976, of_decide_eq_true rfl⟩)
(.accept ⟨1026, of_decide_eq_true rfl⟩))
(.reject ⟨449, of_decide_eq_true rfl⟩)))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1118, of_decide_eq_true rfl⟩)
(.accept ⟨1130, of_decide_eq_true rfl⟩)))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨979, of_decide_eq_true rfl⟩)
(.accept ⟨1029, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.accept ⟨1133, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨980, of_decide_eq_true rfl⟩)
(.accept ⟨1030, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.accept ⟨1134, of_decide_eq_true rfl⟩))))
(.reject ⟨449, of_decide_eq_true rfl⟩)))
(.reject ⟨440, of_decide_eq_true rfl⟩))))
(.reject ⟨519, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨185, of_decide_eq_true rfl⟩))
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨969, of_decide_eq_true rfl⟩)
(.accept ⟨977, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1019, of_decide_eq_true rfl⟩)
(.accept ⟨1027, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨970, of_decide_eq_true rfl⟩)
(.accept ⟨978, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1020, of_decide_eq_true rfl⟩)
(.accept ⟨1028, of_decide_eq_true rfl⟩))))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1119, of_decide_eq_true rfl⟩)
(.accept ⟨1131, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1120, of_decide_eq_true rfl⟩)
(.accept ⟨1132, of_decide_eq_true rfl⟩)))
(.reject ⟨515, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.reject ⟨729, of_decide_eq_true rfl⟩))
(.reject ⟨298, of_decide_eq_true rfl⟩)))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨304, of_decide_eq_true rfl⟩))
(.reject ⟨733, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨971, of_decide_eq_true rfl⟩)
(.accept ⟨1021, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨972, of_decide_eq_true rfl⟩)
(.accept ⟨1022, of_decide_eq_true rfl⟩)))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1121, of_decide_eq_true rfl⟩)
(.accept ⟨1122, of_decide_eq_true rfl⟩))
(.reject ⟨515, of_decide_eq_true rfl⟩))))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨304, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨731, of_decide_eq_true rfl⟩)
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1125, of_decide_eq_true rfl⟩)
(.accept ⟨1126, of_decide_eq_true rfl⟩))))))
(.reject ⟨297, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨225, of_decide_eq_true rfl⟩))
(.reject ⟨450, of_decide_eq_true rfl⟩)))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨575, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨70, of_decide_eq_true rfl⟩
(.reject ⟨584, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.reject ⟨588, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨107, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨973, of_decide_eq_true rfl⟩)
(.accept ⟨1023, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨586, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨364, of_decide_eq_true rfl⟩))
(.reject ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨974, of_decide_eq_true rfl⟩)
(.accept ⟨1024, of_decide_eq_true rfl⟩)))
(.reject ⟨304, of_decide_eq_true rfl⟩))
(.reject ⟨731, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1123, of_decide_eq_true rfl⟩)
(.accept ⟨1127, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨586, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨364, of_decide_eq_true rfl⟩))
(.reject ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1124, of_decide_eq_true rfl⟩)
(.accept ⟨1128, of_decide_eq_true rfl⟩)))))
(.reject ⟨749, of_decide_eq_true rfl⟩)))
(.reject ⟨297, of_decide_eq_true rfl⟩))))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨589, of_decide_eq_true rfl⟩))
(.reject ⟨450, of_decide_eq_true rfl⟩)))
(.reject ⟨352, of_decide_eq_true rfl⟩)))))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.reject ⟨353, of_decide_eq_true rfl⟩))
(.reject ⟨441, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨379, of_decide_eq_true rfl⟩)))
(.reject ⟨759, of_decide_eq_true rfl⟩))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨636, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨83, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨722, of_decide_eq_true rfl⟩))
(.reject ⟨549, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨528, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨495, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.reject ⟨464, of_decide_eq_true rfl⟩))
(.reject ⟨118, of_decide_eq_true rfl⟩))
private theorem checked144 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348546178121501830222474414873600304622228 cert144 = true := by
  decide +kernel
/-- The coverage subtree at node 146; `checked146` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert146 : Certificate 149 1467 991 := (.reject ⟨554, of_decide_eq_true rfl⟩)
private theorem checked146 : Certificate.checkMask projection candidates clauses 580518828225544382503433980394925310037458944 348546183232669050342695361708307628698260 cert146 = true := by
  decide +kernel
/-- The coverage subtree at node 148; `checked148` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert148 : Certificate 149 1467 991 := (.reject ⟨704, of_decide_eq_true rfl⟩)
private theorem checked148 : Certificate.checkMask projection candidates clauses 580518828230736679361968808023455806366679040 3136139327856700084499832517258856487725716 cert148 = true := by
  decide +kernel
/-- The coverage subtree at node 154; `checked154` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert154 : Certificate 149 1467 991 := (.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1067, of_decide_eq_true rfl⟩)
(.accept ⟨1075, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1153, of_decide_eq_true rfl⟩)
(.accept ⟨1165, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1068, of_decide_eq_true rfl⟩)
(.accept ⟨1076, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1154, of_decide_eq_true rfl⟩)
(.accept ⟨1166, of_decide_eq_true rfl⟩)))))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1069, of_decide_eq_true rfl⟩)
(.accept ⟨1077, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1155, of_decide_eq_true rfl⟩)
(.accept ⟨1167, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1070, of_decide_eq_true rfl⟩)
(.accept ⟨1078, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1156, of_decide_eq_true rfl⟩)
(.accept ⟨1168, of_decide_eq_true rfl⟩)))))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.reject ⟨549, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1189, of_decide_eq_true rfl⟩)
(.accept ⟨1205, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1190, of_decide_eq_true rfl⟩)
(.accept ⟨1206, of_decide_eq_true rfl⟩)))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1191, of_decide_eq_true rfl⟩)
(.accept ⟨1207, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1192, of_decide_eq_true rfl⟩)
(.accept ⟨1208, of_decide_eq_true rfl⟩))))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.accept ⟨1079, of_decide_eq_true rfl⟩)
(.accept ⟨1169, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.accept ⟨1080, of_decide_eq_true rfl⟩)
(.accept ⟨1170, of_decide_eq_true rfl⟩)))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.reject ⟨549, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1209, of_decide_eq_true rfl⟩)
(.accept ⟨1210, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨729, of_decide_eq_true rfl⟩)))
(.reject ⟨440, of_decide_eq_true rfl⟩))))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨733, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1071, of_decide_eq_true rfl⟩)
(.accept ⟨1072, of_decide_eq_true rfl⟩))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨731, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1157, of_decide_eq_true rfl⟩)
(.accept ⟨1161, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1158, of_decide_eq_true rfl⟩)
(.accept ⟨1162, of_decide_eq_true rfl⟩))))
(.reject ⟨549, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1193, of_decide_eq_true rfl⟩)
(.accept ⟨1197, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1194, of_decide_eq_true rfl⟩)
(.accept ⟨1198, of_decide_eq_true rfl⟩))))))))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨721, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨225, of_decide_eq_true rfl⟩))
(.reject ⟨450, of_decide_eq_true rfl⟩)))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨555, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨526, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨495, of_decide_eq_true rfl⟩)
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1229, of_decide_eq_true rfl⟩)
(.accept ⟨1255, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1233, of_decide_eq_true rfl⟩)
(.accept ⟨1259, of_decide_eq_true rfl⟩)))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1230, of_decide_eq_true rfl⟩)
(.accept ⟨1256, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1234, of_decide_eq_true rfl⟩)
(.accept ⟨1260, of_decide_eq_true rfl⟩)))))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1301, of_decide_eq_true rfl⟩)
(.accept ⟨1327, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1305, of_decide_eq_true rfl⟩)
(.accept ⟨1331, of_decide_eq_true rfl⟩)))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1302, of_decide_eq_true rfl⟩)
(.accept ⟨1328, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1373, of_decide_eq_true rfl⟩)
(.accept ⟨1405, of_decide_eq_true rfl⟩)))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1306, of_decide_eq_true rfl⟩)
(.accept ⟨1332, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1379, of_decide_eq_true rfl⟩)
(.accept ⟨1409, of_decide_eq_true rfl⟩))))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1263, of_decide_eq_true rfl⟩)
(.accept ⟨1264, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1335, of_decide_eq_true rfl⟩)
(.reject ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1336, of_decide_eq_true rfl⟩)
(.accept ⟨1413, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨729, of_decide_eq_true rfl⟩)))
(.reject ⟨440, of_decide_eq_true rfl⟩))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1231, of_decide_eq_true rfl⟩)
(.accept ⟨1257, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1235, of_decide_eq_true rfl⟩)
(.accept ⟨1261, of_decide_eq_true rfl⟩)))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1303, of_decide_eq_true rfl⟩)
(.accept ⟨1329, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1307, of_decide_eq_true rfl⟩)
(.accept ⟨1333, of_decide_eq_true rfl⟩)))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1374, of_decide_eq_true rfl⟩)
(.accept ⟨1406, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1380, of_decide_eq_true rfl⟩)
(.accept ⟨1410, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1265, of_decide_eq_true rfl⟩)
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1337, of_decide_eq_true rfl⟩)
(.accept ⟨1414, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨729, of_decide_eq_true rfl⟩)))
(.reject ⟨440, of_decide_eq_true rfl⟩))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩)))))
(.reject ⟨191, of_decide_eq_true rfl⟩))))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨733, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1237, of_decide_eq_true rfl⟩)
(.accept ⟨1242, of_decide_eq_true rfl⟩))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1238, of_decide_eq_true rfl⟩)
(.accept ⟨1243, of_decide_eq_true rfl⟩))))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1309, of_decide_eq_true rfl⟩)
(.accept ⟨1314, of_decide_eq_true rfl⟩))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1310, of_decide_eq_true rfl⟩)
(.accept ⟨1385, of_decide_eq_true rfl⟩))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1315, of_decide_eq_true rfl⟩)
(.accept ⟨1390, of_decide_eq_true rfl⟩)))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1239, of_decide_eq_true rfl⟩)
(.accept ⟨1244, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1311, of_decide_eq_true rfl⟩)
(.accept ⟨1316, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1386, of_decide_eq_true rfl⟩)
(.accept ⟨1391, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩)))))
(.reject ⟨191, of_decide_eq_true rfl⟩)))))))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨721, of_decide_eq_true rfl⟩))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨491, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨225, of_decide_eq_true rfl⟩))
(.reject ⟨450, of_decide_eq_true rfl⟩)))
(.reject ⟨169, of_decide_eq_true rfl⟩)))))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨563, of_decide_eq_true rfl⟩))
(.reject ⟨562, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨460, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨461, of_decide_eq_true rfl⟩)
(.split ⟨97, of_decide_eq_true rfl⟩
(.reject ⟨366, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨367, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.reject ⟨463, of_decide_eq_true rfl⟩)
(.split ⟨119, of_decide_eq_true rfl⟩
(.reject ⟨465, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.reject ⟨466, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨495, of_decide_eq_true rfl⟩)
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1376, of_decide_eq_true rfl⟩)
(.accept ⟨1408, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1382, of_decide_eq_true rfl⟩)
(.accept ⟨1412, of_decide_eq_true rfl⟩))
(.reject ⟨298, of_decide_eq_true rfl⟩)))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨636, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨469, of_decide_eq_true rfl⟩))
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨111, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1377, of_decide_eq_true rfl⟩)
(.accept ⟨1383, of_decide_eq_true rfl⟩))
(.reject ⟨113, of_decide_eq_true rfl⟩)))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.accept ⟨1416, of_decide_eq_true rfl⟩)
(.accept ⟨1417, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨729, of_decide_eq_true rfl⟩)))
(.reject ⟨440, of_decide_eq_true rfl⟩))))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨733, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.accept ⟨1387, of_decide_eq_true rfl⟩)
(.accept ⟨1388, of_decide_eq_true rfl⟩))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.split ⟨24, of_decide_eq_true rfl⟩
(.accept ⟨1392, of_decide_eq_true rfl⟩)
(.accept ⟨1393, of_decide_eq_true rfl⟩))))
(.reject ⟨297, of_decide_eq_true rfl⟩))))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨721, of_decide_eq_true rfl⟩))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨491, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨225, of_decide_eq_true rfl⟩))
(.reject ⟨450, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨615, of_decide_eq_true rfl⟩)))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨169, of_decide_eq_true rfl⟩)))))))
(.reject ⟨191, of_decide_eq_true rfl⟩)))
(.reject ⟨468, of_decide_eq_true rfl⟩)))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))))))))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.reject ⟨21, of_decide_eq_true rfl⟩))
private theorem checked154 : Certificate.checkMask projection candidates clauses 583306421380553007254660772807536851554926592 89551526972487462539771681816017906795817620 cert154 = true := by
  decide +kernel
/-- The coverage subtree at node 155; `checked155` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert155 : Certificate 149 1467 991 := (.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨575, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨70, of_decide_eq_true rfl⟩
(.reject ⟨584, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.reject ⟨588, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨107, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1073, of_decide_eq_true rfl⟩)
(.accept ⟨1074, of_decide_eq_true rfl⟩))
(.reject ⟨731, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1159, of_decide_eq_true rfl⟩)
(.accept ⟨1163, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1160, of_decide_eq_true rfl⟩)
(.accept ⟨1164, of_decide_eq_true rfl⟩))))
(.reject ⟨549, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1195, of_decide_eq_true rfl⟩)
(.accept ⟨1199, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1196, of_decide_eq_true rfl⟩)
(.accept ⟨1200, of_decide_eq_true rfl⟩)))))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨495, of_decide_eq_true rfl⟩)
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1240, of_decide_eq_true rfl⟩)
(.accept ⟨1245, of_decide_eq_true rfl⟩))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1241, of_decide_eq_true rfl⟩)
(.accept ⟨1246, of_decide_eq_true rfl⟩))))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1312, of_decide_eq_true rfl⟩)
(.accept ⟨1317, of_decide_eq_true rfl⟩))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1313, of_decide_eq_true rfl⟩)
(.accept ⟨1318, of_decide_eq_true rfl⟩))
(.split ⟨136, of_decide_eq_true rfl⟩
(.accept ⟨1389, of_decide_eq_true rfl⟩)
(.accept ⟨1394, of_decide_eq_true rfl⟩)))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨557, of_decide_eq_true rfl⟩)))))
(.reject ⟨749, of_decide_eq_true rfl⟩)))))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨721, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨589, of_decide_eq_true rfl⟩))
(.reject ⟨450, of_decide_eq_true rfl⟩)))
(.reject ⟨352, of_decide_eq_true rfl⟩)))))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨563, of_decide_eq_true rfl⟩))
(.reject ⟨562, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.reject ⟨461, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.reject ⟨529, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.reject ⟨353, of_decide_eq_true rfl⟩))
(.reject ⟨441, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨379, of_decide_eq_true rfl⟩))
private theorem checked155 : Certificate.checkMask projection candidates clauses 583306421380877525808319199534320007575502848 89551526972162943986113255089234750775241364 cert155 = true := by
  decide +kernel
/-- The coverage subtree at node 153; `checked153` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert153 : Certificate 149 1467 991 := .split ⟨108, of_decide_eq_true rfl⟩ cert154 cert155
private theorem checked153 : Certificate.checkMask projection candidates clauses 583306421380553007254660772807536851554926592 89551526972162943986113255089234750775241364 cert153 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553007254660772807536851554926592 89551526972162943986113255089234750775241364 583306421380877525808319199534320007575502848 89551526972487462539771681816017906795817620 ⟨108, of_decide_eq_true rfl⟩ cert154 cert155 (by decide +kernel) checked154 checked155
/-- The coverage subtree at node 156; `checked156` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert156 : Certificate 149 1467 991 := (.reject ⟨518, of_decide_eq_true rfl⟩)
private theorem checked156 : Certificate.checkMask projection candidates clauses 583306421380553086482823287071874445098876928 89551526972162864757950740824897157231291028 cert156 = true := by
  decide +kernel
/-- The coverage subtree at node 152; `checked152` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert152 : Certificate 149 1467 991 := .split ⟨96, of_decide_eq_true rfl⟩ cert153 cert156
private theorem checked152 : Certificate.checkMask projection candidates clauses 583306421380553007254660772807536851554926592 89551526972162864757950740824897157231291028 cert152 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553007254660772807536851554926592 89551526972162864757950740824897157231291028 583306421380553086482823287071874445098876928 89551526972162943986113255089234750775241364 ⟨96, of_decide_eq_true rfl⟩ cert153 cert156 (by decide +kernel) checked153 checked156
/-- The coverage subtree at node 157; `checked157` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert157 : Certificate 149 1467 991 := (.reject ⟨413, of_decide_eq_true rfl⟩)
private theorem checked157 : Certificate.checkMask projection candidates clauses 583306421380553007254660772807536851555975168 89551526972162864757950740824897157230242452 cert157 = true := by
  decide +kernel
/-- The coverage subtree at node 151; `checked151` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert151 : Certificate 149 1467 991 := .split ⟨20, of_decide_eq_true rfl⟩ cert152 cert157
private theorem checked151 : Certificate.checkMask projection candidates clauses 583306421380553007254660772807536851554926592 89551526972162864757950740824897157230242452 cert151 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553007254660772807536851554926592 89551526972162864757950740824897157230242452 583306421380553007254660772807536851555975168 89551526972162864757950740824897157231291028 ⟨20, of_decide_eq_true rfl⟩ cert152 cert157 (by decide +kernel) checked152 checked157
/-- The coverage subtree at node 158; `checked158` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert158 : Certificate 149 1467 991 := (.reject ⟨302, of_decide_eq_true rfl⟩)
private theorem checked158 : Certificate.checkMask projection candidates clauses 583306421380553007254660772808662751461769216 89551526972162864757950740823771257323399828 cert158 = true := by
  decide +kernel
/-- The coverage subtree at node 150; `checked150` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert150 : Certificate 149 1467 991 := .split ⟨50, of_decide_eq_true rfl⟩ cert151 cert158
private theorem checked150 : Certificate.checkMask projection candidates clauses 583306421380553007254660772807536851554926592 89551526972162864757950740823771257323399828 cert150 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553007254660772807536851554926592 89551526972162864757950740823771257323399828 583306421380553007254660772808662751461769216 89551526972162864757950740824897157230242452 ⟨50, of_decide_eq_true rfl⟩ cert151 cert158 (by decide +kernel) checked151 checked158
/-- The coverage subtree at node 159; `checked159` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert159 : Certificate 149 1467 991 := (.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨759, of_decide_eq_true rfl⟩)
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨34, of_decide_eq_true rfl⟩
(.reject ⟨760, of_decide_eq_true rfl⟩)
(.split ⟨136, of_decide_eq_true rfl⟩
(.reject ⟨765, of_decide_eq_true rfl⟩)
(.split ⟨134, of_decide_eq_true rfl⟩
(.reject ⟨733, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨108, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1201, of_decide_eq_true rfl⟩)
(.accept ⟨1202, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1247, of_decide_eq_true rfl⟩)
(.accept ⟨1248, of_decide_eq_true rfl⟩)))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1319, of_decide_eq_true rfl⟩)
(.reject ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1320, of_decide_eq_true rfl⟩)
(.accept ⟨1395, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨526, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1249, of_decide_eq_true rfl⟩)
(.accept ⟨1321, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.reject ⟨187, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.accept ⟨1396, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩))))))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.reject ⟨21, of_decide_eq_true rfl⟩))
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨575, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨70, of_decide_eq_true rfl⟩
(.reject ⟨584, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.split ⟨107, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1203, of_decide_eq_true rfl⟩)
(.accept ⟨1204, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1251, of_decide_eq_true rfl⟩)
(.accept ⟨1252, of_decide_eq_true rfl⟩)))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1323, of_decide_eq_true rfl⟩)
(.reject ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1324, of_decide_eq_true rfl⟩)
(.accept ⟨1401, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨524, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨526, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1253, of_decide_eq_true rfl⟩)
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1325, of_decide_eq_true rfl⟩)
(.accept ⟨1402, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩))))))))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨523, of_decide_eq_true rfl⟩)))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨589, of_decide_eq_true rfl⟩))
(.reject ⟨352, of_decide_eq_true rfl⟩)))))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨379, of_decide_eq_true rfl⟩)))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨563, of_decide_eq_true rfl⟩))
(.reject ⟨562, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨460, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨461, of_decide_eq_true rfl⟩)
(.split ⟨97, of_decide_eq_true rfl⟩
(.reject ⟨366, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨367, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.reject ⟨463, of_decide_eq_true rfl⟩)
(.split ⟨119, of_decide_eq_true rfl⟩
(.reject ⟨465, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.reject ⟨466, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨108, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.accept ⟨1398, of_decide_eq_true rfl⟩)
(.accept ⟨1399, of_decide_eq_true rfl⟩))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.reject ⟨21, of_decide_eq_true rfl⟩))
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨575, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨24, of_decide_eq_true rfl⟩
(.reject ⟨577, of_decide_eq_true rfl⟩)
(.accept ⟨1403, of_decide_eq_true rfl⟩))))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨379, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨303, of_decide_eq_true rfl⟩))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨615, of_decide_eq_true rfl⟩)))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨514, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩)))))
(.reject ⟨191, of_decide_eq_true rfl⟩)))
(.reject ⟨468, of_decide_eq_true rfl⟩)))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))))))))))))))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨225, of_decide_eq_true rfl⟩))
(.reject ⟨451, of_decide_eq_true rfl⟩))
private theorem checked159 : Certificate.checkMask projection candidates clauses 672509402174675499820803645898130297578848256 348546178040372191807867733177811299478164 cert159 = true := by
  decide +kernel
/-- The coverage subtree at node 149; `checked149` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert149 : Certificate 149 1467 991 := .split ⟨146, of_decide_eq_true rfl⟩ cert150 cert159
private theorem checked149 : Certificate.checkMask projection candidates clauses 583306421380553007254660772807536851554926592 348546178040372191807867733177811299478164 cert149 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553007254660772807536851554926592 348546178040372191807867733177811299478164 672509402174675499820803645898130297578848256 89551526972162864757950740823771257323399828 ⟨146, of_decide_eq_true rfl⟩ cert150 cert159 (by decide +kernel) checked150 checked159
/-- The coverage subtree at node 147; `checked147` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert147 : Certificate 149 1467 991 := .split ⟨141, of_decide_eq_true rfl⟩ cert148 cert149
private theorem checked147 : Certificate.checkMask projection candidates clauses 580518828230736679361968808023455806366679040 348546178040372191807867733177811299478164 cert147 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828230736679361968808023455806366679040 348546178040372191807867733177811299478164 583306421380553007254660772807536851554926592 3136139327856700084499832517258856487725716 ⟨141, of_decide_eq_true rfl⟩ cert148 cert149 (by decide +kernel) checked148 checked149
/-- The coverage subtree at node 145; `checked145` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert145 : Certificate 149 1467 991 := .split ⟨112, of_decide_eq_true rfl⟩ cert146 cert147
private theorem checked145 : Certificate.checkMask projection candidates clauses 580518828225544382503433980394925310037458944 348546178040372191807867733177811299478164 cert145 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225544382503433980394925310037458944 348546178040372191807867733177811299478164 580518828230736679361968808023455806366679040 348546183232669050342695361708307628698260 ⟨112, of_decide_eq_true rfl⟩ cert146 cert147 (by decide +kernel) checked146 checked147
/-- The coverage subtree at node 143; `checked143` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert143 : Certificate 149 1467 991 := .split ⟨106, of_decide_eq_true rfl⟩ cert144 cert145
private theorem checked143 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348546178040372191807867733177811299478164 cert143 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348546178040372191807867733177811299478164 580518828225544382503433980394925310037458944 348546178121501830222474414873600304622228 ⟨106, of_decide_eq_true rfl⟩ cert144 cert145 (by decide +kernel) checked144 checked145
/-- The coverage subtree at node 160; `checked160` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert160 : Certificate 149 1467 991 := (.reject ⟨659, of_decide_eq_true rfl⟩)
private theorem checked160 : Certificate.checkMask projection candidates clauses 580518838859287219144346356943686003275071488 348535544216405912480884502721329056721556 cert160 = true := by
  decide +kernel
/-- The coverage subtree at node 142; `checked142` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert142 : Certificate 149 1467 991 := .split ⟨123, of_decide_eq_true rfl⟩ cert143 cert160
private theorem checked142 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348535544216405912480884502721329056721556 cert142 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348535544216405912480884502721329056721556 580518838859287219144346356943686003275071488 348546178040372191807867733177811299478164 ⟨123, of_decide_eq_true rfl⟩ cert143 cert160 (by decide +kernel) checked143 checked160
/-- The coverage subtree at node 161; `checked161` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert161 : Certificate 149 1467 991 := (.reject ⟨639, of_decide_eq_true rfl⟩)
private theorem checked161 : Certificate.checkMask projection candidates clauses 580518829554691248649935246617036581312659456 348534214988410127565011598914268776376980 cert161 = true := by
  decide +kernel
/-- The coverage subtree at node 141; `checked141` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert141 : Certificate 149 1467 991 := .split ⟨120, of_decide_eq_true rfl⟩ cert142 cert161
private theorem checked141 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348534214988410127565011598914268776376980 cert141 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348534214988410127565011598914268776376980 580518829554691248649935246617036581312659456 348535544216405912480884502721329056721556 ⟨120, of_decide_eq_true rfl⟩ cert142 cert161 (by decide +kernel) checked142 checked161
/-- The coverage subtree at node 162; `checked162` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert162 : Certificate 149 1467 991 := (.reject ⟨546, of_decide_eq_true rfl⟩)
private theorem checked162 : Certificate.checkMask projection candidates clauses 580518828225483535274623025383653468283600896 348534214968127717961359928490321525090964 cert162 = true := by
  decide +kernel
/-- The coverage subtree at node 140; `checked140` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert140 : Certificate 149 1467 991 := .split ⟨104, of_decide_eq_true rfl⟩ cert141 cert162
private theorem checked140 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348534214968127717961359928490321525090964 cert140 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348534214968127717961359928490321525090964 580518828225483535274623025383653468283600896 348534214988410127565011598914268776376980 ⟨104, of_decide_eq_true rfl⟩ cert141 cert162 (by decide +kernel) checked141 checked162
/-- The coverage subtree at node 163; `checked163` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert163 : Certificate 149 1467 991 := (.reject ⟨28, of_decide_eq_true rfl⟩)
private theorem checked163 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032315008 348534214968127717961359928490321525090836 cert163 = true := by
  decide +kernel
/-- The coverage subtree at node 139; `checked139` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert139 : Certificate 149 1467 991 := .split ⟨7, of_decide_eq_true rfl⟩ cert140 cert163
private theorem checked139 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348534214968127717961359928490321525090836 cert139 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348534214968127717961359928490321525090836 580518828225463252865019373713229521032315008 348534214968127717961359928490321525090964 ⟨7, of_decide_eq_true rfl⟩ cert140 cert163 (by decide +kernel) checked140 checked163
/-- The coverage subtree at node 164; `checked164` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert164 : Certificate 149 1467 991 := (.reject ⟨532, of_decide_eq_true rfl⟩)
private theorem checked164 : Certificate.checkMask projection candidates clauses 580518828225463569777669430770579895208116224 348534214967810805311302871139947349289492 cert164 = true := by
  decide +kernel
/-- The coverage subtree at node 138; `checked138` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert138 : Certificate 149 1467 991 := .split ⟨98, of_decide_eq_true rfl⟩ cert139 cert164
private theorem checked138 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805311302871139947349289492 cert138 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805311302871139947349289492 580518828225463569777669430770579895208116224 348534214968127717961359928490321525090836 ⟨98, of_decide_eq_true rfl⟩ cert139 cert164 (by decide +kernel) checked139 checked164
/-- The coverage subtree at node 165; `checked165` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert165 : Certificate 149 1467 991 := (.reject ⟨341, of_decide_eq_true rfl⟩)
private theorem checked165 : Certificate.checkMask projection candidates clauses 580518828225463252865019376019072530246008832 348534214967810805311300565296938135595540 cert165 = true := by
  decide +kernel
/-- The coverage subtree at node 137; `checked137` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert137 : Certificate 149 1467 991 := .split ⟨61, of_decide_eq_true rfl⟩ cert138 cert165
private theorem checked137 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805311300565296938135595540 cert137 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805311300565296938135595540 580518828225463252865019376019072530246008832 348534214967810805311302871139947349289492 ⟨61, of_decide_eq_true rfl⟩ cert138 cert165 (by decide +kernel) checked138 checked165
/-- The coverage subtree at node 166; `checked166` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert166 : Certificate 149 1467 991 := (.reject ⟨266, of_decide_eq_true rfl⟩)
private theorem checked166 : Certificate.checkMask projection candidates clauses 580518828225463252865019964009039879737966592 348534214967810805310710269486579429943828 cert166 = true := by
  decide +kernel
/-- The coverage subtree at node 136; `checked136` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert136 : Certificate 149 1467 991 := .split ⟨69, of_decide_eq_true rfl⟩ cert137 cert166
private theorem checked136 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805310710269486579429943828 cert136 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805310710269486579429943828 580518828225463252865019964009039879737966592 348534214967810805311300565296938135595540 ⟨69, of_decide_eq_true rfl⟩ cert137 cert166 (by decide +kernel) checked137 checked166
/-- The coverage subtree at node 167; `checked167` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert167 : Certificate 149 1467 991 := (.reject ⟨151, of_decide_eq_true rfl⟩)
private theorem checked167 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521569185792 348534214967810805310710269486578893072916 cert167 = true := by
  decide +kernel
/-- The coverage subtree at node 135; `checked135` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert135 : Certificate 149 1467 991 := .split ⟨29, of_decide_eq_true rfl⟩ cert136 cert167
private theorem checked135 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805310710269486578893072916 cert135 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805310710269486578893072916 580518828225463252865019373713229521569185792 348534214967810805310710269486579429943828 ⟨29, of_decide_eq_true rfl⟩ cert136 cert167 (by decide +kernel) checked136 checked167
/-- The coverage subtree at node 168; `checked168` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert168 : Certificate 149 1467 991 := (.reject ⟨37, of_decide_eq_true rfl⟩)
private theorem checked168 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032316928 348534214967810805310710269486578893070868 cert168 = true := by
  decide +kernel
/-- The coverage subtree at node 134; `checked134` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert134 : Certificate 149 1467 991 := .split ⟨11, of_decide_eq_true rfl⟩ cert135 cert168
private theorem checked134 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805310710269486578893070868 cert134 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805310710269486578893070868 580518828225463252865019373713229521032316928 348534214967810805310710269486578893072916 ⟨11, of_decide_eq_true rfl⟩ cert135 cert168 (by decide +kernel) checked135 checked168
/-- The coverage subtree at node 169; `checked169` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert169 : Certificate 149 1467 991 := (.reject ⟨0, of_decide_eq_true rfl⟩)
private theorem checked169 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314884 348534214967810805310710269486578893070864 cert169 = true := by
  decide +kernel
/-- The coverage subtree at node 133; `checked133` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert133 : Certificate 149 1467 991 := .split ⟨2, of_decide_eq_true rfl⟩ cert134 cert169
private theorem checked133 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805310710269486578893070864 cert133 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805310710269486578893070864 580518828225463252865019373713229521032314884 348534214967810805310710269486578893070868 ⟨2, of_decide_eq_true rfl⟩ cert134 cert169 (by decide +kernel) checked134 checked169
/-- The coverage subtree at node 180; `checked180` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert180 : Certificate 149 1467 991 := (.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨981, of_decide_eq_true rfl⟩)
(.accept ⟨997, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1031, of_decide_eq_true rfl⟩)
(.accept ⟨1047, of_decide_eq_true rfl⟩)))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1135, of_decide_eq_true rfl⟩)
(.accept ⟨1143, of_decide_eq_true rfl⟩))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨982, of_decide_eq_true rfl⟩)
(.accept ⟨998, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1032, of_decide_eq_true rfl⟩)
(.accept ⟨1048, of_decide_eq_true rfl⟩)))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1136, of_decide_eq_true rfl⟩)
(.accept ⟨1144, of_decide_eq_true rfl⟩)))))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨985, of_decide_eq_true rfl⟩)
(.accept ⟨1001, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1035, of_decide_eq_true rfl⟩)
(.accept ⟨1051, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨986, of_decide_eq_true rfl⟩)
(.accept ⟨1002, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1036, of_decide_eq_true rfl⟩)
(.accept ⟨1052, of_decide_eq_true rfl⟩))))
(.reject ⟨664, of_decide_eq_true rfl⟩))))
(.reject ⟨658, of_decide_eq_true rfl⟩)))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩))
(.reject ⟨519, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨185, of_decide_eq_true rfl⟩))
(.reject ⟨47, of_decide_eq_true rfl⟩))
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨983, of_decide_eq_true rfl⟩)
(.accept ⟨999, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1033, of_decide_eq_true rfl⟩)
(.accept ⟨1049, of_decide_eq_true rfl⟩)))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1137, of_decide_eq_true rfl⟩)
(.accept ⟨1145, of_decide_eq_true rfl⟩))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨984, of_decide_eq_true rfl⟩)
(.accept ⟨1000, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1034, of_decide_eq_true rfl⟩)
(.accept ⟨1050, of_decide_eq_true rfl⟩)))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1138, of_decide_eq_true rfl⟩)
(.accept ⟨1146, of_decide_eq_true rfl⟩)))))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨989, of_decide_eq_true rfl⟩)
(.accept ⟨1039, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.accept ⟨1139, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨990, of_decide_eq_true rfl⟩)
(.accept ⟨1040, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.accept ⟨1140, of_decide_eq_true rfl⟩))))))
(.reject ⟨39, of_decide_eq_true rfl⟩)))
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨266, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨993, of_decide_eq_true rfl⟩)
(.accept ⟨1043, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.accept ⟨1141, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨994, of_decide_eq_true rfl⟩)
(.accept ⟨1044, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.accept ⟨1142, of_decide_eq_true rfl⟩))))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨373, of_decide_eq_true rfl⟩)))))
(.reject ⟨39, of_decide_eq_true rfl⟩))))
(.reject ⟨511, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨987, of_decide_eq_true rfl⟩)
(.accept ⟨1003, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1037, of_decide_eq_true rfl⟩)
(.accept ⟨1053, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨988, of_decide_eq_true rfl⟩)
(.accept ⟨1004, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1038, of_decide_eq_true rfl⟩)
(.accept ⟨1054, of_decide_eq_true rfl⟩))))
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨991, of_decide_eq_true rfl⟩)
(.accept ⟨1041, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨992, of_decide_eq_true rfl⟩)
(.accept ⟨1042, of_decide_eq_true rfl⟩))))
(.reject ⟨48, of_decide_eq_true rfl⟩))))
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨266, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨995, of_decide_eq_true rfl⟩)
(.accept ⟨1045, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨996, of_decide_eq_true rfl⟩)
(.accept ⟨1046, of_decide_eq_true rfl⟩)))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨373, of_decide_eq_true rfl⟩))))
(.reject ⟨48, of_decide_eq_true rfl⟩)))))
(.reject ⟨664, of_decide_eq_true rfl⟩))))
(.reject ⟨658, of_decide_eq_true rfl⟩))))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨220, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨133, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨354, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1005, of_decide_eq_true rfl⟩)
(.accept ⟨1009, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1055, of_decide_eq_true rfl⟩)
(.accept ⟨1059, of_decide_eq_true rfl⟩)))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1007, of_decide_eq_true rfl⟩)
(.accept ⟨1011, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1057, of_decide_eq_true rfl⟩)
(.accept ⟨1061, of_decide_eq_true rfl⟩))))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1006, of_decide_eq_true rfl⟩)
(.accept ⟨1010, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1056, of_decide_eq_true rfl⟩)
(.accept ⟨1060, of_decide_eq_true rfl⟩)))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨141, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1008, of_decide_eq_true rfl⟩)
(.accept ⟨1012, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1058, of_decide_eq_true rfl⟩)
(.accept ⟨1062, of_decide_eq_true rfl⟩)))))))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1147, of_decide_eq_true rfl⟩)
(.accept ⟨1149, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1148, of_decide_eq_true rfl⟩)
(.accept ⟨1150, of_decide_eq_true rfl⟩)))
(.reject ⟨658, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨1013, of_decide_eq_true rfl⟩)
(.accept ⟨1063, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨1015, of_decide_eq_true rfl⟩)
(.accept ⟨1065, of_decide_eq_true rfl⟩)))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨632, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨1014, of_decide_eq_true rfl⟩)
(.accept ⟨1064, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨141, of_decide_eq_true rfl⟩
(.accept ⟨1016, of_decide_eq_true rfl⟩)
(.accept ⟨1066, of_decide_eq_true rfl⟩))))))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1151, of_decide_eq_true rfl⟩)
(.accept ⟨1152, of_decide_eq_true rfl⟩))
(.reject ⟨658, of_decide_eq_true rfl⟩)))))))
(.reject ⟨519, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨730, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨36, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩))))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨636, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨722, of_decide_eq_true rfl⟩))
(.reject ⟨549, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨528, of_decide_eq_true rfl⟩))
(.reject ⟨128, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨495, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.reject ⟨464, of_decide_eq_true rfl⟩))
(.reject ⟨118, of_decide_eq_true rfl⟩))
private theorem checked180 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 89660405366910651871836077240187352582726192 cert180 = true := by
  decide +kernel
/-- The coverage subtree at node 183; `checked183` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert183 : Certificate 149 1467 991 := (.reject ⟨554, of_decide_eq_true rfl⟩)
private theorem checked183 : Certificate.checkMask projection candidates clauses 580518828225544382503433980394925310171676672 89660405372021898320118812451359653450752560 cert183 = true := by
  decide +kernel
/-- The coverage subtree at node 185; `checked185` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert185 : Certificate 149 1467 991 := (.reject ⟨704, of_decide_eq_true rfl⟩)
private theorem checked185 : Certificate.checkMask projection candidates clauses 580518828230736679361968808023455806500896768 92447998516645929354275949606910202309780016 cert185 = true := by
  decide +kernel
/-- The coverage subtree at node 187; `checked187` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert187 : Certificate 149 1467 991 := (.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1081, of_decide_eq_true rfl⟩)
(.accept ⟨1097, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1171, of_decide_eq_true rfl⟩)
(.accept ⟨1179, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1082, of_decide_eq_true rfl⟩)
(.accept ⟨1098, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1172, of_decide_eq_true rfl⟩)
(.accept ⟨1180, of_decide_eq_true rfl⟩))))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1083, of_decide_eq_true rfl⟩)
(.accept ⟨1099, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1173, of_decide_eq_true rfl⟩)
(.accept ⟨1181, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1084, of_decide_eq_true rfl⟩)
(.accept ⟨1100, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1174, of_decide_eq_true rfl⟩)
(.accept ⟨1182, of_decide_eq_true rfl⟩)))))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1085, of_decide_eq_true rfl⟩)
(.accept ⟨1101, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1086, of_decide_eq_true rfl⟩)
(.accept ⟨1102, of_decide_eq_true rfl⟩)))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1087, of_decide_eq_true rfl⟩)
(.accept ⟨1103, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1088, of_decide_eq_true rfl⟩)
(.accept ⟨1104, of_decide_eq_true rfl⟩))))
(.reject ⟨664, of_decide_eq_true rfl⟩))))
(.reject ⟨658, of_decide_eq_true rfl⟩)))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.reject ⟨549, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1211, of_decide_eq_true rfl⟩)
(.accept ⟨1219, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1212, of_decide_eq_true rfl⟩)
(.accept ⟨1220, of_decide_eq_true rfl⟩)))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1213, of_decide_eq_true rfl⟩)
(.accept ⟨1221, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1214, of_decide_eq_true rfl⟩)
(.accept ⟨1222, of_decide_eq_true rfl⟩))))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨657, of_decide_eq_true rfl⟩))))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨47, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.accept ⟨1089, of_decide_eq_true rfl⟩)
(.accept ⟨1175, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.accept ⟨1090, of_decide_eq_true rfl⟩)
(.accept ⟨1176, of_decide_eq_true rfl⟩)))
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.accept ⟨1093, of_decide_eq_true rfl⟩)
(.accept ⟨1177, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.accept ⟨1094, of_decide_eq_true rfl⟩)
(.accept ⟨1178, of_decide_eq_true rfl⟩)))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨373, of_decide_eq_true rfl⟩))))
(.reject ⟨549, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1215, of_decide_eq_true rfl⟩)
(.accept ⟨1216, of_decide_eq_true rfl⟩))
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1217, of_decide_eq_true rfl⟩)
(.accept ⟨1218, of_decide_eq_true rfl⟩))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨373, of_decide_eq_true rfl⟩))))))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1091, of_decide_eq_true rfl⟩)
(.accept ⟨1092, of_decide_eq_true rfl⟩))
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1095, of_decide_eq_true rfl⟩)
(.accept ⟨1096, of_decide_eq_true rfl⟩))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨373, of_decide_eq_true rfl⟩))))
(.reject ⟨664, of_decide_eq_true rfl⟩))))
(.reject ⟨658, of_decide_eq_true rfl⟩))
(.reject ⟨549, of_decide_eq_true rfl⟩))
(.reject ⟨657, of_decide_eq_true rfl⟩)))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨566, of_decide_eq_true rfl⟩))
(.reject ⟨445, of_decide_eq_true rfl⟩)))
(.reject ⟨48, of_decide_eq_true rfl⟩)))))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨220, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨133, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨354, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨105, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1105, of_decide_eq_true rfl⟩)
(.accept ⟨1109, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1183, of_decide_eq_true rfl⟩)
(.accept ⟨1185, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1106, of_decide_eq_true rfl⟩)
(.accept ⟨1110, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1184, of_decide_eq_true rfl⟩)
(.accept ⟨1186, of_decide_eq_true rfl⟩))))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1107, of_decide_eq_true rfl⟩)
(.accept ⟨1111, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1108, of_decide_eq_true rfl⟩)
(.accept ⟨1112, of_decide_eq_true rfl⟩)))
(.reject ⟨664, of_decide_eq_true rfl⟩))))
(.reject ⟨658, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨65, of_decide_eq_true rfl⟩
(.accept ⟨1113, of_decide_eq_true rfl⟩)
(.accept ⟨1187, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.accept ⟨1114, of_decide_eq_true rfl⟩)
(.accept ⟨1188, of_decide_eq_true rfl⟩)))
(.split ⟨65, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨661, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1115, of_decide_eq_true rfl⟩)
(.accept ⟨1116, of_decide_eq_true rfl⟩))
(.reject ⟨664, of_decide_eq_true rfl⟩))))
(.reject ⟨658, of_decide_eq_true rfl⟩))))))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.reject ⟨549, of_decide_eq_true rfl⟩))
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1223, of_decide_eq_true rfl⟩)
(.accept ⟨1225, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1224, of_decide_eq_true rfl⟩)
(.accept ⟨1226, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1227, of_decide_eq_true rfl⟩)
(.accept ⟨1228, of_decide_eq_true rfl⟩)))))
(.reject ⟨657, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨730, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨36, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨563, of_decide_eq_true rfl⟩))
(.reject ⟨561, of_decide_eq_true rfl⟩))
(.reject ⟨555, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨526, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.reject ⟨461, of_decide_eq_true rfl⟩))
(.reject ⟨128, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
private theorem checked187 : Certificate.checkMask projection candidates clauses 583306421380553007254660772807536851689144320 89660405366829606413344141964350256718029360 cert187 = true := by
  decide +kernel
/-- The coverage subtree at node 189; `checked189` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert189 : Certificate 149 1467 991 := (.reject ⟨495, of_decide_eq_true rfl⟩)
private theorem checked189 : Certificate.checkMask projection candidates clauses 583306421380553012206420929949057951285641216 89660405366829601461583984822829157188641328 cert189 = true := by
  decide +kernel
/-- The coverage subtree at node 191; `checked191` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert191 : Certificate 149 1467 991 := (.reject ⟨119, of_decide_eq_true rfl⟩)
private theorem checked191 : Certificate.checkMask projection candidates clauses 583306421380553012206420929949057951352750080 89660405366829601461584021716317304540635696 cert191 = true := by
  decide +kernel
/-- The coverage subtree at node 196; `checked196` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert196 : Certificate 149 1467 991 := (.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1267, of_decide_eq_true rfl⟩)
(.accept ⟨1339, of_decide_eq_true rfl⟩))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1268, of_decide_eq_true rfl⟩)
(.accept ⟨1340, of_decide_eq_true rfl⟩))))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨537, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨1421, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1269, of_decide_eq_true rfl⟩)
(.accept ⟨1341, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.accept ⟨1422, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩)))))
(.reject ⟨191, of_decide_eq_true rfl⟩))))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨47, of_decide_eq_true rfl⟩))
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1271, of_decide_eq_true rfl⟩)
(.accept ⟨1343, of_decide_eq_true rfl⟩))
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1275, of_decide_eq_true rfl⟩)
(.accept ⟨1347, of_decide_eq_true rfl⟩))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨566, of_decide_eq_true rfl⟩))
(.reject ⟨445, of_decide_eq_true rfl⟩)))))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1272, of_decide_eq_true rfl⟩)
(.accept ⟨1344, of_decide_eq_true rfl⟩))
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1276, of_decide_eq_true rfl⟩)
(.accept ⟨1348, of_decide_eq_true rfl⟩))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨566, of_decide_eq_true rfl⟩))
(.reject ⟨445, of_decide_eq_true rfl⟩)))))))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨537, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨1427, of_decide_eq_true rfl⟩)
(.accept ⟨1433, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨266, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1278, of_decide_eq_true rfl⟩)
(.accept ⟨1350, of_decide_eq_true rfl⟩))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1279, of_decide_eq_true rfl⟩)
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1351, of_decide_eq_true rfl⟩)
(.accept ⟨1437, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨566, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨445, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨373, of_decide_eq_true rfl⟩)))))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1273, of_decide_eq_true rfl⟩)
(.accept ⟨1345, of_decide_eq_true rfl⟩))
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1277, of_decide_eq_true rfl⟩)
(.accept ⟨1349, of_decide_eq_true rfl⟩))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨624, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨566, of_decide_eq_true rfl⟩))
(.reject ⟨445, of_decide_eq_true rfl⟩)))))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨1428, of_decide_eq_true rfl⟩)
(.accept ⟨1434, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨266, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1280, of_decide_eq_true rfl⟩)
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1352, of_decide_eq_true rfl⟩)
(.accept ⟨1438, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨624, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨566, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨445, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨373, of_decide_eq_true rfl⟩)))))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩)))))
(.reject ⟨191, of_decide_eq_true rfl⟩)))))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨354, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1289, of_decide_eq_true rfl⟩)
(.accept ⟨1361, of_decide_eq_true rfl⟩))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1290, of_decide_eq_true rfl⟩)
(.accept ⟨1362, of_decide_eq_true rfl⟩))))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨537, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨1449, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1291, of_decide_eq_true rfl⟩)
(.accept ⟨1363, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.accept ⟨1450, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩)))))
(.reject ⟨191, of_decide_eq_true rfl⟩))))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨730, of_decide_eq_true rfl⟩)))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨44, of_decide_eq_true rfl⟩)))
(.reject ⟨563, of_decide_eq_true rfl⟩))
(.reject ⟨562, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨460, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨461, of_decide_eq_true rfl⟩)
(.split ⟨97, of_decide_eq_true rfl⟩
(.reject ⟨366, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨367, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.reject ⟨463, of_decide_eq_true rfl⟩)
(.split ⟨119, of_decide_eq_true rfl⟩
(.reject ⟨465, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.reject ⟨466, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.accept ⟨1424, of_decide_eq_true rfl⟩)
(.accept ⟨1425, of_decide_eq_true rfl⟩))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨24, of_decide_eq_true rfl⟩
(.accept ⟨1430, of_decide_eq_true rfl⟩)
(.accept ⟨1431, of_decide_eq_true rfl⟩)))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨46, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨47, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.reject ⟨143, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.accept ⟨1435, of_decide_eq_true rfl⟩)
(.accept ⟨1436, of_decide_eq_true rfl⟩))
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.accept ⟨1439, of_decide_eq_true rfl⟩)
(.accept ⟨1440, of_decide_eq_true rfl⟩))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨373, of_decide_eq_true rfl⟩))))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨624, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨566, of_decide_eq_true rfl⟩))
(.reject ⟨445, of_decide_eq_true rfl⟩))))))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨354, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.accept ⟨1452, of_decide_eq_true rfl⟩)
(.accept ⟨1453, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨730, of_decide_eq_true rfl⟩)))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨44, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨615, of_decide_eq_true rfl⟩)))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩)))))
(.reject ⟨191, of_decide_eq_true rfl⟩)))
(.reject ⟨468, of_decide_eq_true rfl⟩)))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))))))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨430, of_decide_eq_true rfl⟩))
(.reject ⟨225, of_decide_eq_true rfl⟩))
(.reject ⟨130, of_decide_eq_true rfl⟩))
private theorem checked196 : Certificate.checkMask projection candidates clauses 583306421380553012206420966842546098771853312 89660416000653567818282220508622181423522352 cert196 = true := by
  decide +kernel
/-- The coverage subtree at node 197; `checked197` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert197 : Certificate 149 1467 991 := (.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1281, of_decide_eq_true rfl⟩)
(.accept ⟨1282, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1353, of_decide_eq_true rfl⟩)
(.reject ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1354, of_decide_eq_true rfl⟩)
(.accept ⟨1441, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1285, of_decide_eq_true rfl⟩)
(.accept ⟨1286, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1357, of_decide_eq_true rfl⟩)
(.reject ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1358, of_decide_eq_true rfl⟩)
(.accept ⟨1445, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1283, of_decide_eq_true rfl⟩)
(.accept ⟨1287, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1355, of_decide_eq_true rfl⟩)
(.accept ⟨1442, of_decide_eq_true rfl⟩))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1359, of_decide_eq_true rfl⟩)
(.accept ⟨1446, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩)))))
(.reject ⟨191, of_decide_eq_true rfl⟩))))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨220, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨133, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨354, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨97, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨82, of_decide_eq_true rfl⟩
(.split ⟨117, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1293, of_decide_eq_true rfl⟩)
(.accept ⟨1365, of_decide_eq_true rfl⟩))
(.reject ⟨494, of_decide_eq_true rfl⟩))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1294, of_decide_eq_true rfl⟩)
(.accept ⟨1366, of_decide_eq_true rfl⟩))))
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨537, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨1455, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨437, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.accept ⟨1297, of_decide_eq_true rfl⟩)
(.accept ⟨1298, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨40, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1369, of_decide_eq_true rfl⟩)
(.reject ⟨537, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨459, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨347, of_decide_eq_true rfl⟩))
(.reject ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨199, of_decide_eq_true rfl⟩))
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨490, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1370, of_decide_eq_true rfl⟩)
(.accept ⟨1459, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨635, of_decide_eq_true rfl⟩))
(.reject ⟨622, of_decide_eq_true rfl⟩))
(.reject ⟨556, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨366, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨1295, of_decide_eq_true rfl⟩)
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.accept ⟨1299, of_decide_eq_true rfl⟩)))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1367, of_decide_eq_true rfl⟩)
(.accept ⟨1456, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨437, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1371, of_decide_eq_true rfl⟩)
(.accept ⟨1460, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨616, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩)))))
(.reject ⟨191, of_decide_eq_true rfl⟩))))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨730, of_decide_eq_true rfl⟩))))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨563, of_decide_eq_true rfl⟩))
(.reject ⟨562, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨460, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨461, of_decide_eq_true rfl⟩)
(.split ⟨97, of_decide_eq_true rfl⟩
(.reject ⟨366, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨367, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.reject ⟨463, of_decide_eq_true rfl⟩)
(.split ⟨119, of_decide_eq_true rfl⟩
(.reject ⟨465, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.reject ⟨466, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨81, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨143, of_decide_eq_true rfl⟩
(.split ⟨85, of_decide_eq_true rfl⟩
(.split ⟨88, of_decide_eq_true rfl⟩
(.split ⟨118, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨30, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1444, of_decide_eq_true rfl⟩)
(.accept ⟨1448, of_decide_eq_true rfl⟩))
(.reject ⟨649, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨636, of_decide_eq_true rfl⟩))
(.reject ⟨456, of_decide_eq_true rfl⟩))
(.reject ⟨443, of_decide_eq_true rfl⟩))
(.reject ⟨469, of_decide_eq_true rfl⟩))
(.reject ⟨220, of_decide_eq_true rfl⟩))
(.reject ⟨139, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨113, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨133, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨354, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨1458, of_decide_eq_true rfl⟩)
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨128, of_decide_eq_true rfl⟩))
(.reject ⟨437, of_decide_eq_true rfl⟩))
(.reject ⟨226, of_decide_eq_true rfl⟩))
(.reject ⟨113, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨24, of_decide_eq_true rfl⟩
(.accept ⟨1462, of_decide_eq_true rfl⟩)
(.accept ⟨1463, of_decide_eq_true rfl⟩))))
(.reject ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨730, of_decide_eq_true rfl⟩))))
(.reject ⟨712, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨26, of_decide_eq_true rfl⟩))
(.reject ⟨615, of_decide_eq_true rfl⟩)))
(.reject ⟨541, of_decide_eq_true rfl⟩)))
(.reject ⟨506, of_decide_eq_true rfl⟩)))))
(.reject ⟨191, of_decide_eq_true rfl⟩)))
(.reject ⟨468, of_decide_eq_true rfl⟩)))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))))))))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨39, of_decide_eq_true rfl⟩))
private theorem checked197 : Certificate.checkMask projection candidates clauses 583306421380553012283792219297882365953048576 89660416000653567740910968053285914242327088 cert197 = true := by
  decide +kernel
/-- The coverage subtree at node 195; `checked195` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert195 : Certificate 149 1467 991 := .split ⟨86, of_decide_eq_true rfl⟩ cert196 cert197
private theorem checked195 : Certificate.checkMask projection candidates clauses 583306421380553012206420966842546098771853312 89660416000653567740910968053285914242327088 cert195 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553012206420966842546098771853312 89660416000653567740910968053285914242327088 583306421380553012283792219297882365953048576 89660416000653567818282220508622181423522352 ⟨86, of_decide_eq_true rfl⟩ cert196 cert197 (by decide +kernel) checked196 checked197
/-- The coverage subtree at node 198; `checked198` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert198 : Certificate 149 1467 991 := (.reject ⟨131, of_decide_eq_true rfl⟩)
private theorem checked198 : Certificate.checkMask projection candidates clauses 583306421380553012206420966842546098771984384 89660416000653567740910968053285914242196016 cert198 = true := by
  decide +kernel
/-- The coverage subtree at node 194; `checked194` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert194 : Certificate 149 1467 991 := .split ⟨17, of_decide_eq_true rfl⟩ cert195 cert198
private theorem checked194 : Certificate.checkMask projection candidates clauses 583306421380553012206420966842546098771853312 89660416000653567740910968053285914242196016 cert194 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553012206420966842546098771853312 89660416000653567740910968053285914242196016 583306421380553012206420966842546098771984384 89660416000653567740910968053285914242327088 ⟨17, of_decide_eq_true rfl⟩ cert195 cert198 (by decide +kernel) checked195 checked198
/-- The coverage subtree at node 199; `checked199` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert199 : Certificate 149 1467 991 := (.reject ⟨496, of_decide_eq_true rfl⟩)
private theorem checked199 : Certificate.checkMask projection candidates clauses 583306432014376978485747950073002581014609920 89660405366829601461583984822829431999439408 cert199 = true := by
  decide +kernel
/-- The coverage subtree at node 193; `checked193` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert193 : Certificate 149 1467 991 := .split ⟨123, of_decide_eq_true rfl⟩ cert194 cert199
private theorem checked193 : Certificate.checkMask projection candidates clauses 583306421380553012206420966842546098771853312 89660405366829601461583984822829431999439408 cert193 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553012206420966842546098771853312 89660405366829601461583984822829431999439408 583306432014376978485747950073002581014609920 89660416000653567740910968053285914242196016 ⟨123, of_decide_eq_true rfl⟩ cert194 cert199 (by decide +kernel) checked194 checked199
/-- The coverage subtree at node 200; `checked200` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert200 : Certificate 149 1467 991 := (.reject ⟨169, of_decide_eq_true rfl⟩)
private theorem checked200 : Certificate.checkMask projection candidates clauses 583306421380553012206420966842546373649760256 89660405366829601461583984822829157121532464 cert200 = true := by
  decide +kernel
/-- The coverage subtree at node 192; `checked192` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert192 : Certificate 149 1467 991 := .split ⟨38, of_decide_eq_true rfl⟩ cert193 cert200
private theorem checked192 : Certificate.checkMask projection candidates clauses 583306421380553012206420966842546098771853312 89660405366829601461583984822829157121532464 cert192 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553012206420966842546098771853312 89660405366829601461583984822829157121532464 583306421380553012206420966842546373649760256 89660405366829601461583984822829431999439408 ⟨38, of_decide_eq_true rfl⟩ cert193 cert200 (by decide +kernel) checked193 checked200
/-- The coverage subtree at node 190; `checked190` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert190 : Certificate 149 1467 991 := .split ⟨65, of_decide_eq_true rfl⟩ cert191 cert192
private theorem checked190 : Certificate.checkMask projection candidates clauses 583306421380553012206420929949057951352750080 89660405366829601461583984822829157121532464 cert190 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553012206420929949057951352750080 89660405366829601461583984822829157121532464 583306421380553012206420966842546098771853312 89660405366829601461584021716317304540635696 ⟨65, of_decide_eq_true rfl⟩ cert191 cert192 (by decide +kernel) checked191 checked192
/-- The coverage subtree at node 188; `checked188` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert188 : Certificate 149 1467 991 := .split ⟨26, of_decide_eq_true rfl⟩ cert189 cert190
private theorem checked188 : Certificate.checkMask projection candidates clauses 583306421380553012206420929949057951285641216 89660405366829601461583984822829157121532464 cert188 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553012206420929949057951285641216 89660405366829601461583984822829157121532464 583306421380553012206420929949057951352750080 89660405366829601461583984822829157188641328 ⟨26, of_decide_eq_true rfl⟩ cert189 cert190 (by decide +kernel) checked189 checked190
/-- The coverage subtree at node 186; `checked186` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert186 : Certificate 149 1467 991 := .split ⟨92, of_decide_eq_true rfl⟩ cert187 cert188
private theorem checked186 : Certificate.checkMask projection candidates clauses 583306421380553007254660772807536851689144320 89660405366829601461583984822829157121532464 cert186 = true := by
  exact Certificate.checkMask_split projection candidates clauses 583306421380553007254660772807536851689144320 89660405366829601461583984822829157121532464 583306421380553012206420929949057951285641216 89660405366829606413344141964350256718029360 ⟨92, of_decide_eq_true rfl⟩ cert187 cert188 (by decide +kernel) checked187 checked188
/-- The coverage subtree at node 184; `checked184` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert184 : Certificate 149 1467 991 := .split ⟨141, of_decide_eq_true rfl⟩ cert185 cert186
private theorem checked184 : Certificate.checkMask projection candidates clauses 580518828230736679361968808023455806500896768 89660405366829601461583984822829157121532464 cert184 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828230736679361968808023455806500896768 89660405366829601461583984822829157121532464 583306421380553007254660772807536851689144320 92447998516645929354275949606910202309780016 ⟨141, of_decide_eq_true rfl⟩ cert185 cert186 (by decide +kernel) checked185 checked186
/-- The coverage subtree at node 182; `checked182` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert182 : Certificate 149 1467 991 := .split ⟨112, of_decide_eq_true rfl⟩ cert183 cert184
private theorem checked182 : Certificate.checkMask projection candidates clauses 580518828225544382503433980394925310171676672 89660405366829601461583984822829157121532464 cert182 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225544382503433980394925310171676672 89660405366829601461583984822829157121532464 580518828230736679361968808023455806500896768 89660405372021898320118812451359653450752560 ⟨112, of_decide_eq_true rfl⟩ cert183 cert184 (by decide +kernel) checked183 checked184
/-- The coverage subtree at node 201; `checked201` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert201 : Certificate 149 1467 991 := (.reject ⟨518, of_decide_eq_true rfl⟩)
private theorem checked201 : Certificate.checkMask projection candidates clauses 580518828225544461731596494659262903715627008 89660405366829522233421470558491563577582128 cert201 = true := by
  decide +kernel
/-- The coverage subtree at node 181; `checked181` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert181 : Certificate 149 1467 991 := .split ⟨96, of_decide_eq_true rfl⟩ cert182 cert201
private theorem checked181 : Certificate.checkMask projection candidates clauses 580518828225544382503433980394925310171676672 89660405366829522233421470558491563577582128 cert181 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225544382503433980394925310171676672 89660405366829522233421470558491563577582128 580518828225544461731596494659262903715627008 89660405366829601461583984822829157121532464 ⟨96, of_decide_eq_true rfl⟩ cert182 cert201 (by decide +kernel) checked182 checked201
/-- The coverage subtree at node 179; `checked179` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert179 : Certificate 149 1467 991 := .split ⟨106, of_decide_eq_true rfl⟩ cert180 cert181
private theorem checked179 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 89660405366829522233421470558491563577582128 cert179 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521166532608 89660405366829522233421470558491563577582128 580518828225544382503433980394925310171676672 89660405366910651871836077240187352582726192 ⟨106, of_decide_eq_true rfl⟩ cert180 cert181 (by decide +kernel) checked180 checked181
/-- The coverage subtree at node 202; `checked202` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert202 : Certificate 149 1467 991 := (.reject ⟨733, of_decide_eq_true rfl⟩)
private theorem checked202 : Certificate.checkMask projection candidates clauses 580605940511395013111665997612732053828665344 89573293080897761986774846658989030915449392 cert202 = true := by
  decide +kernel
/-- The coverage subtree at node 178; `checked178` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert178 : Certificate 149 1467 991 := .split ⟨136, of_decide_eq_true rfl⟩ cert179 cert202
private theorem checked178 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 89573293080897761986774846658989030915449392 cert178 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521166532608 89573293080897761986774846658989030915449392 580605940511395013111665997612732053828665344 89660405366829522233421470558491563577582128 ⟨136, of_decide_eq_true rfl⟩ cert179 cert202 (by decide +kernel) checked179 checked202
/-- The coverage subtree at node 203; `checked203` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert203 : Certificate 149 1467 991 := (.reject ⟨307, of_decide_eq_true rfl⟩)
private theorem checked203 : Certificate.checkMask projection candidates clauses 580518828225463252865019373717733120793903104 89573293080897761986774846654485431288078896 cert203 = true := by
  decide +kernel
/-- The coverage subtree at node 177; `checked177` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert177 : Certificate 149 1467 991 := .split ⟨52, of_decide_eq_true rfl⟩ cert178 cert203
private theorem checked177 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 89573293080897761986774846654485431288078896 cert177 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521166532608 89573293080897761986774846654485431288078896 580518828225463252865019373717733120793903104 89573293080897761986774846658989030915449392 ⟨52, of_decide_eq_true rfl⟩ cert178 cert203 (by decide +kernel) checked178 checked203
/-- The coverage subtree at node 204; `checked204` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert204 : Certificate 149 1467 991 := (.reject ⟨21, of_decide_eq_true rfl⟩)
private theorem checked204 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532640 89573293080897761986774846654485431288078864 cert204 = true := by
  decide +kernel
/-- The coverage subtree at node 176; `checked176` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert176 : Certificate 149 1467 991 := .split ⟨5, of_decide_eq_true rfl⟩ cert177 cert204
private theorem checked176 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 89573293080897761986774846654485431288078864 cert176 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521166532608 89573293080897761986774846654485431288078864 580518828225463252865019373713229521166532640 89573293080897761986774846654485431288078896 ⟨5, of_decide_eq_true rfl⟩ cert177 cert204 (by decide +kernel) checked177 checked204
/-- The coverage subtree at node 205; `checked205` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert205 : Certificate 149 1467 991 := (.reject ⟨584, of_decide_eq_true rfl⟩)
private theorem checked205 : Certificate.checkMask projection candidates clauses 580518828225787771418677800440012677187108864 89573293080573243433116419927702275267502608 cert205 = true := by
  decide +kernel
/-- The coverage subtree at node 175; `checked175` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert175 : Certificate 149 1467 991 := .split ⟨108, of_decide_eq_true rfl⟩ cert176 cert205
private theorem checked175 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 89573293080573243433116419927702275267502608 cert175 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521166532608 89573293080573243433116419927702275267502608 580518828225787771418677800440012677187108864 89573293080897761986774846654485431288078864 ⟨108, of_decide_eq_true rfl⟩ cert176 cert205 (by decide +kernel) checked176 checked205
/-- The coverage subtree at node 206; `checked206` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert206 : Certificate 149 1467 991 := (.reject ⟨413, of_decide_eq_true rfl⟩)
private theorem checked206 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521167581184 89573293080573243433116419927702275266454032 cert206 = true := by
  decide +kernel
/-- The coverage subtree at node 174; `checked174` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert174 : Certificate 149 1467 991 := .split ⟨20, of_decide_eq_true rfl⟩ cert175 cert206
private theorem checked174 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 89573293080573243433116419927702275266454032 cert174 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521166532608 89573293080573243433116419927702275266454032 580518828225463252865019373713229521167581184 89573293080573243433116419927702275267502608 ⟨20, of_decide_eq_true rfl⟩ cert175 cert206 (by decide +kernel) checked175 checked206
/-- The coverage subtree at node 207; `checked207` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert207 : Certificate 149 1467 991 := (.reject ⟨300, of_decide_eq_true rfl⟩)
private theorem checked207 : Certificate.checkMask projection candidates clauses 580518828225463252865019373714355421073375232 89573293080573243433116419926576375359611408 cert207 = true := by
  decide +kernel
/-- The coverage subtree at node 173; `checked173` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert173 : Certificate 149 1467 991 := .split ⟨50, of_decide_eq_true rfl⟩ cert174 cert207
private theorem checked173 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 89573293080573243433116419926576375359611408 cert173 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521166532608 89573293080573243433116419926576375359611408 580518828225463252865019373714355421073375232 89573293080573243433116419927702275266454032 ⟨50, of_decide_eq_true rfl⟩ cert174 cert207 (by decide +kernel) checked174 checked207
/-- The coverage subtree at node 208; `checked208` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert208 : Certificate 149 1467 991 := (.reject ⟨146, of_decide_eq_true rfl⟩)
private theorem checked208 : Certificate.checkMask projection candidates clauses 669721809019585745431162246803822967190454272 370312286450750866973546835982929335689744 cert208 = true := by
  decide +kernel
/-- The coverage subtree at node 172; `checked172` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert172 : Certificate 149 1467 991 := .split ⟨146, of_decide_eq_true rfl⟩ cert173 cert208
private theorem checked172 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 370312286450750866973546835982929335689744 cert172 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521166532608 370312286450750866973546835982929335689744 669721809019585745431162246803822967190454272 89573293080573243433116419926576375359611408 ⟨146, of_decide_eq_true rfl⟩ cert173 cert208 (by decide +kernel) checked173 checked208
/-- The coverage subtree at node 209; `checked209` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert209 : Certificate 149 1467 991 := (.reject ⟨144, of_decide_eq_true rfl⟩)
private theorem checked209 : Certificate.checkMask projection candidates clauses 580540606296946192926681029688105154332065792 348534214967810805311890861107296170156560 cert209 = true := by
  decide +kernel
/-- The coverage subtree at node 171; `checked171` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert171 : Certificate 149 1467 991 := .split ⟨134, of_decide_eq_true rfl⟩ cert172 cert209
private theorem checked171 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 348534214967810805311890861107296170156560 cert171 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521166532608 348534214967810805311890861107296170156560 580540606296946192926681029688105154332065792 370312286450750866973546835982929335689744 ⟨134, of_decide_eq_true rfl⟩ cert172 cert209 (by decide +kernel) checked172 checked209
/-- The coverage subtree at node 210; `checked210` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert210 : Certificate 149 1467 991 := (.reject ⟨142, of_decide_eq_true rfl⟩)
private theorem checked210 : Certificate.checkMask projection candidates clauses 580518828225463252865020554304850238577836032 348534214967810805310710269486578758853136 cert210 = true := by
  decide +kernel
/-- The coverage subtree at node 170; `checked170` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert170 : Certificate 149 1467 991 := .split ⟨70, of_decide_eq_true rfl⟩ cert171 cert210
private theorem checked170 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521166532608 348534214967810805310710269486578758853136 cert170 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521166532608 348534214967810805310710269486578758853136 580518828225463252865020554304850238577836032 348534214967810805311890861107296170156560 ⟨70, of_decide_eq_true rfl⟩ cert171 cert210 (by decide +kernel) checked171 checked210
/-- The coverage subtree at node 132; `checked132` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert132 : Certificate 149 1467 991 := .split ⟨27, of_decide_eq_true rfl⟩ cert133 cert170
private theorem checked132 : Certificate.checkMask projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805310710269486578758853136 cert132 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518828225463252865019373713229521032314880 348534214967810805310710269486578758853136 580518828225463252865019373713229521166532608 348534214967810805310710269486578893070864 ⟨27, of_decide_eq_true rfl⟩ cert133 cert170 (by decide +kernel) checked133 checked170
/-- The coverage subtree at node 130; `checked130` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert130 : Certificate 149 1467 991 := .split ⟨121, of_decide_eq_true rfl⟩ cert131 cert132
private theorem checked130 : Certificate.checkMask projection candidates clauses 580518825567007261295187627905615400471625728 348534214967810805310710269486578758853136 cert130 = true := by
  exact Certificate.checkMask_split projection candidates clauses 580518825567007261295187627905615400471625728 348534214967810805310710269486578758853136 580518828225463252865019373713229521032314880 348536873423802375142456077100699319542288 ⟨121, of_decide_eq_true rfl⟩ cert131 cert132 (by decide +kernel) checked131 checked132
/-- The coverage subtree at node 128; `checked128` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert128 : Certificate 149 1467 991 := .split ⟨145, of_decide_eq_true rfl⟩ cert129 cert130
private theorem checked128 : Certificate.checkMask projection candidates clauses 535917335169946015012116191360318677459664896 348534214967810805310710269486578758853136 cert128 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535917335169946015012116191360318677459664896 348534214967810805310710269486578758853136 580518825567007261295187627905615400471625728 44950024612029057088382146814783301770813968 ⟨145, of_decide_eq_true rfl⟩ cert129 cert130 (by decide +kernel) checked129 checked130
/-- The coverage subtree at node 126; `checked126` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert126 : Certificate 149 1467 991 := .split ⟨139, of_decide_eq_true rfl⟩ cert127 cert128
private theorem checked126 : Certificate.checkMask projection candidates clauses 535220436882491933038943200164298416162603008 348534214967810805310710269486578758853136 cert126 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535220436882491933038943200164298416162603008 348534214967810805310710269486578758853136 535917335169946015012116191360318677459664896 1045432502421892778483701465506840055915024 ⟨139, of_decide_eq_true rfl⟩ cert127 cert128 (by decide +kernel) checked127 checked128
/-- The coverage subtree at node 124; `checked124` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert124 : Certificate 149 1467 991 := .split ⟨19, of_decide_eq_true rfl⟩ cert125 cert126
private theorem checked124 : Certificate.checkMask projection candidates clauses 535220436882491933038943200164298416162078720 348534214967810805310710269486578758853136 cert124 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535220436882491933038943200164298416162078720 348534214967810805310710269486578758853136 535220436882491933038943200164298416162603008 348534214967810805310710269486578759377424 ⟨19, of_decide_eq_true rfl⟩ cert125 cert126 (by decide +kernel) checked125 checked126
/-- The coverage subtree at node 122; `checked122` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert122 : Certificate 149 1467 991 := .split ⟨80, of_decide_eq_true rfl⟩ cert123 cert124
private theorem checked122 : Certificate.checkMask projection candidates clauses 535220436882491933037734274344683786987372544 348534214967810805310710269486578758853136 cert122 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535220436882491933037734274344683786987372544 348534214967810805310710269486578758853136 535220436882491933038943200164298416162078720 348534214967810806519636089101207933559312 ⟨80, of_decide_eq_true rfl⟩ cert123 cert124 (by decide +kernel) checked123 checked124
/-- The coverage subtree at node 211; `checked211` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert211 : Certificate 149 1467 991 := (.reject ⟨391, of_decide_eq_true rfl⟩)
private theorem checked211 : Certificate.checkMask projection candidates clauses 535220436882491933038036505799587444281049088 348534214967810805008478814582921465176592 cert211 = true := by
  decide +kernel
/-- The coverage subtree at node 121; `checked121` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert121 : Certificate 149 1467 991 := .split ⟨78, of_decide_eq_true rfl⟩ cert122 cert211
private theorem checked121 : Certificate.checkMask projection candidates clauses 535220436882491933037734274344683786987372544 348534214967810805008478814582921465176592 cert121 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535220436882491933037734274344683786987372544 348534214967810805008478814582921465176592 535220436882491933038036505799587444281049088 348534214967810805310710269486578758853136 ⟨78, of_decide_eq_true rfl⟩ cert122 cert211 (by decide +kernel) checked122 checked211
/-- The coverage subtree at node 119; `checked119` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert119 : Certificate 149 1467 991 := .split ⟨130, of_decide_eq_true rfl⟩ cert120 cert121
private theorem checked119 : Certificate.checkMask projection candidates clauses 535219075753024249283880420846254059914526720 348534214967810805008478814582921465176592 cert119 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535219075753024249283880420846254059914526720 348534214967810805008478814582921465176592 535220436882491933037734274344683786987372544 349895344435494558862332313012648538022416 ⟨130, of_decide_eq_true rfl⟩ cert120 cert121 (by decide +kernel) checked120 checked121
/-- The coverage subtree at node 212; `checked212` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert212 : Certificate 149 1467 991 := (.reject ⟨360, of_decide_eq_true rfl⟩)
private theorem checked212 : Certificate.checkMask projection candidates clauses 535219075753024249283885143212736929559740416 348534214967810805003756448100051819962896 cert212 = true := by
  decide +kernel
/-- The coverage subtree at node 118; `checked118` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert118 : Certificate 149 1467 991 := .split ⟨72, of_decide_eq_true rfl⟩ cert119 cert212
private theorem checked118 : Certificate.checkMask projection candidates clauses 535219075753024249283880420846254059914526720 348534214967810805003756448100051819962896 cert118 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535219075753024249283880420846254059914526720 348534214967810805003756448100051819962896 535219075753024249283885143212736929559740416 348534214967810805008478814582921465176592 ⟨72, of_decide_eq_true rfl⟩ cert119 cert212 (by decide +kernel) checked119 checked212
/-- The coverage subtree at node 213; `checked213` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert213 : Certificate 149 1467 991 := (.reject ⟨739, of_decide_eq_true rfl⟩)
private theorem checked213 : Certificate.checkMask projection candidates clauses 535567524896751290270466916444264190563057664 85071240769818417260850089921171431952 cert213 = true := by
  decide +kernel
/-- The coverage subtree at node 117; `checked117` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert117 : Certificate 149 1467 991 := .split ⟨138, of_decide_eq_true rfl⟩ cert118 cert213
private theorem checked117 : Certificate.checkMask projection candidates clauses 535219075753024249283880420846254059914526720 85071240769818417260850089921171431952 cert117 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535219075753024249283880420846254059914526720 85071240769818417260850089921171431952 535567524896751290270466916444264190563057664 348534214967810805003756448100051819962896 ⟨138, of_decide_eq_true rfl⟩ cert118 cert213 (by decide +kernel) checked118 checked213
/-- The coverage subtree at node 115; `checked115` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert115 : Certificate 149 1467 991 := .split ⟨67, of_decide_eq_true rfl⟩ cert116 cert117
private theorem checked115 : Certificate.checkMask projection candidates clauses 535219075753024249283880273272301470238113792 85071240769818417260850089921171431952 cert115 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535219075753024249283880273272301470238113792 85071240769818417260850089921171431952 535219075753024249283880420846254059914526720 85071240769818417408424042510847844880 ⟨67, of_decide_eq_true rfl⟩ cert116 cert117 (by decide +kernel) checked116 checked117
/-- The coverage subtree at node 214; `checked214` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert214 : Certificate 149 1467 991 := (.reject ⟨697, of_decide_eq_true rfl⟩)
private theorem checked214 : Certificate.checkMask projection candidates clauses 535219075753673286391197126725867782279266304 85070591732711100407396523609130279440 cert214 = true := by
  decide +kernel
/-- The coverage subtree at node 114; `checked114` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert114 : Certificate 149 1467 991 := .split ⟨109, of_decide_eq_true rfl⟩ cert115 cert214
private theorem checked114 : Certificate.checkMask projection candidates clauses 535219075753024249283880273272301470238113792 85070591732711100407396523609130279440 cert114 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535219075753024249283880273272301470238113792 85070591732711100407396523609130279440 535219075753673286391197126725867782279266304 85071240769818417260850089921171431952 ⟨109, of_decide_eq_true rfl⟩ cert115 cert214 (by decide +kernel) checked115 checked214
/-- The coverage subtree at node 215; `checked215` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert215 : Certificate 149 1467 991 := (.reject ⟨32, of_decide_eq_true rfl⟩)
private theorem checked215 : Certificate.checkMask projection candidates clauses 535219075753024249283880273272301470238114304 85070591732711100407396523609130278928 cert215 = true := by
  decide +kernel
/-- The coverage subtree at node 113; `checked113` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert113 : Certificate 149 1467 991 := .split ⟨9, of_decide_eq_true rfl⟩ cert114 cert215
private theorem checked113 : Certificate.checkMask projection candidates clauses 535219075753024249283880273272301470238113792 85070591732711100407396523609130278928 cert113 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535219075753024249283880273272301470238113792 85070591732711100407396523609130278928 535219075753024249283880273272301470238114304 85070591732711100407396523609130279440 ⟨9, of_decide_eq_true rfl⟩ cert114 cert215 (by decide +kernel) checked114 checked215
/-- The coverage subtree at node 216; `checked216` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert216 : Certificate 149 1467 991 := (.reject ⟨695, of_decide_eq_true rfl⟩)
private theorem checked216 : Certificate.checkMask projection candidates clauses 535219075753024249283880273272301470238121984 85070591732711100407396523609130270736 cert216 = true := by
  decide +kernel
/-- The coverage subtree at node 112; `checked112` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert112 : Certificate 149 1467 991 := .split ⟨13, of_decide_eq_true rfl⟩ cert113 cert216
private theorem checked112 : Certificate.checkMask projection candidates clauses 535219075753024249283880273272301470238113792 85070591732711100407396523609130270736 cert112 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535219075753024249283880273272301470238113792 85070591732711100407396523609130270736 535219075753024249283880273272301470238121984 85070591732711100407396523609130278928 ⟨13, of_decide_eq_true rfl⟩ cert113 cert216 (by decide +kernel) checked113 checked216
/-- The coverage subtree at node 110; `checked110` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert110 : Certificate 149 1467 991 := .split ⟨127, of_decide_eq_true rfl⟩ cert111 cert112
private theorem checked110 : Certificate.checkMask projection candidates clauses 535218905611840788814648541584997754354008064 85070591732711100407396523609130270736 cert110 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218905611840788814648541584997754354008064 85070591732711100407396523609130270736 535219075753024249283880273272301470238113792 255211775193180332139083827325014376464 ⟨127, of_decide_eq_true rfl⟩ cert111 cert112 (by decide +kernel) checked111 checked112
/-- The coverage subtree at node 108; `checked108` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert108 : Certificate 149 1467 991 := .split ⟨102, of_decide_eq_true rfl⟩ cert109 cert110
private theorem checked108 : Certificate.checkMask projection candidates clauses 535218905611835718212247628667391767541186560 85070591732711100407396523609130270736 cert108 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218905611835718212247628667391767541186560 85070591732711100407396523609130270736 535218905611840788814648541584997754354008064 85070596803313501320314129595943092240 ⟨102, of_decide_eq_true rfl⟩ cert109 cert110 (by decide +kernel) checked109 checked110
/-- The coverage subtree at node 106; `checked106` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert106 : Certificate 149 1467 991 := .split ⟨128, of_decide_eq_true rfl⟩ cert107 cert108
private theorem checked106 : Certificate.checkMask projection candidates clauses 535218565329468797273784165292784335772975104 85070591732711100407396523609130270736 cert106 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218565329468797273784165292784335772975104 85070591732711100407396523609130270736 535218905611835718212247628667391767541186560 425352958653649563870771131040898482192 ⟨128, of_decide_eq_true rfl⟩ cert107 cert108 (by decide +kernel) checked107 checked108
/-- The coverage subtree at node 104; `checked104` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert104 : Certificate 149 1467 991 := .split ⟨43, of_decide_eq_true rfl⟩ cert105 cert106
private theorem checked104 : Certificate.checkMask projection candidates clauses 535218565329468797273784165292775539679952896 85070591732711100407396523609130270736 cert104 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218565329468797273784165292775539679952896 85070591732711100407396523609130270736 535218565329468797273784165292784335772975104 85070591732711100407396532405223292944 ⟨43, of_decide_eq_true rfl⟩ cert105 cert106 (by decide +kernel) checked105 checked106
/-- The coverage subtree at node 217; `checked217` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert217 : Certificate 149 1467 991 := (.reject ⟨15, of_decide_eq_true rfl⟩)
private theorem checked217 : Certificate.checkMask projection candidates clauses 535218565329468797273784165292775539679952912 85070591732711100407396523609130270720 cert217 = true := by
  decide +kernel
/-- The coverage subtree at node 103; `checked103` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert103 : Certificate 149 1467 991 := .split ⟨4, of_decide_eq_true rfl⟩ cert104 cert217
private theorem checked103 : Certificate.checkMask projection candidates clauses 535218565329468797273784165292775539679952896 85070591732711100407396523609130270720 cert103 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535218565329468797273784165292775539679952896 85070591732711100407396523609130270720 535218565329468797273784165292775539679952912 85070591732711100407396523609130270736 ⟨4, of_decide_eq_true rfl⟩ cert104 cert217 (by decide +kernel) checked104 checked217
/-- The coverage subtree at node 15; `checked15` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert15 : Certificate 149 1467 991 := .split ⟨129, of_decide_eq_true rfl⟩ cert16 cert103
private theorem checked15 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 85070591732711100407396523609130270720 cert15 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 85070591732711100407396523609130270720 535218565329468797273784165292775539679952896 765635325574588027334145738472666693632 ⟨129, of_decide_eq_true rfl⟩ cert16 cert103 (by decide +kernel) checked16 checked103
/-- The coverage subtree at node 218; `checked218` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert218 : Certificate 149 1467 991 := (.reject ⟨477, of_decide_eq_true rfl⟩)
private theorem checked218 : Certificate.checkMask projection candidates clauses 535217884764734957872737317114321225941778432 85070591730235220328825763059332022272 cert218 = true := by
  decide +kernel
/-- The coverage subtree at node 14; `checked14` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert14 : Certificate 149 1467 991 := .split ⟨91, of_decide_eq_true rfl⟩ cert15 cert218
private theorem checked14 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 85070591730235220328825763059332022272 cert14 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 85070591730235220328825763059332022272 535217884764734957872737317114321225941778432 85070591732711100407396523609130270720 ⟨91, of_decide_eq_true rfl⟩ cert15 cert218 (by decide +kernel) checked15 checked218
/-- The coverage subtree at node 219; `checked219` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert219 : Certificate 149 1467 991 := (.reject ⟨394, of_decide_eq_true rfl⟩)
private theorem checked219 : Certificate.checkMask projection candidates clauses 535217884764734955397461701453367990730883072 85070591730234615865915955744744669184 cert219 = true := by
  decide +kernel
/-- The coverage subtree at node 13; `checked13` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert13 : Certificate 149 1467 991 := .split ⟨79, of_decide_eq_true rfl⟩ cert14 cert219
private theorem checked13 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865915955744744669184 cert13 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865915955744744669184 535217884764734955397461701453367990730883072 85070591730235220328825763059332022272 ⟨79, of_decide_eq_true rfl⟩ cert14 cert219 (by decide +kernel) checked14 checked219
/-- The coverage subtree at node 220; `checked220` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert220 : Certificate 149 1467 991 := (.reject ⟨317, of_decide_eq_true rfl⟩)
private theorem checked220 : Certificate.checkMask projection candidates clauses 535217884764734955396857238615618270181457920 85070591730234615865843898150706741248 cert220 = true := by
  decide +kernel
/-- The coverage subtree at node 12; `checked12` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert12 : Certificate 149 1467 991 := .split ⟨56, of_decide_eq_true rfl⟩ cert13 cert220
private theorem checked12 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843898150706741248 cert12 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843898150706741248 535217884764734955396857238615618270181457920 85070591730234615865915955744744669184 ⟨56, of_decide_eq_true rfl⟩ cert13 cert220 (by decide +kernel) checked13 checked220
/-- The coverage subtree at node 221; `checked221` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert221 : Certificate 149 1467 991 := (.reject ⟨284, of_decide_eq_true rfl⟩)
private theorem checked221 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543701413631885312 85070591730234615865843757413218385920 cert221 = true := by
  decide +kernel
/-- The coverage subtree at node 11; `checked11` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert11 : Certificate 149 1467 991 := .split ⟨47, of_decide_eq_true rfl⟩ cert12 cert221
private theorem checked11 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843757413218385920 cert11 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843757413218385920 535217884764734955396857238543701413631885312 85070591730234615865843898150706741248 ⟨47, of_decide_eq_true rfl⟩ cert12 cert221 (by decide +kernel) checked12 checked221
/-- The coverage subtree at node 222; `checked222` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert222 : Certificate 149 1467 991 := (.reject ⟨276, of_decide_eq_true rfl⟩)
private theorem checked222 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543631044887707648 85070591730234615865843687044474208256 cert222 = true := by
  decide +kernel
/-- The coverage subtree at node 10; `checked10` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert10 : Certificate 149 1467 991 := .split ⟨46, of_decide_eq_true rfl⟩ cert11 cert222
private theorem checked10 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843687044474208256 cert10 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843687044474208256 535217884764734955396857238543631044887707648 85070591730234615865843757413218385920 ⟨46, of_decide_eq_true rfl⟩ cert11 cert222 (by decide +kernel) checked11 checked222
/-- The coverage subtree at node 223; `checked223` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert223 : Certificate 149 1467 991 := (.reject ⟨157, of_decide_eq_true rfl⟩)
private theorem checked223 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560678291013632 85070591730234615865843687042326724608 cert223 = true := by
  decide +kernel
/-- The coverage subtree at node 9; `checked9` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert9 : Certificate 149 1467 991 := .split ⟨31, of_decide_eq_true rfl⟩ cert10 cert223
private theorem checked9 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843687042326724608 cert9 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843687042326724608 535217884764734955396857238543560678291013632 85070591730234615865843687044474208256 ⟨31, of_decide_eq_true rfl⟩ cert10 cert223 (by decide +kernel) checked10 checked223
/-- The coverage subtree at node 224; `checked224` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert224 : Certificate 149 1467 991 := (.reject ⟨108, of_decide_eq_true rfl⟩)
private theorem checked224 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676151918592 85070591730234615865843687042318336000 cert224 = true := by
  decide +kernel
/-- The coverage subtree at node 8; `checked8` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert8 : Certificate 149 1467 991 := .split ⟨23, of_decide_eq_true rfl⟩ cert9 cert224
private theorem checked8 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843687042318336000 cert8 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843687042318336000 535217884764734955396857238543560676151918592 85070591730234615865843687042326724608 ⟨23, of_decide_eq_true rfl⟩ cert9 cert224 (by decide +kernel) checked9 checked224
/-- The coverage subtree at node 226; `checked226` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert226 : Certificate 149 1467 991 := (.reject ⟨72, of_decide_eq_true rfl⟩)
private theorem checked226 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676147724288 85070591730234615865843687592069955584 cert226 = true := by
  decide +kernel
/-- The coverage subtree at node 228; `checked228` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert228 : Certificate 149 1467 991 := (.reject ⟨73, of_decide_eq_true rfl⟩)
private theorem checked228 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543561225903538176 85070591730544100875665032111038922752 cert228 = true := by
  decide +kernel
/-- The coverage subtree at node 230; `checked230` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert230 : Certificate 149 1467 991 := (.reject ⟨74, of_decide_eq_true rfl⟩)
private theorem checked230 : Certificate.checkMask projection candidates clauses 535217884764734955706342248364906294628319232 85070591888690940894372362229402042368 cert230 = true := by
  decide +kernel
/-- The coverage subtree at node 232; `checked232` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert232 : Certificate 149 1467 991 := (.reject ⟨75, of_decide_eq_true rfl⟩)
private theorem checked232 : Certificate.checkMask projection candidates clauses 535217884764735114162667276893581481716219904 85236745229707730349956662924849184768 cert232 = true := by
  decide +kernel
/-- The coverage subtree at node 234; `checked234` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert234 : Certificate 149 1467 991 := (.reject ⟨76, of_decide_eq_true rfl⟩)
private theorem checked234 : Certificate.checkMask projection candidates clauses 535217884930888613635781761006557364251262976 11150457669857041805383724980011223067131904 cert234 = true := by
  decide +kernel
/-- The coverage subtree at node 236; `checked236` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert236 : Certificate 149 1467 991 := (.reject ⟨192, of_decide_eq_true rfl⟩)
private theorem checked236 : Certificate.checkMask projection candidates clauses 546368257530153925206549620142881545004253184 85070591730234615865843689241337397248 cert236 = true := by
  decide +kernel
/-- The coverage subtree at node 238; `checked238` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert238 : Certificate 149 1467 991 := (.reject ⟨193, of_decide_eq_true rfl⟩)
private theorem checked238 : Certificate.checkMask projection candidates clauses 546368257530153925206549620142883744027508736 85070591730237033717482916300663554048 cert238 = true := by
  decide +kernel
/-- The coverage subtree at node 240; `checked240` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert240 : Certificate 149 1467 991 := (.reject ⟨194, of_decide_eq_true rfl⟩)
private theorem checked240 : Certificate.checkMask projection candidates clauses 546368257530153925208967471782113002376921088 85070592997885216094073088539017347072 cert240 = true := by
  decide +kernel
/-- The coverage subtree at node 242; `checked242` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert242 : Certificate 149 1467 991 := (.reject ⟨199, of_decide_eq_true rfl⟩)
private theorem checked242 : Certificate.checkMask projection candidates clauses 546368257530155192859567700011514499080126464 85070591730234615865843688141825769472 cert242 = true := by
  decide +kernel
/-- The coverage subtree at node 244; `checked244` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert244 : Certificate 149 1467 991 := (.reject ⟨420, of_decide_eq_true rfl⟩)
private theorem checked244 : Certificate.checkMask projection candidates clauses 546368257530155192859567700011515598591754240 85070591730234615865843687076673880064 cert244 = true := by
  decide +kernel
/-- The coverage subtree at node 247; `checked247` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert247 : Certificate 149 1467 991 := (.reject ⟨525, of_decide_eq_true rfl⟩)
private theorem checked247 : Certificate.checkMask projection candidates clauses 546368257530155192859567700011515632951492608 85070591730853585885486377179763965952 cert247 = true := by
  decide +kernel
/-- The coverage subtree at node 249; `checked249` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert249 : Certificate 149 1467 991 := (.reject ⟨622, of_decide_eq_true rfl⟩)
private theorem checked249 : Certificate.checkMask projection candidates clauses 546368257530155193478537719654205770401054720 85070591730239451569122145559013228544 cert249 = true := by
  decide +kernel
/-- The coverage subtree at node 251; `checked251` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert251 : Certificate 149 1467 991 := (.reject ⟨634, of_decide_eq_true rfl⟩)
private theorem checked251 : Certificate.checkMask projection candidates clauses 546368257530155193483373422932664287099879424 85402898729180844834069638807384489984 cert251 = true := by
  decide +kernel
/-- The coverage subtree at node 284; `checked284` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert284 : Certificate 149 1467 991 := (.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨79, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨106, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨3, of_decide_eq_true rfl⟩)
(.accept ⟨7, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨11, of_decide_eq_true rfl⟩)
(.accept ⟨15, of_decide_eq_true rfl⟩))))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨99, of_decide_eq_true rfl⟩)
(.accept ⟨103, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨172, of_decide_eq_true rfl⟩)
(.accept ⟨176, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨107, of_decide_eq_true rfl⟩)
(.accept ⟨111, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨180, of_decide_eq_true rfl⟩)
(.accept ⟨184, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨495, of_decide_eq_true rfl⟩))))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.reject ⟨538, of_decide_eq_true rfl⟩)
(.reject ⟨495, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))))))))
(.reject ⟨759, of_decide_eq_true rfl⟩))
(.reject ⟨118, of_decide_eq_true rfl⟩))
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨196, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨526, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.reject ⟨553, of_decide_eq_true rfl⟩)
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨495, of_decide_eq_true rfl⟩)
(.split ⟨112, of_decide_eq_true rfl⟩
(.reject ⟨554, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.reject ⟨566, of_decide_eq_true rfl⟩)
(.split ⟨30, of_decide_eq_true rfl⟩
(.reject ⟨442, of_decide_eq_true rfl⟩)
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨318, of_decide_eq_true rfl⟩)
(.accept ⟨326, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨374, of_decide_eq_true rfl⟩)
(.accept ⟨382, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨330, of_decide_eq_true rfl⟩)
(.accept ⟨334, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨386, of_decide_eq_true rfl⟩)
(.accept ⟨390, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨363, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨613, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨429, of_decide_eq_true rfl⟩)
(.accept ⟨435, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨438, of_decide_eq_true rfl⟩)
(.accept ⟨443, of_decide_eq_true rfl⟩)))))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨117, of_decide_eq_true rfl⟩)))))))))
(.reject ⟨13, of_decide_eq_true rfl⟩))
(.reject ⟨518, of_decide_eq_true rfl⟩))
(.reject ⟨318, of_decide_eq_true rfl⟩))
(.reject ⟨302, of_decide_eq_true rfl⟩))
(.reject ⟨24, of_decide_eq_true rfl⟩))
(.reject ⟨169, of_decide_eq_true rfl⟩))
(.split ⟨34, of_decide_eq_true rfl⟩
(.reject ⟨760, of_decide_eq_true rfl⟩)
(.split ⟨44, of_decide_eq_true rfl⟩
(.reject ⟨761, of_decide_eq_true rfl⟩)
(.split ⟨53, of_decide_eq_true rfl⟩
(.reject ⟨236, of_decide_eq_true rfl⟩)
(.split ⟨20, of_decide_eq_true rfl⟩
(.reject ⟨762, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨322, of_decide_eq_true rfl⟩)
(.accept ⟨378, of_decide_eq_true rfl⟩))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.reject ⟨175, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨454, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨363, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨613, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨432, of_decide_eq_true rfl⟩)
(.reject ⟨451, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨4, of_decide_eq_true rfl⟩
(.reject ⟨451, of_decide_eq_true rfl⟩)
(.split ⟨9, of_decide_eq_true rfl⟩
(.reject ⟨9, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.reject ⟨13, of_decide_eq_true rfl⟩)
(.split ⟨13, of_decide_eq_true rfl⟩
(.reject ⟨32, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨440, of_decide_eq_true rfl⟩)
(.accept ⟨445, of_decide_eq_true rfl⟩))))))))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))))))))))))))))))))))))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨659, of_decide_eq_true rfl⟩))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨393, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨37, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
private theorem checked284 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639620403353113194001127417008630987489312 cert284 = true := by
  decide +kernel
/-- The coverage subtree at node 285; `checked285` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert285 : Certificate 149 1467 991 := (.split ⟨106, of_decide_eq_true rfl⟩
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨79, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨19, of_decide_eq_true rfl⟩)
(.accept ⟨27, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨115, of_decide_eq_true rfl⟩)
(.accept ⟨119, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨188, of_decide_eq_true rfl⟩)
(.accept ⟨192, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨495, of_decide_eq_true rfl⟩))))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.reject ⟨538, of_decide_eq_true rfl⟩)
(.reject ⟨495, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))))))))
(.reject ⟨511, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨23, of_decide_eq_true rfl⟩)
(.accept ⟨31, of_decide_eq_true rfl⟩)))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨496, of_decide_eq_true rfl⟩)))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨359, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨35, of_decide_eq_true rfl⟩)
(.accept ⟨43, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨67, of_decide_eq_true rfl⟩)
(.accept ⟨75, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨51, of_decide_eq_true rfl⟩)
(.accept ⟨59, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨83, of_decide_eq_true rfl⟩)
(.accept ⟨91, of_decide_eq_true rfl⟩)))))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨123, of_decide_eq_true rfl⟩)
(.accept ⟨130, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨144, of_decide_eq_true rfl⟩)
(.accept ⟨151, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨196, of_decide_eq_true rfl⟩)
(.accept ⟨203, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨218, of_decide_eq_true rfl⟩)
(.accept ⟨225, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨137, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨158, of_decide_eq_true rfl⟩)
(.accept ⟨165, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨210, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨232, of_decide_eq_true rfl⟩)
(.accept ⟨239, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨495, of_decide_eq_true rfl⟩))))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.reject ⟨538, of_decide_eq_true rfl⟩)
(.reject ⟨495, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))))))))
(.reject ⟨743, of_decide_eq_true rfl⟩))
(.reject ⟨13, of_decide_eq_true rfl⟩))
(.reject ⟨511, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨318, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨24, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨39, of_decide_eq_true rfl⟩)
(.accept ⟨47, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨71, of_decide_eq_true rfl⟩)
(.accept ⟨79, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨55, of_decide_eq_true rfl⟩)
(.accept ⟨63, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨87, of_decide_eq_true rfl⟩)
(.accept ⟨95, of_decide_eq_true rfl⟩))
(.reject ⟨318, of_decide_eq_true rfl⟩))
(.reject ⟨24, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))))
(.reject ⟨741, of_decide_eq_true rfl⟩))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨496, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨104, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨126, of_decide_eq_true rfl⟩)
(.accept ⟨133, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨147, of_decide_eq_true rfl⟩)
(.accept ⟨154, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨199, of_decide_eq_true rfl⟩)
(.accept ⟨206, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨221, of_decide_eq_true rfl⟩)
(.accept ⟨228, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨381, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨359, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨140, of_decide_eq_true rfl⟩)
(.accept ⟨213, of_decide_eq_true rfl⟩))
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨161, of_decide_eq_true rfl⟩)
(.accept ⟨168, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨235, of_decide_eq_true rfl⟩)
(.accept ⟨242, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨318, of_decide_eq_true rfl⟩))
(.reject ⟨24, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))))
(.reject ⟨538, of_decide_eq_true rfl⟩))))
(.reject ⟨495, of_decide_eq_true rfl⟩)))))))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨42, of_decide_eq_true rfl⟩)
(.split ⟨56, of_decide_eq_true rfl⟩
(.reject ⟨43, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨123, of_decide_eq_true rfl⟩
(.reject ⟨82, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.reject ⟨315, of_decide_eq_true rfl⟩)
(.split ⟨9, of_decide_eq_true rfl⟩
(.reject ⟨9, of_decide_eq_true rfl⟩)
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨10, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.reject ⟨11, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨12, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.reject ⟨13, of_decide_eq_true rfl⟩)
(.split ⟨13, of_decide_eq_true rfl⟩
(.reject ⟨32, of_decide_eq_true rfl⟩)
(.split ⟨20, of_decide_eq_true rfl⟩
(.reject ⟨33, of_decide_eq_true rfl⟩)
(.split ⟨98, of_decide_eq_true rfl⟩
(.reject ⟨138, of_decide_eq_true rfl⟩)
(.split ⟨21, of_decide_eq_true rfl⟩
(.reject ⟨316, of_decide_eq_true rfl⟩)
(.split ⟨38, of_decide_eq_true rfl⟩
(.reject ⟨318, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨66, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.reject ⟨166, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.reject ⟨173, of_decide_eq_true rfl⟩)
(.split ⟨16, of_decide_eq_true rfl⟩
(.split ⟨14, of_decide_eq_true rfl⟩
(.reject ⟨61, of_decide_eq_true rfl⟩)
(.split ⟨15, of_decide_eq_true rfl⟩
(.reject ⟨62, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨174, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨175, of_decide_eq_true rfl⟩)
(.split ⟨75, of_decide_eq_true rfl⟩
(.reject ⟨176, of_decide_eq_true rfl⟩)
(.split ⟨113, of_decide_eq_true rfl⟩
(.reject ⟨178, of_decide_eq_true rfl⟩)
(.split ⟨33, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨319, of_decide_eq_true rfl⟩)
(.split ⟨55, of_decide_eq_true rfl⟩
(.reject ⟨320, of_decide_eq_true rfl⟩)
(.split ⟨36, of_decide_eq_true rfl⟩
(.reject ⟨311, of_decide_eq_true rfl⟩)
(.split ⟨133, of_decide_eq_true rfl⟩
(.reject ⟨312, of_decide_eq_true rfl⟩)
(.split ⟨59, of_decide_eq_true rfl⟩
(.reject ⟨321, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨322, of_decide_eq_true rfl⟩)
(.split ⟨91, of_decide_eq_true rfl⟩
(.reject ⟨323, of_decide_eq_true rfl⟩)
(.split ⟨71, of_decide_eq_true rfl⟩
(.split ⟨109, of_decide_eq_true rfl⟩
(.reject ⟨325, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨368, of_decide_eq_true rfl⟩)
(.split ⟨30, of_decide_eq_true rfl⟩
(.reject ⟨442, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨19, of_decide_eq_true rfl⟩
(.reject ⟨475, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨496, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨214, of_decide_eq_true rfl⟩)
(.reject ⟨538, of_decide_eq_true rfl⟩)))
(.reject ⟨495, of_decide_eq_true rfl⟩))))))))))))
(.reject ⟨324, of_decide_eq_true rfl⟩)))))))))
(.reject ⟨182, of_decide_eq_true rfl⟩))))))))
(.reject ⟨60, of_decide_eq_true rfl⟩))))))))))))))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))))
(.reject ⟨38, of_decide_eq_true rfl⟩))
(.reject ⟨36, of_decide_eq_true rfl⟩)))
(.reject ⟨271, of_decide_eq_true rfl⟩))
(.reject ⟨404, of_decide_eq_true rfl⟩))
(.reject ⟨759, of_decide_eq_true rfl⟩))
(.reject ⟨118, of_decide_eq_true rfl⟩))
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨196, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨526, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.reject ⟨553, of_decide_eq_true rfl⟩)
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨495, of_decide_eq_true rfl⟩)
(.split ⟨112, of_decide_eq_true rfl⟩
(.reject ⟨554, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.reject ⟨566, of_decide_eq_true rfl⟩)
(.split ⟨30, of_decide_eq_true rfl⟩
(.reject ⟨442, of_decide_eq_true rfl⟩)
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨79, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨338, of_decide_eq_true rfl⟩)
(.accept ⟨342, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨394, of_decide_eq_true rfl⟩)
(.accept ⟨398, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨363, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨613, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨448, of_decide_eq_true rfl⟩)
(.accept ⟨451, of_decide_eq_true rfl⟩)))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨117, of_decide_eq_true rfl⟩)))))))))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨657, of_decide_eq_true rfl⟩))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨518, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨383, of_decide_eq_true rfl⟩))
(.reject ⟨302, of_decide_eq_true rfl⟩))
(.reject ⟨169, of_decide_eq_true rfl⟩))
(.reject ⟨146, of_decide_eq_true rfl⟩))
(.reject ⟨396, of_decide_eq_true rfl⟩))
(.reject ⟨359, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨43, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨79, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨346, of_decide_eq_true rfl⟩)
(.accept ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨350, of_decide_eq_true rfl⟩)
(.accept ⟨354, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨362, of_decide_eq_true rfl⟩)
(.accept ⟨366, of_decide_eq_true rfl⟩))))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨402, of_decide_eq_true rfl⟩)
(.accept ⟨414, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨406, of_decide_eq_true rfl⟩)
(.accept ⟨410, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨418, of_decide_eq_true rfl⟩)
(.accept ⟨422, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨489, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨370, of_decide_eq_true rfl⟩)
(.accept ⟨426, of_decide_eq_true rfl⟩))))))
(.reject ⟨594, of_decide_eq_true rfl⟩))
(.reject ⟨558, of_decide_eq_true rfl⟩))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨363, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨613, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨454, of_decide_eq_true rfl⟩)
(.accept ⟨466, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨457, of_decide_eq_true rfl⟩)
(.accept ⟨460, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨469, of_decide_eq_true rfl⟩)
(.accept ⟨472, of_decide_eq_true rfl⟩))))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨489, of_decide_eq_true rfl⟩)
(.accept ⟨475, of_decide_eq_true rfl⟩))))))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨117, of_decide_eq_true rfl⟩)))))))))
(.reject ⟨743, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨657, of_decide_eq_true rfl⟩))
(.reject ⟨13, of_decide_eq_true rfl⟩))
(.reject ⟨518, of_decide_eq_true rfl⟩))
(.reject ⟨395, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨383, of_decide_eq_true rfl⟩))
(.reject ⟨318, of_decide_eq_true rfl⟩))
(.reject ⟨302, of_decide_eq_true rfl⟩))
(.reject ⟨24, of_decide_eq_true rfl⟩))
(.reject ⟨169, of_decide_eq_true rfl⟩))
(.split ⟨79, of_decide_eq_true rfl⟩
(.reject ⟨146, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.reject ⟨395, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨382, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.reject ⟨383, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨301, of_decide_eq_true rfl⟩)
(.split ⟨123, of_decide_eq_true rfl⟩
(.reject ⟨384, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨396, of_decide_eq_true rfl⟩)
(.split ⟨91, of_decide_eq_true rfl⟩
(.reject ⟨397, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.reject ⟨399, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨400, of_decide_eq_true rfl⟩)
(.split ⟨122, of_decide_eq_true rfl⟩
(.reject ⟨401, of_decide_eq_true rfl⟩)
(.split ⟨124, of_decide_eq_true rfl⟩
(.reject ⟨402, of_decide_eq_true rfl⟩)
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨403, of_decide_eq_true rfl⟩)
(.split ⟨3, of_decide_eq_true rfl⟩
(.reject ⟨406, of_decide_eq_true rfl⟩)
(.split ⟨76, of_decide_eq_true rfl⟩
(.split ⟨66, of_decide_eq_true rfl⟩
(.reject ⟨6, of_decide_eq_true rfl⟩)
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.reject ⟨8, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.reject ⟨51, of_decide_eq_true rfl⟩)
(.split ⟨70, of_decide_eq_true rfl⟩
(.split ⟨59, of_decide_eq_true rfl⟩
(.reject ⟨375, of_decide_eq_true rfl⟩)
(.split ⟨95, of_decide_eq_true rfl⟩
(.reject ⟨376, of_decide_eq_true rfl⟩)
(.split ⟨67, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.reject ⟨408, of_decide_eq_true rfl⟩)
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨363, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨4, of_decide_eq_true rfl⟩
(.reject ⟨451, of_decide_eq_true rfl⟩)
(.split ⟨9, of_decide_eq_true rfl⟩
(.reject ⟨9, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.reject ⟨13, of_decide_eq_true rfl⟩)
(.split ⟨13, of_decide_eq_true rfl⟩
(.reject ⟨32, of_decide_eq_true rfl⟩)
(.split ⟨20, of_decide_eq_true rfl⟩
(.reject ⟨33, of_decide_eq_true rfl⟩)
(.split ⟨19, of_decide_eq_true rfl⟩
(.reject ⟨475, of_decide_eq_true rfl⟩)
(.split ⟨0, of_decide_eq_true rfl⟩
(.reject ⟨531, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨536, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.reject ⟨381, of_decide_eq_true rfl⟩)
(.split ⟨75, of_decide_eq_true rfl⟩
(.reject ⟨595, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨368, of_decide_eq_true rfl⟩)
(.split ⟨113, of_decide_eq_true rfl⟩
(.reject ⟨369, of_decide_eq_true rfl⟩)
(.split ⟨119, of_decide_eq_true rfl⟩
(.reject ⟨598, of_decide_eq_true rfl⟩)
(.split ⟨144, of_decide_eq_true rfl⟩
(.reject ⟨599, of_decide_eq_true rfl⟩)
(.split ⟨33, of_decide_eq_true rfl⟩
(.split ⟨34, of_decide_eq_true rfl⟩
(.reject ⟨760, of_decide_eq_true rfl⟩)
(.split ⟨142, of_decide_eq_true rfl⟩
(.reject ⟨170, of_decide_eq_true rfl⟩)
(.split ⟨44, of_decide_eq_true rfl⟩
(.reject ⟨761, of_decide_eq_true rfl⟩)
(.split ⟨53, of_decide_eq_true rfl⟩
(.reject ⟨236, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨461, of_decide_eq_true rfl⟩)
(.reject ⟨405, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨55, of_decide_eq_true rfl⟩
(.split ⟨36, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨392, of_decide_eq_true rfl⟩)
(.accept ⟨476, of_decide_eq_true rfl⟩))
(.reject ⟨371, of_decide_eq_true rfl⟩))
(.reject ⟨310, of_decide_eq_true rfl⟩))
(.reject ⟨318, of_decide_eq_true rfl⟩))
(.reject ⟨24, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))))))
(.reject ⟨604, of_decide_eq_true rfl⟩))))))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))))))))))))))))
(.reject ⟨407, of_decide_eq_true rfl⟩))))
(.reject ⟨374, of_decide_eq_true rfl⟩))))
(.reject ⟨7, of_decide_eq_true rfl⟩)))
(.reject ⟨5, of_decide_eq_true rfl⟩)))))))))))))))))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨42, of_decide_eq_true rfl⟩)
(.split ⟨56, of_decide_eq_true rfl⟩
(.reject ⟨43, of_decide_eq_true rfl⟩)
(.split ⟨123, of_decide_eq_true rfl⟩
(.reject ⟨44, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.reject ⟨315, of_decide_eq_true rfl⟩)
(.split ⟨9, of_decide_eq_true rfl⟩
(.reject ⟨9, of_decide_eq_true rfl⟩)
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨10, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨12, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.reject ⟨13, of_decide_eq_true rfl⟩)
(.split ⟨13, of_decide_eq_true rfl⟩
(.reject ⟨32, of_decide_eq_true rfl⟩)
(.split ⟨20, of_decide_eq_true rfl⟩
(.reject ⟨33, of_decide_eq_true rfl⟩)
(.split ⟨21, of_decide_eq_true rfl⟩
(.reject ⟨316, of_decide_eq_true rfl⟩)
(.split ⟨38, of_decide_eq_true rfl⟩
(.reject ⟨318, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨66, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.reject ⟨166, of_decide_eq_true rfl⟩)
(.split ⟨146, of_decide_eq_true rfl⟩
(.reject ⟨169, of_decide_eq_true rfl⟩)
(.split ⟨79, of_decide_eq_true rfl⟩
(.reject ⟨146, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.reject ⟨173, of_decide_eq_true rfl⟩)
(.split ⟨16, of_decide_eq_true rfl⟩
(.split ⟨14, of_decide_eq_true rfl⟩
(.reject ⟨61, of_decide_eq_true rfl⟩)
(.split ⟨15, of_decide_eq_true rfl⟩
(.reject ⟨62, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨174, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨175, of_decide_eq_true rfl⟩)
(.split ⟨75, of_decide_eq_true rfl⟩
(.reject ⟨176, of_decide_eq_true rfl⟩)
(.split ⟨113, of_decide_eq_true rfl⟩
(.reject ⟨178, of_decide_eq_true rfl⟩)
(.split ⟨33, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨319, of_decide_eq_true rfl⟩)
(.split ⟨55, of_decide_eq_true rfl⟩
(.reject ⟨320, of_decide_eq_true rfl⟩)
(.split ⟨36, of_decide_eq_true rfl⟩
(.reject ⟨311, of_decide_eq_true rfl⟩)
(.split ⟨133, of_decide_eq_true rfl⟩
(.reject ⟨312, of_decide_eq_true rfl⟩)
(.split ⟨59, of_decide_eq_true rfl⟩
(.reject ⟨321, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨322, of_decide_eq_true rfl⟩)
(.split ⟨91, of_decide_eq_true rfl⟩
(.reject ⟨323, of_decide_eq_true rfl⟩)
(.split ⟨71, of_decide_eq_true rfl⟩
(.split ⟨109, of_decide_eq_true rfl⟩
(.reject ⟨325, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.reject ⟨117, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.reject ⟨300, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨368, of_decide_eq_true rfl⟩)
(.split ⟨72, of_decide_eq_true rfl⟩
(.reject ⟨381, of_decide_eq_true rfl⟩)
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨360, of_decide_eq_true rfl⟩)
(.split ⟨122, of_decide_eq_true rfl⟩
(.reject ⟨401, of_decide_eq_true rfl⟩)
(.split ⟨124, of_decide_eq_true rfl⟩
(.reject ⟨402, of_decide_eq_true rfl⟩)
(.split ⟨3, of_decide_eq_true rfl⟩
(.reject ⟨406, of_decide_eq_true rfl⟩)
(.split ⟨76, of_decide_eq_true rfl⟩
(.split ⟨66, of_decide_eq_true rfl⟩
(.reject ⟨6, of_decide_eq_true rfl⟩)
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.reject ⟨8, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.reject ⟨51, of_decide_eq_true rfl⟩)
(.split ⟨70, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.reject ⟨376, of_decide_eq_true rfl⟩)
(.split ⟨67, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.reject ⟨408, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨19, of_decide_eq_true rfl⟩
(.reject ⟨475, of_decide_eq_true rfl⟩)
(.split ⟨0, of_decide_eq_true rfl⟩
(.reject ⟨531, of_decide_eq_true rfl⟩)
(.split ⟨119, of_decide_eq_true rfl⟩
(.reject ⟨598, of_decide_eq_true rfl⟩)
(.split ⟨144, of_decide_eq_true rfl⟩
(.reject ⟨599, of_decide_eq_true rfl⟩)
(.split ⟨34, of_decide_eq_true rfl⟩
(.reject ⟨760, of_decide_eq_true rfl⟩)
(.split ⟨142, of_decide_eq_true rfl⟩
(.reject ⟨170, of_decide_eq_true rfl⟩)
(.split ⟨44, of_decide_eq_true rfl⟩
(.reject ⟨761, of_decide_eq_true rfl⟩)
(.split ⟨53, of_decide_eq_true rfl⟩
(.reject ⟨236, of_decide_eq_true rfl⟩)
(.split ⟨69, of_decide_eq_true rfl⟩
(.accept ⟨462, of_decide_eq_true rfl⟩)
(.accept ⟨463, of_decide_eq_true rfl⟩))))))))))))
(.reject ⟨407, of_decide_eq_true rfl⟩)))
(.reject ⟨374, of_decide_eq_true rfl⟩))))
(.reject ⟨7, of_decide_eq_true rfl⟩)))
(.reject ⟨5, of_decide_eq_true rfl⟩)))))))))))))))
(.reject ⟨324, of_decide_eq_true rfl⟩)))))))))
(.reject ⟨182, of_decide_eq_true rfl⟩))))))))
(.reject ⟨60, of_decide_eq_true rfl⟩))))))))))))))))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨38, of_decide_eq_true rfl⟩))
(.reject ⟨36, of_decide_eq_true rfl⟩))))))))))))))
private theorem checked285 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052304183296 3639620403353113194001127417008630853271584 cert285 = true := by
  decide +kernel
/-- The coverage subtree at node 283; `checked283` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert283 : Certificate 149 1467 991 := .split ⟨27, of_decide_eq_true rfl⟩ cert284 cert285
private theorem checked283 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639620403353113194001127417008630853271584 cert283 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 3639620403353113194001127417008630853271584 546368257862462192429602391158616052304183296 3639620403353113194001127417008630987489312 ⟨27, of_decide_eq_true rfl⟩ cert284 cert285 (by decide +kernel) checked284 checked285
/-- The coverage subtree at node 286; `checked286` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert286 : Certificate 149 1467 991 := (.reject ⟨696, of_decide_eq_true rfl⟩)
private theorem checked286 : Certificate.checkMask projection candidates clauses 546368428003645652898834122845919768054071296 3639450262169652724769395729704914969165856 cert286 = true := by
  decide +kernel
/-- The coverage subtree at node 282; `checked282` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert282 : Certificate 149 1467 991 := .split ⟨127, of_decide_eq_true rfl⟩ cert283 cert286
private theorem checked282 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639450262169652724769395729704914969165856 cert282 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 3639450262169652724769395729704914969165856 546368428003645652898834122845919768054071296 3639620403353113194001127417008630853271584 ⟨127, of_decide_eq_true rfl⟩ cert283 cert286 (by decide +kernel) checked283 checked286
/-- The coverage subtree at node 287; `checked287` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert287 : Certificate 149 1467 991 := (.reject ⟨650, of_decide_eq_true rfl⟩)
private theorem checked287 : Certificate.checkMask projection candidates clauses 546368260520918183999434136966230172730654720 3639447603713661154937649922090794408476704 cert287 = true := by
  decide +kernel
/-- The coverage subtree at node 281; `checked281` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert281 : Certificate 149 1467 991 := .split ⟨121, of_decide_eq_true rfl⟩ cert282 cert287
private theorem checked281 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639447603713661154937649922090794408476704 cert281 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 3639447603713661154937649922090794408476704 546368260520918183999434136966230172730654720 3639450262169652724769395729704914969165856 ⟨121, of_decide_eq_true rfl⟩ cert282 cert287 (by decide +kernel) checked282 checked287
/-- The coverage subtree at node 288; `checked288` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert288 : Certificate 149 1467 991 := (.reject ⟨307, of_decide_eq_true rfl⟩)
private theorem checked288 : Certificate.checkMask projection candidates clauses 546368257862462192429602391163119651797336064 3639447603713661154937649917587194781106208 cert288 = true := by
  decide +kernel
/-- The coverage subtree at node 280; `checked280` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert280 : Certificate 149 1467 991 := .split ⟨52, of_decide_eq_true rfl⟩ cert281 cert288
private theorem checked280 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639447603713661154937649917587194781106208 cert280 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 3639447603713661154937649917587194781106208 546368257862462192429602391163119651797336064 3639447603713661154937649922090794408476704 ⟨52, of_decide_eq_true rfl⟩ cert281 cert288 (by decide +kernel) checked281 checked288
/-- The coverage subtree at node 289; `checked289` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert289 : Certificate 149 1467 991 := (.reject ⟨21, of_decide_eq_true rfl⟩)
private theorem checked289 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965600 3639447603713661154937649917587194781106176 cert289 = true := by
  decide +kernel
/-- The coverage subtree at node 279; `checked279` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert279 : Certificate 149 1467 991 := .split ⟨5, of_decide_eq_true rfl⟩ cert280 cert289
private theorem checked279 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639447603713661154937649917587194781106176 cert279 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 3639447603713661154937649917587194781106176 546368257862462192429602391158616052169965600 3639447603713661154937649917587194781106208 ⟨5, of_decide_eq_true rfl⟩ cert280 cert289 (by decide +kernel) checked280 checked289
/-- The coverage subtree at node 290; `checked290` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert290 : Certificate 149 1467 991 := (.reject ⟨576, of_decide_eq_true rfl⟩)
private theorem checked290 : Certificate.checkMask projection candidates clauses 546368257862786710983260817885399208190541824 3639447603389142601279223190804038760529920 cert290 = true := by
  decide +kernel
/-- The coverage subtree at node 278; `checked278` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert278 : Certificate 149 1467 991 := .split ⟨108, of_decide_eq_true rfl⟩ cert279 cert290
private theorem checked278 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639447603389142601279223190804038760529920 cert278 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 3639447603389142601279223190804038760529920 546368257862786710983260817885399208190541824 3639447603713661154937649917587194781106176 ⟨108, of_decide_eq_true rfl⟩ cert279 cert290 (by decide +kernel) checked279 checked290
/-- The coverage subtree at node 291; `checked291` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert291 : Certificate 149 1467 991 := (.reject ⟨571, of_decide_eq_true rfl⟩)
private theorem checked291 : Certificate.checkMask projection candidates clauses 546368257862624451706431604522007630180253696 3639447603226883324450009827412460750241792 cert291 = true := by
  decide +kernel
/-- The coverage subtree at node 277; `checked277` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert277 : Certificate 149 1467 991 := .split ⟨107, of_decide_eq_true rfl⟩ cert278 cert291
private theorem checked277 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639447603226883324450009827412460750241792 cert277 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 3639447603226883324450009827412460750241792 546368257862624451706431604522007630180253696 3639447603389142601279223190804038760529920 ⟨107, of_decide_eq_true rfl⟩ cert278 cert291 (by decide +kernel) checked278 checked291
/-- The coverage subtree at node 292; `checked292` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert292 : Certificate 149 1467 991 := (.reject ⟨235, of_decide_eq_true rfl⟩)
private theorem checked292 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158624848262987776 3639447603226883324450009827403664657219584 cert292 = true := by
  decide +kernel
/-- The coverage subtree at node 276; `checked276` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert276 : Certificate 149 1467 991 := .split ⟨43, of_decide_eq_true rfl⟩ cert277 cert292
private theorem checked276 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639447603226883324450009827403664657219584 cert276 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 3639447603226883324450009827403664657219584 546368257862462192429602391158624848262987776 3639447603226883324450009827412460750241792 ⟨43, of_decide_eq_true rfl⟩ cert277 cert292 (by decide +kernel) checked277 checked292
/-- The coverage subtree at node 293; `checked293` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert293 : Certificate 149 1467 991 := (.split ⟨67, of_decide_eq_true rfl⟩
(.reject ⟨86, of_decide_eq_true rfl⟩)
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨79, of_decide_eq_true rfl⟩
(.split ⟨102, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨106, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨108, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨27, of_decide_eq_true rfl⟩
(.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨480, of_decide_eq_true rfl⟩)
(.accept ⟨488, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨496, of_decide_eq_true rfl⟩)
(.accept ⟨504, of_decide_eq_true rfl⟩))))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨628, of_decide_eq_true rfl⟩)
(.accept ⟨636, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨729, of_decide_eq_true rfl⟩)
(.accept ⟨737, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨644, of_decide_eq_true rfl⟩)
(.accept ⟨652, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨741, of_decide_eq_true rfl⟩)
(.accept ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨659, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨37, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨508, of_decide_eq_true rfl⟩)
(.accept ⟨534, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨656, of_decide_eq_true rfl⟩)
(.accept ⟨665, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨753, of_decide_eq_true rfl⟩)
(.accept ⟨760, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨546, of_decide_eq_true rfl⟩)
(.accept ⟨558, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨596, of_decide_eq_true rfl⟩)
(.accept ⟨604, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨570, of_decide_eq_true rfl⟩)
(.accept ⟨588, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨612, of_decide_eq_true rfl⟩)
(.accept ⟨620, of_decide_eq_true rfl⟩)))))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨669, of_decide_eq_true rfl⟩)
(.accept ⟨681, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨701, of_decide_eq_true rfl⟩)
(.accept ⟨708, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨764, of_decide_eq_true rfl⟩)
(.accept ⟨776, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨795, of_decide_eq_true rfl⟩)
(.accept ⟨802, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨691, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨715, of_decide_eq_true rfl⟩)
(.accept ⟨722, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨783, of_decide_eq_true rfl⟩)
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨809, of_decide_eq_true rfl⟩)
(.accept ⟨816, of_decide_eq_true rfl⟩)))
(.reject ⟨148, of_decide_eq_true rfl⟩))))))))
(.reject ⟨743, of_decide_eq_true rfl⟩))
(.reject ⟨13, of_decide_eq_true rfl⟩))
(.reject ⟨511, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨515, of_decide_eq_true rfl⟩)
(.accept ⟨538, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨496, of_decide_eq_true rfl⟩))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨359, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨550, of_decide_eq_true rfl⟩)
(.accept ⟨562, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨600, of_decide_eq_true rfl⟩)
(.accept ⟨608, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨574, of_decide_eq_true rfl⟩)
(.accept ⟨592, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨616, of_decide_eq_true rfl⟩)
(.accept ⟨624, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))))
(.reject ⟨741, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨496, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨104, of_decide_eq_true rfl⟩)
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨672, of_decide_eq_true rfl⟩)
(.accept ⟨684, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨704, of_decide_eq_true rfl⟩)
(.accept ⟨711, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨767, of_decide_eq_true rfl⟩)
(.accept ⟨779, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨798, of_decide_eq_true rfl⟩)
(.accept ⟨805, of_decide_eq_true rfl⟩))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨381, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨359, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨694, of_decide_eq_true rfl⟩)
(.accept ⟨786, of_decide_eq_true rfl⟩))
(.reject ⟨489, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨718, of_decide_eq_true rfl⟩)
(.accept ⟨725, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨812, of_decide_eq_true rfl⟩)
(.accept ⟨819, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨164, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))))))))))))
(.reject ⟨501, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨266, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨523, of_decide_eq_true rfl⟩)
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨82, of_decide_eq_true rfl⟩))
(.reject ⟨44, of_decide_eq_true rfl⟩))
(.reject ⟨39, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨527, of_decide_eq_true rfl⟩)
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨496, of_decide_eq_true rfl⟩))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.reject ⟨268, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.reject ⟨534, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨382, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.reject ⟨383, of_decide_eq_true rfl⟩)
(.split ⟨112, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨510, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨268, of_decide_eq_true rfl⟩)
(.accept ⟨581, of_decide_eq_true rfl⟩)))
(.reject ⟨302, of_decide_eq_true rfl⟩)))))
(.reject ⟨741, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨496, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨104, of_decide_eq_true rfl⟩)
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨676, of_decide_eq_true rfl⟩)
(.accept ⟨771, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨703, of_decide_eq_true rfl⟩))))))))))
(.reject ⟨355, of_decide_eq_true rfl⟩)))
(.reject ⟨38, of_decide_eq_true rfl⟩))
(.reject ⟨36, of_decide_eq_true rfl⟩)))))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨328, of_decide_eq_true rfl⟩))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.reject ⟨21, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨85, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨575, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨70, of_decide_eq_true rfl⟩
(.reject ⟨584, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨27, of_decide_eq_true rfl⟩
(.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨484, of_decide_eq_true rfl⟩)
(.accept ⟨492, of_decide_eq_true rfl⟩)))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨500, of_decide_eq_true rfl⟩)))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨632, of_decide_eq_true rfl⟩)
(.accept ⟨640, of_decide_eq_true rfl⟩)))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨648, of_decide_eq_true rfl⟩)))))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨733, of_decide_eq_true rfl⟩)
(.reject ⟨116, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨745, of_decide_eq_true rfl⟩))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨659, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨386, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨37, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
(.split ⟨123, of_decide_eq_true rfl⟩
(.reject ⟨65, of_decide_eq_true rfl⟩)
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨519, of_decide_eq_true rfl⟩)
(.accept ⟨542, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨496, of_decide_eq_true rfl⟩))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨385, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨554, of_decide_eq_true rfl⟩)
(.accept ⟨566, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨385, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨578, of_decide_eq_true rfl⟩)))
(.reject ⟨741, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨496, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨675, of_decide_eq_true rfl⟩)
(.accept ⟨687, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨385, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨697, of_decide_eq_true rfl⟩)))))))
(.reject ⟨500, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨115, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨496, of_decide_eq_true rfl⟩)
(.split ⟨98, of_decide_eq_true rfl⟩
(.reject ⟨742, of_decide_eq_true rfl⟩)
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨770, of_decide_eq_true rfl⟩)
(.reject ⟨116, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨789, of_decide_eq_true rfl⟩)))
(.split ⟨56, of_decide_eq_true rfl⟩
(.reject ⟨40, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨41, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨116, of_decide_eq_true rfl⟩)
(.accept ⟨790, of_decide_eq_true rfl⟩))))))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨266, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨530, of_decide_eq_true rfl⟩)
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨496, of_decide_eq_true rfl⟩))
(.reject ⟨742, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨385, of_decide_eq_true rfl⟩))
(.reject ⟨355, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨268, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨534, of_decide_eq_true rfl⟩)
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨741, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨677, of_decide_eq_true rfl⟩)
(.accept ⟨772, of_decide_eq_true rfl⟩))))))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨385, of_decide_eq_true rfl⟩))
(.reject ⟨355, of_decide_eq_true rfl⟩))
(.reject ⟨23, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨268, of_decide_eq_true rfl⟩))
(.reject ⟨12, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨584, of_decide_eq_true rfl⟩)
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨496, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨701, of_decide_eq_true rfl⟩)
(.accept ⟨791, of_decide_eq_true rfl⟩))))))))))))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))))
(.reject ⟨749, of_decide_eq_true rfl⟩))
(.reject ⟨352, of_decide_eq_true rfl⟩)))))
(.reject ⟨441, of_decide_eq_true rfl⟩))
(.reject ⟨379, of_decide_eq_true rfl⟩)))
(.reject ⟨30, of_decide_eq_true rfl⟩)))
(.reject ⟨759, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨700, of_decide_eq_true rfl⟩))
(.reject ⟨698, of_decide_eq_true rfl⟩))
(.reject ⟨553, of_decide_eq_true rfl⟩))
(.reject ⟨538, of_decide_eq_true rfl⟩))
(.reject ⟨543, of_decide_eq_true rfl⟩))
(.reject ⟨407, of_decide_eq_true rfl⟩))
(.reject ⟨119, of_decide_eq_true rfl⟩)))
private theorem checked293 : Certificate.checkMask projection candidates clauses 546368598144829113368065854533223483938177024 3639107320859962385986546452796232889008128 cert293 = true := by
  decide +kernel
/-- The coverage subtree at node 275; `checked275` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert275 : Certificate 149 1467 991 := .split ⟨128, of_decide_eq_true rfl⟩ cert276 cert293
private theorem checked275 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639107320859962385986546452796232889008128 cert275 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 3639107320859962385986546452796232889008128 546368598144829113368065854533223483938177024 3639447603226883324450009827403664657219584 ⟨128, of_decide_eq_true rfl⟩ cert276 cert293 (by decide +kernel) checked276 checked293
/-- The coverage subtree at node 294; `checked294` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert294 : Certificate 149 1467 991 := (.reject ⟨415, of_decide_eq_true rfl⟩)
private theorem checked294 : Certificate.checkMask projection candidates clauses 546368257862462192430811316978230681344671744 3639107320859962384777620633181603714301952 cert294 = true := by
  decide +kernel
/-- The coverage subtree at node 274; `checked274` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert274 : Certificate 149 1467 991 := .split ⟨80, of_decide_eq_true rfl⟩ cert275 cert294
private theorem checked274 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 3639107320859962384777620633181603714301952 cert274 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 3639107320859962384777620633181603714301952 546368257862462192430811316978230681344671744 3639107320859962385986546452796232889008128 ⟨80, of_decide_eq_true rfl⟩ cert275 cert294 (by decide +kernel) checked275 checked294
/-- The coverage subtree at node 295; `checked295` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert295 : Certificate 149 1467 991 := (.reject ⟨747, of_decide_eq_true rfl⟩)
private theorem checked295 : Certificate.checkMask projection candidates clauses 547065156149916274402775382354636313467027456 2942209033405880411604629437161342417240064 cert295 = true := by
  decide +kernel
/-- The coverage subtree at node 273; `checked273` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert273 : Certificate 149 1467 991 := .split ⟨139, of_decide_eq_true rfl⟩ cert274 cert295
private theorem checked273 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 2942209033405880411604629437161342417240064 cert273 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 2942209033405880411604629437161342417240064 547065156149916274402775382354636313467027456 3639107320859962384777620633181603714301952 ⟨139, of_decide_eq_true rfl⟩ cert274 cert295 (by decide +kernel) checked274 checked295
/-- The coverage subtree at node 296; `checked296` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert296 : Certificate 149 1467 991 := (.reject ⟨620, of_decide_eq_true rfl⟩)
private theorem checked296 : Certificate.checkMask projection candidates clauses 546368257945538942166159633215103993437487104 2942208950329130675047387380673401149718528 cert296 = true := by
  decide +kernel
/-- The coverage subtree at node 272; `checked272` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert272 : Certificate 149 1467 991 := .split ⟨116, of_decide_eq_true rfl⟩ cert273 cert296
private theorem checked272 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 2942208950329130675047387380673401149718528 cert272 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 2942208950329130675047387380673401149718528 546368257945538942166159633215103993437487104 2942209033405880411604629437161342417240064 ⟨116, of_decide_eq_true rfl⟩ cert273 cert296 (by decide +kernel) checked273 checked296
/-- The coverage subtree at node 297; `checked297` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert297 : Certificate 149 1467 991 := (.reject ⟨728, of_decide_eq_true rfl⟩)
private theorem checked297 : Certificate.checkMask projection candidates clauses 546411814005428072552925703108367318501031936 2898652807363250551724075430922134818652160 cert297 = true := by
  decide +kernel
/-- The coverage subtree at node 271; `checked271` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert271 : Certificate 149 1467 991 := .split ⟨135, of_decide_eq_true rfl⟩ cert272 cert297
private theorem checked271 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 2898652807363250551724075430922134818652160 cert271 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 2898652807363250551724075430922134818652160 546411814005428072552925703108367318501031936 2942208950329130675047387380673401149718528 ⟨135, of_decide_eq_true rfl⟩ cert272 cert297 (by decide +kernel) checked272 checked297
/-- The coverage subtree at node 298; `checked298` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert298 : Certificate 149 1467 991 := (.reject ⟨84, of_decide_eq_true rfl⟩)
private theorem checked298 : Certificate.checkMask projection candidates clauses 546368257862464727730802847617419045576376320 2898652807360715250523618972119141412241408 cert298 = true := by
  decide +kernel
/-- The coverage subtree at node 270; `checked270` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert270 : Certificate 149 1467 991 := .split ⟨101, of_decide_eq_true rfl⟩ cert271 cert298
private theorem checked270 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 2898652807360715250523618972119141412241408 cert270 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 2898652807360715250523618972119141412241408 546368257862464727730802847617419045576376320 2898652807363250551724075430922134818652160 ⟨101, of_decide_eq_true rfl⟩ cert271 cert298 (by decide +kernel) checked271 checked298
/-- The coverage subtree at node 299; `checked299` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert299 : Certificate 149 1467 991 := (.reject ⟨726, of_decide_eq_true rfl⟩)
private theorem checked299 : Certificate.checkMask projection candidates clauses 546390035933945132491264047133491685335498752 2876874735877775188861962997243508246708224 cert299 = true := by
  decide +kernel
/-- The coverage subtree at node 269; `checked269` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert269 : Certificate 149 1467 991 := .split ⟨134, of_decide_eq_true rfl⟩ cert270 cert299
private theorem checked269 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 2876874735877775188861962997243508246708224 cert269 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 2876874735877775188861962997243508246708224 546390035933945132491264047133491685335498752 2898652807360715250523618972119141412241408 ⟨134, of_decide_eq_true rfl⟩ cert270 cert299 (by decide +kernel) checked270 checked299
/-- The coverage subtree at node 300; `checked300` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert300 : Certificate 149 1467 991 := (.reject ⟨346, of_decide_eq_true rfl⟩)
private theorem checked300 : Certificate.checkMask projection candidates clauses 546368257862462192429602400381988089024741376 2876874735877775188861953773871471391932416 cert300 = true := by
  decide +kernel
/-- The coverage subtree at node 268; `checked268` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert268 : Certificate 149 1467 991 := .split ⟨63, of_decide_eq_true rfl⟩ cert269 cert300
private theorem checked268 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 2876874735877775188861953773871471391932416 cert268 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 2876874735877775188861953773871471391932416 546368257862462192429602400381988089024741376 2876874735877775188861962997243508246708224 ⟨63, of_decide_eq_true rfl⟩ cert269 cert300 (by decide +kernel) checked269 checked300
/-- The coverage subtree at node 301; `checked301` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert301 : Certificate 149 1467 991 := (.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨43, of_decide_eq_true rfl⟩
(.reject ⟨708, of_decide_eq_true rfl⟩)
(.split ⟨128, of_decide_eq_true rfl⟩
(.reject ⟨235, of_decide_eq_true rfl⟩)
(.split ⟨67, of_decide_eq_true rfl⟩
(.reject ⟨86, of_decide_eq_true rfl⟩)
(.split ⟨26, of_decide_eq_true rfl⟩
(.split ⟨79, of_decide_eq_true rfl⟩
(.split ⟨106, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨102, of_decide_eq_true rfl⟩
(.reject ⟨709, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨127, of_decide_eq_true rfl⟩
(.reject ⟨710, of_decide_eq_true rfl⟩)
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨109, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨108, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨27, of_decide_eq_true rfl⟩
(.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨823, of_decide_eq_true rfl⟩)
(.accept ⟨839, of_decide_eq_true rfl⟩)))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨185, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨827, of_decide_eq_true rfl⟩)
(.accept ⟨843, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨847, of_decide_eq_true rfl⟩)
(.accept ⟨851, of_decide_eq_true rfl⟩)))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨185, of_decide_eq_true rfl⟩))
(.reject ⟨729, of_decide_eq_true rfl⟩))))
(.reject ⟨84, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.accept ⟨831, of_decide_eq_true rfl⟩))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨450, of_decide_eq_true rfl⟩)))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨659, of_decide_eq_true rfl⟩))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨37, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
(.split ⟨70, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨855, of_decide_eq_true rfl⟩)
(.accept ⟨887, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨863, of_decide_eq_true rfl⟩)
(.accept ⟨895, of_decide_eq_true rfl⟩))))
(.reject ⟨705, of_decide_eq_true rfl⟩))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩)))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨185, of_decide_eq_true rfl⟩))
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨859, of_decide_eq_true rfl⟩)
(.accept ⟨871, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨891, of_decide_eq_true rfl⟩)
(.reject ⟨39, of_decide_eq_true rfl⟩)))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨123, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨867, of_decide_eq_true rfl⟩)
(.accept ⟨875, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.split ⟨11, of_decide_eq_true rfl⟩
(.accept ⟨899, of_decide_eq_true rfl⟩)
(.accept ⟨902, of_decide_eq_true rfl⟩))))))
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨266, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨267, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨95, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨705, of_decide_eq_true rfl⟩)
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.accept ⟨879, of_decide_eq_true rfl⟩)
(.accept ⟨883, of_decide_eq_true rfl⟩))
(.reject ⟨749, of_decide_eq_true rfl⟩)))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨646, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.reject ⟨508, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨373, of_decide_eq_true rfl⟩))
(.reject ⟨268, of_decide_eq_true rfl⟩)))))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨906, of_decide_eq_true rfl⟩)
(.accept ⟨914, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨938, of_decide_eq_true rfl⟩)
(.accept ⟨946, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨922, of_decide_eq_true rfl⟩)
(.accept ⟨930, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨954, of_decide_eq_true rfl⟩)
(.accept ⟨962, of_decide_eq_true rfl⟩)))))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨384, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨660, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨910, of_decide_eq_true rfl⟩)
(.accept ⟨942, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨510, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨918, of_decide_eq_true rfl⟩)
(.accept ⟨926, of_decide_eq_true rfl⟩))
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.accept ⟨950, of_decide_eq_true rfl⟩)
(.accept ⟨958, of_decide_eq_true rfl⟩))
(.reject ⟨29, of_decide_eq_true rfl⟩)))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨439, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.accept ⟨934, of_decide_eq_true rfl⟩)
(.accept ⟨966, of_decide_eq_true rfl⟩))
(.reject ⟨440, of_decide_eq_true rfl⟩)))))))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨705, of_decide_eq_true rfl⟩)))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨185, of_decide_eq_true rfl⟩))
(.reject ⟨730, of_decide_eq_true rfl⟩)))
(.reject ⟨84, of_decide_eq_true rfl⟩))
(.reject ⟨144, of_decide_eq_true rfl⟩))
(.reject ⟨142, of_decide_eq_true rfl⟩)))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨85, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨575, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨70, of_decide_eq_true rfl⟩
(.reject ⟨584, of_decide_eq_true rfl⟩)
(.split ⟨27, of_decide_eq_true rfl⟩
(.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨93, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.reject ⟨588, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨107, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.accept ⟨835, of_decide_eq_true rfl⟩))))
(.reject ⟨659, of_decide_eq_true rfl⟩))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨619, of_decide_eq_true rfl⟩)))
(.reject ⟨589, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨450, of_decide_eq_true rfl⟩)))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨386, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨352, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨37, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
(.reject ⟨142, of_decide_eq_true rfl⟩)))))
(.reject ⟨441, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨379, of_decide_eq_true rfl⟩)))
(.reject ⟨30, of_decide_eq_true rfl⟩)))
(.reject ⟨759, of_decide_eq_true rfl⟩))
(.reject ⟨741, of_decide_eq_true rfl⟩))
(.reject ⟨697, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨695, of_decide_eq_true rfl⟩)))
(.reject ⟨536, of_decide_eq_true rfl⟩))
(.reject ⟨357, of_decide_eq_true rfl⟩))
(.reject ⟨345, of_decide_eq_true rfl⟩))
(.reject ⟨348, of_decide_eq_true rfl⟩))
(.reject ⟨17, of_decide_eq_true rfl⟩))
(.reject ⟨115, of_decide_eq_true rfl⟩))
(.reject ⟨495, of_decide_eq_true rfl⟩)))
(.reject ⟨698, of_decide_eq_true rfl⟩))
(.reject ⟨565, of_decide_eq_true rfl⟩))
(.reject ⟨407, of_decide_eq_true rfl⟩))
(.reject ⟨119, of_decide_eq_true rfl⟩)))))
(.reject ⟨513, of_decide_eq_true rfl⟩))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨27, of_decide_eq_true rfl⟩))
(.reject ⟨15, of_decide_eq_true rfl⟩))
private theorem checked301 : Certificate.checkMask projection candidates clauses 546368938427196034306529317907830915706388480 2876194171143933311935027024656607855509504 cert301 = true := by
  decide +kernel
/-- The coverage subtree at node 267; `checked267` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert267 : Certificate 149 1467 991 := .split ⟨129, of_decide_eq_true rfl⟩ cert268 cert301
private theorem checked267 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 2876194171143933311935027024656607855509504 cert267 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 2876194171143933311935027024656607855509504 546368938427196034306529317907830915706388480 2876874735877775188861953773871471391932416 ⟨129, of_decide_eq_true rfl⟩ cert268 cert301 (by decide +kernel) checked268 checked301
/-- The coverage subtree at node 302; `checked302` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert302 : Certificate 149 1467 991 := (.reject ⟨350, of_decide_eq_true rfl⟩)
private theorem checked302 : Certificate.checkMask projection candidates clauses 546368257862462192429602428052104199589068800 2876194171143933311934990131168460436406272 cert302 = true := by
  decide +kernel
/-- The coverage subtree at node 266; `checked266` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert266 : Certificate 149 1467 991 := .split ⟨65, of_decide_eq_true rfl⟩ cert267 cert302
private theorem checked266 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 2876194171143933311934990131168460436406272 cert266 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 2876194171143933311934990131168460436406272 546368257862462192429602428052104199589068800 2876194171143933311935027024656607855509504 ⟨65, of_decide_eq_true rfl⟩ cert267 cert302 (by decide +kernel) checked267 checked302
/-- The coverage subtree at node 303; `checked303` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert303 : Certificate 149 1467 991 := (.reject ⟨750, of_decide_eq_true rfl⟩)
private theorem checked303 : Certificate.checkMask projection candidates clauses 549155851012278520322294355942697097358213120 88601021327605419243025347087415248158720 cert303 = true := by
  decide +kernel
/-- The coverage subtree at node 265; `checked265` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert265 : Certificate 149 1467 991 := .split ⟨141, of_decide_eq_true rfl⟩ cert266 cert303
private theorem checked265 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 88601021327605419243025347087415248158720 cert265 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 88601021327605419243025347087415248158720 549155851012278520322294355942697097358213120 2876194171143933311934990131168460436406272 ⟨141, of_decide_eq_true rfl⟩ cert266 cert303 (by decide +kernel) checked266 checked303
/-- The coverage subtree at node 304; `checked304` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert304 : Certificate 149 1467 991 := (.reject ⟨732, of_decide_eq_true rfl⟩)
private theorem checked304 : Certificate.checkMask projection candidates clauses 546455370148393952676249015058118584832098304 1488735395845172596401447584882586025984 cert304 = true := by
  decide +kernel
/-- The coverage subtree at node 264; `checked264` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert264 : Certificate 149 1467 991 := .split ⟨136, of_decide_eq_true rfl⟩ cert265 cert304
private theorem checked264 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1488735395845172596401447584882586025984 cert264 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1488735395845172596401447584882586025984 546455370148393952676249015058118584832098304 88601021327605419243025347087415248158720 ⟨136, of_decide_eq_true rfl⟩ cert265 cert304 (by decide +kernel) checked265 checked304
/-- The coverage subtree at node 305; `checked305` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert305 : Certificate 149 1467 991 := (.reject ⟨663, of_decide_eq_true rfl⟩)
private theorem checked305 : Certificate.checkMask projection candidates clauses 546368300397758057546910324080441981140992000 1446200099980055288468525758953614999552 cert305 = true := by
  decide +kernel
/-- The coverage subtree at node 263; `checked263` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert263 : Certificate 149 1467 991 := .split ⟨125, of_decide_eq_true rfl⟩ cert264 cert305
private theorem checked263 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200099980055288468525758953614999552 cert263 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200099980055288468525758953614999552 546368300397758057546910324080441981140992000 1488735395845172596401447584882586025984 ⟨125, of_decide_eq_true rfl⟩ cert264 cert305 (by decide +kernel) checked264 checked305
/-- The coverage subtree at node 306; `checked306` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert306 : Certificate 149 1467 991 := (.reject ⟨550, of_decide_eq_true rfl⟩)
private theorem checked306 : Certificate.checkMask projection candidates clauses 546368257862502757248809694499463946672537600 1446200059415236081165184911059112427520 cert306 = true := by
  decide +kernel
/-- The coverage subtree at node 262; `checked262` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert262 : Certificate 149 1467 991 := .split ⟨105, of_decide_eq_true rfl⟩ cert263 cert306
private theorem checked262 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415236081165184911059112427520 cert262 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415236081165184911059112427520 546368257862502757248809694499463946672537600 1446200099980055288468525758953614999552 ⟨105, of_decide_eq_true rfl⟩ cert263 cert306 (by decide +kernel) checked263 checked306
/-- The coverage subtree at node 307; `checked307` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert307 : Certificate 149 1467 991 := (.reject ⟨109, of_decide_eq_true rfl⟩)
private theorem checked307 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052178354176 1446200059415236081165184911059104038912 cert307 = true := by
  decide +kernel
/-- The coverage subtree at node 261; `checked261` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert261 : Certificate 149 1467 991 := .split ⟨23, of_decide_eq_true rfl⟩ cert262 cert307
private theorem checked261 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415236081165184911059104038912 cert261 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415236081165184911059104038912 546368257862462192429602391158616052178354176 1446200059415236081165184911059112427520 ⟨23, of_decide_eq_true rfl⟩ cert262 cert307 (by decide +kernel) checked262 checked307
/-- The coverage subtree at node 308; `checked308` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert308 : Certificate 149 1467 991 := (.reject ⟨69, of_decide_eq_true rfl⟩)
private theorem checked308 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158897527146676224 1446200059415236081165184629584127328256 cert308 = true := by
  decide +kernel
/-- The coverage subtree at node 260; `checked260` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert260 : Certificate 149 1467 991 := .split ⟨48, of_decide_eq_true rfl⟩ cert261 cert308
private theorem checked260 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415236081165184629584127328256 cert260 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415236081165184629584127328256 546368257862462192429602391158897527146676224 1446200059415236081165184911059104038912 ⟨48, of_decide_eq_true rfl⟩ cert261 cert308 (by decide +kernel) checked261 checked308
/-- The coverage subtree at node 309; `checked309` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert309 : Certificate 149 1467 991 := (.reject ⟨436, of_decide_eq_true rfl⟩)
private theorem checked309 : Certificate.checkMask projection candidates clauses 546368257862462192439273797715533085567614976 1446200059415226409758627712550729678848 cert309 = true := by
  decide +kernel
/-- The coverage subtree at node 259; `checked259` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert259 : Certificate 149 1467 991 := .split ⟨83, of_decide_eq_true rfl⟩ cert260 cert309
private theorem checked259 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415226409758627712550729678848 cert259 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415226409758627712550729678848 546368257862462192439273797715533085567614976 1446200059415236081165184629584127328256 ⟨83, of_decide_eq_true rfl⟩ cert260 cert309 (by decide +kernel) checked260 checked309
/-- The coverage subtree at node 310; `checked310` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert310 : Certificate 149 1467 991 := (.reject ⟨284, of_decide_eq_true rfl⟩)
private theorem checked310 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158756789658320896 1446200059415226409758627571813241323520 cert310 = true := by
  decide +kernel
/-- The coverage subtree at node 258; `checked258` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert258 : Certificate 149 1467 991 := .split ⟨47, of_decide_eq_true rfl⟩ cert259 cert310
private theorem checked258 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415226409758627571813241323520 cert258 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415226409758627571813241323520 546368257862462192429602391158756789658320896 1446200059415226409758627712550729678848 ⟨47, of_decide_eq_true rfl⟩ cert259 cert310 (by decide +kernel) checked259 checked310
/-- The coverage subtree at node 311; `checked311` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert311 : Certificate 149 1467 991 := (.reject ⟨112, of_decide_eq_true rfl⟩)
private theorem checked311 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052186742784 1446200059415226409758627571813224546304 cert311 = true := by
  decide +kernel
/-- The coverage subtree at node 257; `checked257` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert257 : Certificate 149 1467 991 := .split ⟨24, of_decide_eq_true rfl⟩ cert258 cert311
private theorem checked257 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415226409758627571813224546304 cert257 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200059415226409758627571813224546304 546368257862462192429602391158616052186742784 1446200059415226409758627571813241323520 ⟨24, of_decide_eq_true rfl⟩ cert258 cert311 (by decide +kernel) checked258 checked311
/-- The coverage subtree at node 312; `checked312` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert312 : Certificate 149 1467 991 := (.reject ⟨80, of_decide_eq_true rfl⟩)
private theorem checked312 : Certificate.checkMask projection candidates clauses 546368257862462193667542430443996327069089792 1446200059413988469719342191538325422080 cert312 = true := by
  decide +kernel
/-- The coverage subtree at node 256; `checked256` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert256 : Certificate 149 1467 991 := .split ⟨90, of_decide_eq_true rfl⟩ cert257 cert312
private theorem checked256 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200059413988469719342191538325422080 cert256 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200059413988469719342191538325422080 546368257862462193667542430443996327069089792 1446200059415226409758627571813224546304 ⟨90, of_decide_eq_true rfl⟩ cert257 cert312 (by decide +kernel) checked257 checked312
/-- The coverage subtree at node 313; `checked313` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert313 : Certificate 149 1467 991 := (.reject ⟨277, of_decide_eq_true rfl⟩)
private theorem checked313 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158686420914143232 1446200059413988469719342121169581244416 cert313 = true := by
  decide +kernel
/-- The coverage subtree at node 255; `checked255` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert255 : Certificate 149 1467 991 := .split ⟨46, of_decide_eq_true rfl⟩ cert256 cert313
private theorem checked255 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200059413988469719342121169581244416 cert255 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200059413988469719342121169581244416 546368257862462192429602391158686420914143232 1446200059413988469719342191538325422080 ⟨46, of_decide_eq_true rfl⟩ cert256 cert313 (by decide +kernel) checked256 checked313
/-- The coverage subtree at node 314; `checked314` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert314 : Certificate 149 1467 991 := (.reject ⟨227, of_decide_eq_true rfl⟩)
private theorem checked314 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158620450216476672 1446200059413988469719342116771534733312 cert314 = true := by
  decide +kernel
/-- The coverage subtree at node 254; `checked254` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert254 : Certificate 149 1467 991 := .split ⟨42, of_decide_eq_true rfl⟩ cert255 cert314
private theorem checked254 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200059413988469719342116771534733312 cert254 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200059413988469719342116771534733312 546368257862462192429602391158620450216476672 1446200059413988469719342121169581244416 ⟨42, of_decide_eq_true rfl⟩ cert255 cert314 (by decide +kernel) checked255 checked314
/-- The coverage subtree at node 315; `checked315` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert315 : Certificate 149 1467 991 := (.reject ⟨159, of_decide_eq_true rfl⟩)
private theorem checked315 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616054317449216 1446200059413988469719342116769387249664 cert315 = true := by
  decide +kernel
/-- The coverage subtree at node 253; `checked253` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert253 : Certificate 149 1467 991 := .split ⟨31, of_decide_eq_true rfl⟩ cert254 cert315
private theorem checked253 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 1446200059413988469719342116769387249664 cert253 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 1446200059413988469719342116769387249664 546368257862462192429602391158616054317449216 1446200059413988469719342116771534733312 ⟨31, of_decide_eq_true rfl⟩ cert254 cert315 (by decide +kernel) checked254 checked315
/-- The coverage subtree at node 316; `checked316` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert316 : Certificate 149 1467 991 := (.split ⟨105, of_decide_eq_true rfl⟩
(.reject ⟨71, of_decide_eq_true rfl⟩)
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨21, of_decide_eq_true rfl⟩
(.reject ⟨97, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨98, of_decide_eq_true rfl⟩)
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨79, of_decide_eq_true rfl⟩
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨493, of_decide_eq_true rfl⟩)
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨549, of_decide_eq_true rfl⟩)
(.split ⟨106, of_decide_eq_true rfl⟩
(.reject ⟨118, of_decide_eq_true rfl⟩)
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨196, of_decide_eq_true rfl⟩)
(.split ⟨110, of_decide_eq_true rfl⟩
(.reject ⟨34, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.reject ⟨553, of_decide_eq_true rfl⟩)
(.split ⟨112, of_decide_eq_true rfl⟩
(.reject ⟨554, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.reject ⟨566, of_decide_eq_true rfl⟩)
(.split ⟨30, of_decide_eq_true rfl⟩
(.reject ⟨442, of_decide_eq_true rfl⟩)
(.split ⟨93, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.split ⟨80, of_decide_eq_true rfl⟩
(.reject ⟨716, of_decide_eq_true rfl⟩)
(.split ⟨19, of_decide_eq_true rfl⟩
(.reject ⟨414, of_decide_eq_true rfl⟩)
(.split ⟨139, of_decide_eq_true rfl⟩
(.reject ⟨415, of_decide_eq_true rfl⟩)
(.split ⟨145, of_decide_eq_true rfl⟩
(.reject ⟨416, of_decide_eq_true rfl⟩)
(.split ⟨121, of_decide_eq_true rfl⟩
(.reject ⟨717, of_decide_eq_true rfl⟩)
(.split ⟨128, of_decide_eq_true rfl⟩
(.reject ⟨650, of_decide_eq_true rfl⟩)
(.split ⟨67, of_decide_eq_true rfl⟩
(.reject ⟨86, of_decide_eq_true rfl⟩)
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨129, of_decide_eq_true rfl⟩
(.reject ⟨543, of_decide_eq_true rfl⟩)
(.split ⟨4, of_decide_eq_true rfl⟩
(.split ⟨6, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨91, of_decide_eq_true rfl⟩
(.split ⟨96, of_decide_eq_true rfl⟩
(.split ⟨43, of_decide_eq_true rfl⟩
(.reject ⟨708, of_decide_eq_true rfl⟩)
(.split ⟨127, of_decide_eq_true rfl⟩
(.reject ⟨710, of_decide_eq_true rfl⟩)
(.split ⟨13, of_decide_eq_true rfl⟩
(.split ⟨9, of_decide_eq_true rfl⟩
(.split ⟨109, of_decide_eq_true rfl⟩
(.split ⟨138, of_decide_eq_true rfl⟩
(.split ⟨27, of_decide_eq_true rfl⟩
(.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨108, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨23, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1232, of_decide_eq_true rfl⟩)
(.accept ⟨1258, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1236, of_decide_eq_true rfl⟩)
(.accept ⟨1262, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1266, of_decide_eq_true rfl⟩)
(.reject ⟨729, of_decide_eq_true rfl⟩)))
(.reject ⟨440, of_decide_eq_true rfl⟩))))
(.reject ⟨109, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨426, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨46, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1304, of_decide_eq_true rfl⟩)
(.accept ⟨1330, of_decide_eq_true rfl⟩)))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1308, of_decide_eq_true rfl⟩)
(.accept ⟨1334, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1338, of_decide_eq_true rfl⟩)
(.reject ⟨729, of_decide_eq_true rfl⟩)))
(.reject ⟨440, of_decide_eq_true rfl⟩))))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨15, of_decide_eq_true rfl⟩
(.reject ⟨31, of_decide_eq_true rfl⟩)
(.split ⟨14, of_decide_eq_true rfl⟩
(.reject ⟨56, of_decide_eq_true rfl⟩)
(.split ⟨144, of_decide_eq_true rfl⟩
(.reject ⟨88, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨47, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨363, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨544, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1375, of_decide_eq_true rfl⟩)
(.accept ⟨1381, of_decide_eq_true rfl⟩))
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1407, of_decide_eq_true rfl⟩)
(.accept ⟨1411, of_decide_eq_true rfl⟩)))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨16, of_decide_eq_true rfl⟩
(.reject ⟨57, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1415, of_decide_eq_true rfl⟩)
(.reject ⟨729, of_decide_eq_true rfl⟩))))
(.reject ⟨440, of_decide_eq_true rfl⟩)))))
(.reject ⟨615, of_decide_eq_true rfl⟩)))))
(.reject ⟨283, of_decide_eq_true rfl⟩))))))
(.reject ⟨336, of_decide_eq_true rfl⟩))))))))
(.reject ⟨305, of_decide_eq_true rfl⟩))
(.reject ⟨272, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨733, of_decide_eq_true rfl⟩))
(.reject ⟨84, of_decide_eq_true rfl⟩))
(.reject ⟨491, of_decide_eq_true rfl⟩))
(.reject ⟨413, of_decide_eq_true rfl⟩))
(.reject ⟨302, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨34, of_decide_eq_true rfl⟩
(.reject ⟨760, of_decide_eq_true rfl⟩)
(.split ⟨44, of_decide_eq_true rfl⟩
(.reject ⟨761, of_decide_eq_true rfl⟩)
(.split ⟨53, of_decide_eq_true rfl⟩
(.reject ⟨236, of_decide_eq_true rfl⟩)
(.split ⟨20, of_decide_eq_true rfl⟩
(.reject ⟨762, of_decide_eq_true rfl⟩)
(.split ⟨136, of_decide_eq_true rfl⟩
(.reject ⟨765, of_decide_eq_true rfl⟩)
(.split ⟨134, of_decide_eq_true rfl⟩
(.reject ⟨733, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1250, of_decide_eq_true rfl⟩)
(.reject ⟨426, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨46, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.accept ⟨1322, of_decide_eq_true rfl⟩)
(.accept ⟨1397, of_decide_eq_true rfl⟩))
(.reject ⟨301, of_decide_eq_true rfl⟩))
(.reject ⟨305, of_decide_eq_true rfl⟩))
(.reject ⟨272, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩))))))))))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨451, of_decide_eq_true rfl⟩)))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.reject ⟨21, of_decide_eq_true rfl⟩))
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨85, of_decide_eq_true rfl⟩)
(.split ⟨60, of_decide_eq_true rfl⟩
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨46, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨77, of_decide_eq_true rfl⟩
(.split ⟨12, of_decide_eq_true rfl⟩
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.reject ⟨529, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨70, of_decide_eq_true rfl⟩
(.reject ⟨583, of_decide_eq_true rfl⟩)
(.split ⟨134, of_decide_eq_true rfl⟩
(.reject ⟨588, of_decide_eq_true rfl⟩)
(.split ⟨107, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨617, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨44, of_decide_eq_true rfl⟩
(.reject ⟨623, of_decide_eq_true rfl⟩)
(.split ⟨53, of_decide_eq_true rfl⟩
(.reject ⟨236, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨34, of_decide_eq_true rfl⟩
(.reject ⟨760, of_decide_eq_true rfl⟩)
(.split ⟨20, of_decide_eq_true rfl⟩
(.reject ⟨762, of_decide_eq_true rfl⟩)
(.split ⟨136, of_decide_eq_true rfl⟩
(.reject ⟨765, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.accept ⟨1254, of_decide_eq_true rfl⟩)
(.accept ⟨1326, of_decide_eq_true rfl⟩)))))
(.reject ⟨749, of_decide_eq_true rfl⟩)))))))
(.reject ⟨653, of_decide_eq_true rfl⟩))
(.reject ⟨619, of_decide_eq_true rfl⟩)))
(.reject ⟨589, of_decide_eq_true rfl⟩))))
(.reject ⟨451, of_decide_eq_true rfl⟩)))
(.reject ⟨353, of_decide_eq_true rfl⟩))
(.reject ⟨441, of_decide_eq_true rfl⟩))
(.reject ⟨8, of_decide_eq_true rfl⟩))
(.reject ⟨51, of_decide_eq_true rfl⟩))
(.reject ⟨379, of_decide_eq_true rfl⟩))
(.reject ⟨364, of_decide_eq_true rfl⟩))
(.reject ⟨301, of_decide_eq_true rfl⟩))
(.reject ⟨305, of_decide_eq_true rfl⟩))
(.reject ⟨281, of_decide_eq_true rfl⟩))
(.reject ⟨195, of_decide_eq_true rfl⟩))
(.reject ⟨150, of_decide_eq_true rfl⟩))
(.reject ⟨101, of_decide_eq_true rfl⟩))))
(.reject ⟨663, of_decide_eq_true rfl⟩))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨180, of_decide_eq_true rfl⟩))
(.reject ⟨563, of_decide_eq_true rfl⟩))
(.reject ⟨562, of_decide_eq_true rfl⟩))
(.reject ⟨217, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.split ⟨46, of_decide_eq_true rfl⟩
(.reject ⟨80, of_decide_eq_true rfl⟩)
(.split ⟨47, of_decide_eq_true rfl⟩
(.reject ⟨81, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨275, of_decide_eq_true rfl⟩)
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨278, of_decide_eq_true rfl⟩)
(.split ⟨31, of_decide_eq_true rfl⟩
(.reject ⟨284, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨158, of_decide_eq_true rfl⟩)
(.split ⟨15, of_decide_eq_true rfl⟩
(.reject ⟨93, of_decide_eq_true rfl⟩)
(.split ⟨14, of_decide_eq_true rfl⟩
(.reject ⟨56, of_decide_eq_true rfl⟩)
(.split ⟨144, of_decide_eq_true rfl⟩
(.reject ⟨88, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨113, of_decide_eq_true rfl⟩
(.reject ⟨282, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨460, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨461, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.reject ⟨365, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨367, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨119, of_decide_eq_true rfl⟩
(.reject ⟨465, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.reject ⟨168, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.reject ⟨466, of_decide_eq_true rfl⟩)
(.split ⟨24, of_decide_eq_true rfl⟩
(.reject ⟨469, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨544, of_decide_eq_true rfl⟩)
(.split ⟨75, of_decide_eq_true rfl⟩
(.reject ⟨595, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨368, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨108, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1378, of_decide_eq_true rfl⟩)
(.accept ⟨1384, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨225, of_decide_eq_true rfl⟩))
(.reject ⟨113, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨16, of_decide_eq_true rfl⟩
(.reject ⟨57, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1418, of_decide_eq_true rfl⟩)
(.reject ⟨447, of_decide_eq_true rfl⟩))))
(.reject ⟨440, of_decide_eq_true rfl⟩))))
(.reject ⟨654, of_decide_eq_true rfl⟩))
(.reject ⟨733, of_decide_eq_true rfl⟩))
(.reject ⟨84, of_decide_eq_true rfl⟩))
(.reject ⟨491, of_decide_eq_true rfl⟩))
(.reject ⟨413, of_decide_eq_true rfl⟩))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.reject ⟨101, of_decide_eq_true rfl⟩))
(.reject ⟨16, of_decide_eq_true rfl⟩))
(.reject ⟨169, of_decide_eq_true rfl⟩))
(.split ⟨83, of_decide_eq_true rfl⟩
(.reject ⟨99, of_decide_eq_true rfl⟩)
(.split ⟨23, of_decide_eq_true rfl⟩
(.reject ⟨79, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.reject ⟨600, of_decide_eq_true rfl⟩)
(.split ⟨34, of_decide_eq_true rfl⟩
(.reject ⟨291, of_decide_eq_true rfl⟩)
(.split ⟨142, of_decide_eq_true rfl⟩
(.reject ⟨170, of_decide_eq_true rfl⟩)
(.split ⟨44, of_decide_eq_true rfl⟩
(.reject ⟨292, of_decide_eq_true rfl⟩)
(.split ⟨53, of_decide_eq_true rfl⟩
(.reject ⟨236, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨293, of_decide_eq_true rfl⟩)
(.split ⟨107, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.reject ⟨762, of_decide_eq_true rfl⟩)
(.split ⟨136, of_decide_eq_true rfl⟩
(.reject ⟨765, of_decide_eq_true rfl⟩)
(.split ⟨134, of_decide_eq_true rfl⟩
(.reject ⟨733, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨542, of_decide_eq_true rfl⟩)
(.split ⟨108, of_decide_eq_true rfl⟩
(.accept ⟨1400, of_decide_eq_true rfl⟩)
(.accept ⟨1404, of_decide_eq_true rfl⟩)))))))
(.reject ⟨758, of_decide_eq_true rfl⟩))))))))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨225, of_decide_eq_true rfl⟩))
(.reject ⟨451, of_decide_eq_true rfl⟩)))))
(.reject ⟨615, of_decide_eq_true rfl⟩))))))))))))))))
(.reject ⟨301, of_decide_eq_true rfl⟩))
(.reject ⟨305, of_decide_eq_true rfl⟩)))
(.reject ⟨147, of_decide_eq_true rfl⟩))))))))))))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
(.split ⟨108, of_decide_eq_true rfl⟩
(.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨38, of_decide_eq_true rfl⟩
(.split ⟨17, of_decide_eq_true rfl⟩
(.split ⟨70, of_decide_eq_true rfl⟩
(.split ⟨101, of_decide_eq_true rfl⟩
(.split ⟨134, of_decide_eq_true rfl⟩
(.split ⟨146, of_decide_eq_true rfl⟩
(.split ⟨50, of_decide_eq_true rfl⟩
(.split ⟨52, of_decide_eq_true rfl⟩
(.split ⟨20, of_decide_eq_true rfl⟩
(.split ⟨136, of_decide_eq_true rfl⟩
(.split ⟨90, of_decide_eq_true rfl⟩
(.split ⟨24, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨119, of_decide_eq_true rfl⟩
(.split ⟨111, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨125, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨23, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1270, of_decide_eq_true rfl⟩)
(.accept ⟨1284, of_decide_eq_true rfl⟩))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1274, of_decide_eq_true rfl⟩)
(.accept ⟨1288, of_decide_eq_true rfl⟩)))
(.reject ⟨109, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨426, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨46, of_decide_eq_true rfl⟩
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1342, of_decide_eq_true rfl⟩)
(.accept ⟨1356, of_decide_eq_true rfl⟩))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩)))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1346, of_decide_eq_true rfl⟩)
(.accept ⟨1360, of_decide_eq_true rfl⟩)))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨15, of_decide_eq_true rfl⟩
(.reject ⟨31, of_decide_eq_true rfl⟩)
(.split ⟨14, of_decide_eq_true rfl⟩
(.reject ⟨56, of_decide_eq_true rfl⟩)
(.split ⟨16, of_decide_eq_true rfl⟩
(.reject ⟨57, of_decide_eq_true rfl⟩)
(.split ⟨144, of_decide_eq_true rfl⟩
(.reject ⟨88, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨47, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨363, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨544, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨124, of_decide_eq_true rfl⟩
(.split ⟨122, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1423, of_decide_eq_true rfl⟩)
(.accept ⟨1443, of_decide_eq_true rfl⟩))
(.reject ⟨655, of_decide_eq_true rfl⟩))
(.reject ⟨647, of_decide_eq_true rfl⟩))
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1429, of_decide_eq_true rfl⟩)
(.accept ⟨1447, of_decide_eq_true rfl⟩))))
(.reject ⟨615, of_decide_eq_true rfl⟩)))))
(.reject ⟨283, of_decide_eq_true rfl⟩))))))
(.reject ⟨336, of_decide_eq_true rfl⟩)))))))))
(.reject ⟨305, of_decide_eq_true rfl⟩))
(.reject ⟨272, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨133, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨354, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨497, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨25, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨23, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1292, of_decide_eq_true rfl⟩)
(.accept ⟨1296, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨1300, of_decide_eq_true rfl⟩))))
(.reject ⟨109, of_decide_eq_true rfl⟩))
(.reject ⟨434, of_decide_eq_true rfl⟩))
(.reject ⟨426, of_decide_eq_true rfl⟩))
(.reject ⟨363, of_decide_eq_true rfl⟩))
(.reject ⟨367, of_decide_eq_true rfl⟩))
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨46, of_decide_eq_true rfl⟩
(.split ⟨99, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨23, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1364, of_decide_eq_true rfl⟩)
(.accept ⟨1368, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨109, of_decide_eq_true rfl⟩))
(.reject ⟨437, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨1372, of_decide_eq_true rfl⟩))))
(.reject ⟨552, of_decide_eq_true rfl⟩))
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨195, of_decide_eq_true rfl⟩)
(.split ⟨15, of_decide_eq_true rfl⟩
(.reject ⟨31, of_decide_eq_true rfl⟩)
(.split ⟨14, of_decide_eq_true rfl⟩
(.reject ⟨56, of_decide_eq_true rfl⟩)
(.split ⟨16, of_decide_eq_true rfl⟩
(.reject ⟨57, of_decide_eq_true rfl⟩)
(.split ⟨144, of_decide_eq_true rfl⟩
(.reject ⟨88, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨3, of_decide_eq_true rfl⟩
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨361, of_decide_eq_true rfl⟩)
(.split ⟨47, of_decide_eq_true rfl⟩
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨363, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨544, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨23, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.accept ⟨1451, of_decide_eq_true rfl⟩)
(.accept ⟨1457, of_decide_eq_true rfl⟩))
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨109, of_decide_eq_true rfl⟩))
(.reject ⟨437, of_decide_eq_true rfl⟩))
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨455, of_decide_eq_true rfl⟩)
(.accept ⟨1461, of_decide_eq_true rfl⟩)))))))
(.reject ⟨283, of_decide_eq_true rfl⟩))))))
(.reject ⟨336, of_decide_eq_true rfl⟩)))))))))
(.reject ⟨272, of_decide_eq_true rfl⟩))
(.reject ⟨148, of_decide_eq_true rfl⟩)))
(.reject ⟨306, of_decide_eq_true rfl⟩)))
(.reject ⟨620, of_decide_eq_true rfl⟩))
(.reject ⟨730, of_decide_eq_true rfl⟩))))
(.reject ⟨663, of_decide_eq_true rfl⟩))
(.reject ⟨294, of_decide_eq_true rfl⟩))
(.reject ⟨563, of_decide_eq_true rfl⟩))
(.reject ⟨562, of_decide_eq_true rfl⟩))
(.reject ⟨217, of_decide_eq_true rfl⟩))
(.reject ⟨112, of_decide_eq_true rfl⟩))
(.split ⟨46, of_decide_eq_true rfl⟩
(.reject ⟨80, of_decide_eq_true rfl⟩)
(.split ⟨47, of_decide_eq_true rfl⟩
(.reject ⟨81, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨275, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.split ⟨71, of_decide_eq_true rfl⟩
(.reject ⟨278, of_decide_eq_true rfl⟩)
(.split ⟨31, of_decide_eq_true rfl⟩
(.reject ⟨284, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨158, of_decide_eq_true rfl⟩)
(.split ⟨15, of_decide_eq_true rfl⟩
(.reject ⟨93, of_decide_eq_true rfl⟩)
(.split ⟨14, of_decide_eq_true rfl⟩
(.reject ⟨56, of_decide_eq_true rfl⟩)
(.split ⟨16, of_decide_eq_true rfl⟩
(.reject ⟨57, of_decide_eq_true rfl⟩)
(.split ⟨144, of_decide_eq_true rfl⟩
(.reject ⟨88, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨113, of_decide_eq_true rfl⟩
(.reject ⟨282, of_decide_eq_true rfl⟩)
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨343, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨460, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨461, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.reject ⟨365, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨367, of_decide_eq_true rfl⟩)
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨426, of_decide_eq_true rfl⟩)
(.split ⟨119, of_decide_eq_true rfl⟩
(.reject ⟨465, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.reject ⟨168, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.reject ⟨466, of_decide_eq_true rfl⟩)
(.split ⟨24, of_decide_eq_true rfl⟩
(.reject ⟨469, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨544, of_decide_eq_true rfl⟩)
(.split ⟨75, of_decide_eq_true rfl⟩
(.reject ⟨595, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨368, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨23, of_decide_eq_true rfl⟩
(.split ⟨33, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨135, of_decide_eq_true rfl⟩
(.accept ⟨1426, of_decide_eq_true rfl⟩)
(.accept ⟨1432, of_decide_eq_true rfl⟩))
(.reject ⟨642, of_decide_eq_true rfl⟩))
(.reject ⟨220, of_decide_eq_true rfl⟩))
(.reject ⟨153, of_decide_eq_true rfl⟩))
(.reject ⟨136, of_decide_eq_true rfl⟩))
(.reject ⟨109, of_decide_eq_true rfl⟩))
(.reject ⟨132, of_decide_eq_true rfl⟩))
(.reject ⟨130, of_decide_eq_true rfl⟩))
(.reject ⟨113, of_decide_eq_true rfl⟩))
(.reject ⟨138, of_decide_eq_true rfl⟩))
(.reject ⟨133, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨354, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.split ⟨86, of_decide_eq_true rfl⟩
(.split ⟨48, of_decide_eq_true rfl⟩
(.split ⟨83, of_decide_eq_true rfl⟩
(.split ⟨23, of_decide_eq_true rfl⟩
(.split ⟨33, of_decide_eq_true rfl⟩
(.split ⟨42, of_decide_eq_true rfl⟩
(.split ⟨87, of_decide_eq_true rfl⟩
(.split ⟨84, of_decide_eq_true rfl⟩
(.accept ⟨1454, of_decide_eq_true rfl⟩)
(.reject ⟨439, of_decide_eq_true rfl⟩))
(.reject ⟨455, of_decide_eq_true rfl⟩))
(.reject ⟨225, of_decide_eq_true rfl⟩))
(.reject ⟨136, of_decide_eq_true rfl⟩))
(.reject ⟨109, of_decide_eq_true rfl⟩))
(.reject ⟨132, of_decide_eq_true rfl⟩))
(.reject ⟨130, of_decide_eq_true rfl⟩))
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨113, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨353, of_decide_eq_true rfl⟩)
(.accept ⟨1464, of_decide_eq_true rfl⟩))))
(.reject ⟨730, of_decide_eq_true rfl⟩))))
(.reject ⟨615, of_decide_eq_true rfl⟩)))))))))))))))))
(.reject ⟨147, of_decide_eq_true rfl⟩)))))))))
(.reject ⟨117, of_decide_eq_true rfl⟩))))))
(.reject ⟨733, of_decide_eq_true rfl⟩))
(.reject ⟨413, of_decide_eq_true rfl⟩))
(.reject ⟨307, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨146, of_decide_eq_true rfl⟩))
(.reject ⟨144, of_decide_eq_true rfl⟩))
(.reject ⟨143, of_decide_eq_true rfl⟩))
(.reject ⟨142, of_decide_eq_true rfl⟩))
(.reject ⟨131, of_decide_eq_true rfl⟩))
(.reject ⟨91, of_decide_eq_true rfl⟩))
(.reject ⟨21, of_decide_eq_true rfl⟩))
(.reject ⟨65, of_decide_eq_true rfl⟩)))
(.reject ⟨743, of_decide_eq_true rfl⟩))
(.reject ⟨697, of_decide_eq_true rfl⟩))
(.reject ⟨32, of_decide_eq_true rfl⟩))
(.reject ⟨695, of_decide_eq_true rfl⟩))))
(.reject ⟨513, of_decide_eq_true rfl⟩))
(.reject ⟨478, of_decide_eq_true rfl⟩)))
(.reject ⟨315, of_decide_eq_true rfl⟩))
(.reject ⟨27, of_decide_eq_true rfl⟩))
(.reject ⟨15, of_decide_eq_true rfl⟩))))))))))))
(.reject ⟨657, of_decide_eq_true rfl⟩))
(.reject ⟨631, of_decide_eq_true rfl⟩)))))))))))
(.reject ⟨395, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨391, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))))
(.reject ⟨87, of_decide_eq_true rfl⟩)))
private theorem checked316 : Certificate.checkMask projection candidates clauses 546369618991929876183456244657045779242811392 85070591730234615865843687042314403840 cert316 = true := by
  decide +kernel
/-- The coverage subtree at node 252; `checked252` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert252 : Certificate 149 1467 991 := .split ⟨130, of_decide_eq_true rfl⟩ cert253 cert316
private theorem checked252 : Certificate.checkMask projection candidates clauses 546368257862462192429602391158616052169965568 85070591730234615865843687042314403840 cert252 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257862462192429602391158616052169965568 85070591730234615865843687042314403840 546369618991929876183456244657045779242811392 1446200059413988469719342116769387249664 ⟨130, of_decide_eq_true rfl⟩ cert253 cert316 (by decide +kernel) checked253 checked316
/-- The coverage subtree at node 250; `checked250` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert250 : Certificate 149 1467 991 := .split ⟨118, of_decide_eq_true rfl⟩ cert251 cert252
private theorem checked250 : Certificate.checkMask projection candidates clauses 546368257530155193483373422932664287099879424 85070591730234615865843687042314403840 cert250 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257530155193483373422932664287099879424 85070591730234615865843687042314403840 546368257862462192429602391158616052169965568 85402898729180844834069638807384489984 ⟨118, of_decide_eq_true rfl⟩ cert251 cert252 (by decide +kernel) checked251 checked252
/-- The coverage subtree at node 248; `checked248` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert248 : Certificate 149 1467 991 := .split ⟨82, of_decide_eq_true rfl⟩ cert249 cert250
private theorem checked248 : Certificate.checkMask projection candidates clauses 546368257530155193478537719654205770401054720 85070591730234615865843687042314403840 cert248 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257530155193478537719654205770401054720 85070591730234615865843687042314403840 546368257530155193483373422932664287099879424 85070591730239451569122145559013228544 ⟨82, of_decide_eq_true rfl⟩ cert249 cert250 (by decide +kernel) checked249 checked250
/-- The coverage subtree at node 246; `checked246` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert246 : Certificate 149 1467 991 := .split ⟨89, of_decide_eq_true rfl⟩ cert247 cert248
private theorem checked246 : Certificate.checkMask projection candidates clauses 546368257530155192859567700011515632951492608 85070591730234615865843687042314403840 cert246 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257530155192859567700011515632951492608 85070591730234615865843687042314403840 546368257530155193478537719654205770401054720 85070591730853585885486377179763965952 ⟨89, of_decide_eq_true rfl⟩ cert247 cert248 (by decide +kernel) checked247 checked248
/-- The coverage subtree at node 317; `checked317` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert317 : Certificate 149 1467 991 := (.reject ⟨64, of_decide_eq_true rfl⟩)
private theorem checked317 : Certificate.checkMask projection candidates clauses 546368257530155192859567700011515632951754752 85070591730234615865843687042314141696 cert317 = true := by
  decide +kernel
/-- The coverage subtree at node 245; `checked245` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert245 : Certificate 149 1467 991 := .split ⟨18, of_decide_eq_true rfl⟩ cert246 cert317
private theorem checked245 : Certificate.checkMask projection candidates clauses 546368257530155192859567700011515632951492608 85070591730234615865843687042314141696 cert245 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257530155192859567700011515632951492608 85070591730234615865843687042314141696 546368257530155192859567700011515632951754752 85070591730234615865843687042314403840 ⟨18, of_decide_eq_true rfl⟩ cert246 cert317 (by decide +kernel) checked246 checked317
/-- The coverage subtree at node 243; `checked243` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert243 : Certificate 149 1467 991 := .split ⟨35, of_decide_eq_true rfl⟩ cert244 cert245
private theorem checked243 : Certificate.checkMask projection candidates clauses 546368257530155192859567700011515598591754240 85070591730234615865843687042314141696 cert243 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257530155192859567700011515598591754240 85070591730234615865843687042314141696 546368257530155192859567700011515632951492608 85070591730234615865843687076673880064 ⟨35, of_decide_eq_true rfl⟩ cert244 cert245 (by decide +kernel) checked244 checked245
/-- The coverage subtree at node 241; `checked241` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert241 : Certificate 149 1467 991 := .split ⟨40, of_decide_eq_true rfl⟩ cert242 cert243
private theorem checked241 : Certificate.checkMask projection candidates clauses 546368257530155192859567700011514499080126464 85070591730234615865843687042314141696 cert241 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257530155192859567700011514499080126464 85070591730234615865843687042314141696 546368257530155192859567700011515598591754240 85070591730234615865843688141825769472 ⟨40, of_decide_eq_true rfl⟩ cert242 cert243 (by decide +kernel) checked242 checked243
/-- The coverage subtree at node 239; `checked239` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert239 : Certificate 149 1467 991 := .split ⟨100, of_decide_eq_true rfl⟩ cert240 cert241
private theorem checked239 : Certificate.checkMask projection candidates clauses 546368257530153925208967471782113002376921088 85070591730234615865843687042314141696 cert239 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257530153925208967471782113002376921088 85070591730234615865843687042314141696 546368257530155192859567700011514499080126464 85070592997885216094073088539017347072 ⟨100, of_decide_eq_true rfl⟩ cert240 cert241 (by decide +kernel) checked240 checked241
/-- The coverage subtree at node 237; `checked237` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert237 : Certificate 149 1467 991 := .split ⟨81, of_decide_eq_true rfl⟩ cert238 cert239
private theorem checked237 : Certificate.checkMask projection candidates clauses 546368257530153925206549620142883744027508736 85070591730234615865843687042314141696 cert237 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257530153925206549620142883744027508736 85070591730234615865843687042314141696 546368257530153925208967471782113002376921088 85070591730237033717482916300663554048 ⟨81, of_decide_eq_true rfl⟩ cert238 cert239 (by decide +kernel) checked238 checked239
/-- The coverage subtree at node 235; `checked235` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert235 : Certificate 149 1467 991 := .split ⟨41, of_decide_eq_true rfl⟩ cert236 cert237
private theorem checked235 : Certificate.checkMask projection candidates clauses 546368257530153925206549620142881545004253184 85070591730234615865843687042314141696 cert235 = true := by
  exact Certificate.checkMask_split projection candidates clauses 546368257530153925206549620142881545004253184 85070591730234615865843687042314141696 546368257530153925206549620142883744027508736 85070591730234615865843689241337397248 ⟨41, of_decide_eq_true rfl⟩ cert236 cert237 (by decide +kernel) checked236 checked237
/-- The coverage subtree at node 233; `checked233` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert233 : Certificate 149 1467 991 := .split ⟨143, of_decide_eq_true rfl⟩ cert234 cert235
private theorem checked233 : Certificate.checkMask projection candidates clauses 535217884930888613635781761006557364251262976 85070591730234615865843687042314141696 cert233 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884930888613635781761006557364251262976 85070591730234615865843687042314141696 546368257530153925206549620142881545004253184 11150457669857041805383724980011223067131904 ⟨143, of_decide_eq_true rfl⟩ cert234 cert235 (by decide +kernel) checked234 checked235
/-- The coverage subtree at node 231; `checked231` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert231 : Certificate 149 1467 991 := .split ⟨117, of_decide_eq_true rfl⟩ cert232 cert233
private theorem checked231 : Certificate.checkMask projection candidates clauses 535217884764735114162667276893581481716219904 85070591730234615865843687042314141696 cert231 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764735114162667276893581481716219904 85070591730234615865843687042314141696 535217884930888613635781761006557364251262976 85236745229707730349956662924849184768 ⟨117, of_decide_eq_true rfl⟩ cert232 cert233 (by decide +kernel) checked232 checked233
/-- The coverage subtree at node 229; `checked229` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert229 : Certificate 149 1467 991 := .split ⟨97, of_decide_eq_true rfl⟩ cert230 cert231
private theorem checked229 : Certificate.checkMask projection candidates clauses 535217884764734955706342248364906294628319232 85070591730234615865843687042314141696 cert229 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955706342248364906294628319232 85070591730234615865843687042314141696 535217884764735114162667276893581481716219904 85070591888690940894372362229402042368 ⟨97, of_decide_eq_true rfl⟩ cert230 cert231 (by decide +kernel) checked230 checked231
/-- The coverage subtree at node 227; `checked227` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert227 : Certificate 149 1467 991 := .split ⟨88, of_decide_eq_true rfl⟩ cert228 cert229
private theorem checked227 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543561225903538176 85070591730234615865843687042314141696 cert227 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543561225903538176 85070591730234615865843687042314141696 535217884764734955706342248364906294628319232 85070591730544100875665032111038922752 ⟨88, of_decide_eq_true rfl⟩ cert228 cert229 (by decide +kernel) checked228 checked229
/-- The coverage subtree at node 225; `checked225` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert225 : Certificate 149 1467 991 := .split ⟨39, of_decide_eq_true rfl⟩ cert226 cert227
private theorem checked225 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676147724288 85070591730234615865843687042314141696 cert225 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676147724288 85070591730234615865843687042314141696 535217884764734955396857238543561225903538176 85070591730234615865843687592069955584 ⟨39, of_decide_eq_true rfl⟩ cert226 cert227 (by decide +kernel) checked226 checked227
/-- The coverage subtree at node 7; `checked7` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert7 : Certificate 149 1467 991 := .split ⟨22, of_decide_eq_true rfl⟩ cert8 cert225
private theorem checked7 : Certificate.checkMask projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843687042314141696 cert7 = true := by
  exact Certificate.checkMask_split projection candidates clauses 535217884764734955396857238543560676143529984 85070591730234615865843687042314141696 535217884764734955396857238543560676147724288 85070591730234615865843687042318336000 ⟨22, of_decide_eq_true rfl⟩ cert8 cert225 (by decide +kernel) checked8 checked225
/-- The coverage subtree at node 5; `checked5` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert5 : Certificate 149 1467 991 := .split ⟨148, of_decide_eq_true rfl⟩ cert6 cert7
private theorem checked5 : Certificate.checkMask projection candidates clauses 178405961588244985132285746181186892047843328 85070591730234615865843687042314141696 cert5 = true := by
  exact Certificate.checkMask_split projection candidates clauses 178405961588244985132285746181186892047843328 85070591730234615865843687042314141696 535217884764734955396857238543560676143529984 356812008247081700499187358206060826409828352 ⟨148, of_decide_eq_true rfl⟩ cert6 cert7 (by decide +kernel) checked6 checked7
/-- The coverage subtree at node 3; `checked3` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert3 : Certificate 149 1467 991 := .split ⟨147, of_decide_eq_true rfl⟩ cert4 cert5
private theorem checked3 : Certificate.checkMask projection candidates clauses 0 85070591730234615865843687042314141696 cert3 = true := by
  exact Certificate.checkMask_split projection candidates clauses 0 85070591730234615865843687042314141696 178405961588244985132285746181186892047843328 178406046658836715366901612024873934361985024 ⟨147, of_decide_eq_true rfl⟩ cert4 cert5 (by decide +kernel) checked4 checked5
/-- The coverage subtree at node 318; `checked318` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert318 : Certificate 149 1467 991 := (.reject ⟨677, of_decide_eq_true rfl⟩)
private theorem checked318 : Certificate.checkMask projection candidates clauses 85070591730234615865843651857942052864 35184372088832 cert318 = true := by
  decide +kernel
/-- The coverage subtree at node 2; `checked2` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert2 : Certificate 149 1467 991 := .split ⟨126, of_decide_eq_true rfl⟩ cert3 cert318
private theorem checked2 : Certificate.checkMask projection candidates clauses 0 35184372088832 cert2 = true := by
  exact Certificate.checkMask_split projection candidates clauses 0 35184372088832 85070591730234615865843651857942052864 85070591730234615865843687042314141696 ⟨126, of_decide_eq_true rfl⟩ cert3 cert318 (by decide +kernel) checked3 checked318
/-- The coverage subtree at node 319; `checked319` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert319 : Certificate 149 1467 991 := (.split ⟨5, of_decide_eq_true rfl⟩
(.split ⟨21, of_decide_eq_true rfl⟩
(.reject ⟨244, of_decide_eq_true rfl⟩)
(.split ⟨24, of_decide_eq_true rfl⟩
(.reject ⟨245, of_decide_eq_true rfl⟩)
(.split ⟨10, of_decide_eq_true rfl⟩
(.reject ⟨111, of_decide_eq_true rfl⟩)
(.split ⟨90, of_decide_eq_true rfl⟩
(.reject ⟨112, of_decide_eq_true rfl⟩)
(.split ⟨33, of_decide_eq_true rfl⟩
(.reject ⟨246, of_decide_eq_true rfl⟩)
(.split ⟨50, of_decide_eq_true rfl⟩
(.reject ⟨247, of_decide_eq_true rfl⟩)
(.split ⟨52, of_decide_eq_true rfl⟩
(.reject ⟨248, of_decide_eq_true rfl⟩)
(.split ⟨64, of_decide_eq_true rfl⟩
(.reject ⟨249, of_decide_eq_true rfl⟩)
(.split ⟨83, of_decide_eq_true rfl⟩
(.reject ⟨250, of_decide_eq_true rfl⟩)
(.split ⟨84, of_decide_eq_true rfl⟩
(.reject ⟨251, of_decide_eq_true rfl⟩)
(.split ⟨86, of_decide_eq_true rfl⟩
(.reject ⟨252, of_decide_eq_true rfl⟩)
(.split ⟨87, of_decide_eq_true rfl⟩
(.reject ⟨113, of_decide_eq_true rfl⟩)
(.split ⟨96, of_decide_eq_true rfl⟩
(.reject ⟨254, of_decide_eq_true rfl⟩)
(.split ⟨108, of_decide_eq_true rfl⟩
(.reject ⟨255, of_decide_eq_true rfl⟩)
(.split ⟨119, of_decide_eq_true rfl⟩
(.reject ⟨256, of_decide_eq_true rfl⟩)
(.split ⟨124, of_decide_eq_true rfl⟩
(.reject ⟨257, of_decide_eq_true rfl⟩)
(.split ⟨122, of_decide_eq_true rfl⟩
(.reject ⟨258, of_decide_eq_true rfl⟩)
(.split ⟨143, of_decide_eq_true rfl⟩
(.reject ⟨259, of_decide_eq_true rfl⟩)
(.split ⟨146, of_decide_eq_true rfl⟩
(.reject ⟨260, of_decide_eq_true rfl⟩)
(.split ⟨51, of_decide_eq_true rfl⟩
(.reject ⟨301, of_decide_eq_true rfl⟩)
(.split ⟨41, of_decide_eq_true rfl⟩
(.reject ⟨347, of_decide_eq_true rfl⟩)
(.split ⟨40, of_decide_eq_true rfl⟩
(.reject ⟨199, of_decide_eq_true rfl⟩)
(.split ⟨92, of_decide_eq_true rfl⟩
(.reject ⟨348, of_decide_eq_true rfl⟩)
(.split ⟨25, of_decide_eq_true rfl⟩
(.reject ⟨434, of_decide_eq_true rfl⟩)
(.split ⟨28, of_decide_eq_true rfl⟩
(.split ⟨103, of_decide_eq_true rfl⟩
(.reject ⟨435, of_decide_eq_true rfl⟩)
(.split ⟨130, of_decide_eq_true rfl⟩
(.reject ⟨436, of_decide_eq_true rfl⟩)
(.split ⟨116, of_decide_eq_true rfl⟩
(.reject ⟨303, of_decide_eq_true rfl⟩)
(.split ⟨136, of_decide_eq_true rfl⟩
(.reject ⟨304, of_decide_eq_true rfl⟩)
(.split ⟨4, of_decide_eq_true rfl⟩
(.reject ⟨451, of_decide_eq_true rfl⟩)
(.split ⟨9, of_decide_eq_true rfl⟩
(.reject ⟨9, of_decide_eq_true rfl⟩)
(.split ⟨60, of_decide_eq_true rfl⟩
(.reject ⟨10, of_decide_eq_true rfl⟩)
(.split ⟨85, of_decide_eq_true rfl⟩
(.reject ⟨11, of_decide_eq_true rfl⟩)
(.split ⟨13, of_decide_eq_true rfl⟩
(.reject ⟨32, of_decide_eq_true rfl⟩)
(.split ⟨20, of_decide_eq_true rfl⟩
(.reject ⟨33, of_decide_eq_true rfl⟩)
(.split ⟨62, of_decide_eq_true rfl⟩
(.reject ⟨335, of_decide_eq_true rfl⟩)
(.split ⟨114, of_decide_eq_true rfl⟩
(.reject ⟨344, of_decide_eq_true rfl⟩)
(.split ⟨30, of_decide_eq_true rfl⟩
(.reject ⟨442, of_decide_eq_true rfl⟩)
(.split ⟨97, of_decide_eq_true rfl⟩
(.reject ⟨453, of_decide_eq_true rfl⟩)
(.split ⟨99, of_decide_eq_true rfl⟩
(.reject ⟨454, of_decide_eq_true rfl⟩)
(.split ⟨74, of_decide_eq_true rfl⟩
(.reject ⟨461, of_decide_eq_true rfl⟩)
(.split ⟨106, of_decide_eq_true rfl⟩
(.reject ⟨464, of_decide_eq_true rfl⟩)
(.split ⟨125, of_decide_eq_true rfl⟩
(.reject ⟨466, of_decide_eq_true rfl⟩)
(.split ⟨89, of_decide_eq_true rfl⟩
(.reject ⟨525, of_decide_eq_true rfl⟩)
(.split ⟨102, of_decide_eq_true rfl⟩
(.reject ⟨538, of_decide_eq_true rfl⟩)
(.split ⟨26, of_decide_eq_true rfl⟩
(.reject ⟨495, of_decide_eq_true rfl⟩)
(.split ⟨71, of_decide_eq_true rfl⟩
(.split ⟨112, of_decide_eq_true rfl⟩
(.reject ⟨554, of_decide_eq_true rfl⟩)
(.split ⟨88, of_decide_eq_true rfl⟩
(.reject ⟨567, of_decide_eq_true rfl⟩)
(.split ⟨128, of_decide_eq_true rfl⟩
(.reject ⟨576, of_decide_eq_true rfl⟩)
(.split ⟨127, of_decide_eq_true rfl⟩
(.reject ⟨14, of_decide_eq_true rfl⟩)
(.split ⟨65, of_decide_eq_true rfl⟩
(.reject ⟨119, of_decide_eq_true rfl⟩)
(.split ⟨141, of_decide_eq_true rfl⟩
(.reject ⟨350, of_decide_eq_true rfl⟩)
(.split ⟨129, of_decide_eq_true rfl⟩
(.reject ⟨543, of_decide_eq_true rfl⟩)
(.split ⟨63, of_decide_eq_true rfl⟩
(.reject ⟨349, of_decide_eq_true rfl⟩)
(.split ⟨6, of_decide_eq_true rfl⟩
(.reject ⟨520, of_decide_eq_true rfl⟩)
(.split ⟨80, of_decide_eq_true rfl⟩
(.reject ⟨25, of_decide_eq_true rfl⟩)
(.split ⟨19, of_decide_eq_true rfl⟩
(.reject ⟨414, of_decide_eq_true rfl⟩)
(.split ⟨139, of_decide_eq_true rfl⟩
(.reject ⟨415, of_decide_eq_true rfl⟩)
(.split ⟨145, of_decide_eq_true rfl⟩
(.reject ⟨416, of_decide_eq_true rfl⟩)
(.split ⟨121, of_decide_eq_true rfl⟩
(.reject ⟨339, of_decide_eq_true rfl⟩)
(.split ⟨134, of_decide_eq_true rfl⟩
(.reject ⟨588, of_decide_eq_true rfl⟩)
(.split ⟨37, of_decide_eq_true rfl⟩
(.reject ⟨614, of_decide_eq_true rfl⟩)
(.split ⟨135, of_decide_eq_true rfl⟩
(.reject ⟨620, of_decide_eq_true rfl⟩)
(.split ⟨95, of_decide_eq_true rfl⟩
(.reject ⟨646, of_decide_eq_true rfl⟩)
(.split ⟨12, of_decide_eq_true rfl⟩
(.reject ⟨653, of_decide_eq_true rfl⟩)
(.split ⟨77, of_decide_eq_true rfl⟩
(.reject ⟨51, of_decide_eq_true rfl⟩)
(.split ⟨59, of_decide_eq_true rfl⟩
(.reject ⟨375, of_decide_eq_true rfl⟩)
(.split ⟨43, of_decide_eq_true rfl⟩
(.reject ⟨708, of_decide_eq_true rfl⟩)
(.split ⟨109, of_decide_eq_true rfl⟩
(.reject ⟨53, of_decide_eq_true rfl⟩)
(.split ⟨68, of_decide_eq_true rfl⟩
(.reject ⟨723, of_decide_eq_true rfl⟩)
(.split ⟨101, of_decide_eq_true rfl⟩
(.reject ⟨725, of_decide_eq_true rfl⟩)
(.split ⟨34, of_decide_eq_true rfl⟩
(.reject ⟨760, of_decide_eq_true rfl⟩)
(.split ⟨22, of_decide_eq_true rfl⟩
(.split ⟨23, of_decide_eq_true rfl⟩
(.split ⟨31, of_decide_eq_true rfl⟩
(.split ⟨39, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨46, of_decide_eq_true rfl⟩
(.split ⟨47, of_decide_eq_true rfl⟩
(.split ⟨27, of_decide_eq_true rfl⟩
(.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨56, of_decide_eq_true rfl⟩
(.split ⟨1, of_decide_eq_true rfl⟩
(.split ⟨36, of_decide_eq_true rfl⟩
(.split ⟨133, of_decide_eq_true rfl⟩
(.split ⟨140, of_decide_eq_true rfl⟩
(.split ⟨55, of_decide_eq_true rfl⟩
(.split ⟨107, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨79, of_decide_eq_true rfl⟩
(.split ⟨115, of_decide_eq_true rfl⟩
(.split ⟨91, of_decide_eq_true rfl⟩
(.split ⟨94, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨100, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.accept ⟨1419, of_decide_eq_true rfl⟩)
(.reject ⟨657, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨541, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨506, of_decide_eq_true rfl⟩))
(.reject ⟨473, of_decide_eq_true rfl⟩))
(.reject ⟨468, of_decide_eq_true rfl⟩))
(.reject ⟨393, of_decide_eq_true rfl⟩))
(.reject ⟨356, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨334, of_decide_eq_true rfl⟩))
(.reject ⟨310, of_decide_eq_true rfl⟩))
(.reject ⟨264, of_decide_eq_true rfl⟩))
(.reject ⟨263, of_decide_eq_true rfl⟩))
(.reject ⟨242, of_decide_eq_true rfl⟩))
(.reject ⟨237, of_decide_eq_true rfl⟩))
(.reject ⟨317, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨37, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
(.reject ⟨300, of_decide_eq_true rfl⟩))
(.reject ⟨284, of_decide_eq_true rfl⟩))
(.reject ⟨276, of_decide_eq_true rfl⟩))
(.reject ⟨198, of_decide_eq_true rfl⟩))
(.reject ⟨191, of_decide_eq_true rfl⟩))
(.reject ⟨157, of_decide_eq_true rfl⟩))
(.reject ⟨108, of_decide_eq_true rfl⟩))
(.split ⟨56, of_decide_eq_true rfl⟩
(.reject ⟨23, of_decide_eq_true rfl⟩)
(.split ⟨15, of_decide_eq_true rfl⟩
(.reject ⟨31, of_decide_eq_true rfl⟩)
(.split ⟨14, of_decide_eq_true rfl⟩
(.reject ⟨56, of_decide_eq_true rfl⟩)
(.split ⟨105, of_decide_eq_true rfl⟩
(.reject ⟨71, of_decide_eq_true rfl⟩)
(.split ⟨39, of_decide_eq_true rfl⟩
(.reject ⟨72, of_decide_eq_true rfl⟩)
(.split ⟨117, of_decide_eq_true rfl⟩
(.reject ⟨75, of_decide_eq_true rfl⟩)
(.split ⟨38, of_decide_eq_true rfl⟩
(.reject ⟨24, of_decide_eq_true rfl⟩)
(.split ⟨115, of_decide_eq_true rfl⟩
(.reject ⟨66, of_decide_eq_true rfl⟩)
(.split ⟨46, of_decide_eq_true rfl⟩
(.reject ⟨80, of_decide_eq_true rfl⟩)
(.split ⟨47, of_decide_eq_true rfl⟩
(.reject ⟨81, of_decide_eq_true rfl⟩)
(.split ⟨144, of_decide_eq_true rfl⟩
(.reject ⟨88, of_decide_eq_true rfl⟩)
(.split ⟨111, of_decide_eq_true rfl⟩
(.reject ⟨166, of_decide_eq_true rfl⟩)
(.split ⟨142, of_decide_eq_true rfl⟩
(.reject ⟨170, of_decide_eq_true rfl⟩)
(.split ⟨17, of_decide_eq_true rfl⟩
(.reject ⟨173, of_decide_eq_true rfl⟩)
(.split ⟨16, of_decide_eq_true rfl⟩
(.split ⟨73, of_decide_eq_true rfl⟩
(.reject ⟨175, of_decide_eq_true rfl⟩)
(.split ⟨75, of_decide_eq_true rfl⟩
(.reject ⟨176, of_decide_eq_true rfl⟩)
(.split ⟨82, of_decide_eq_true rfl⟩
(.reject ⟨177, of_decide_eq_true rfl⟩)
(.split ⟨113, of_decide_eq_true rfl⟩
(.reject ⟨178, of_decide_eq_true rfl⟩)
(.split ⟨81, of_decide_eq_true rfl⟩
(.reject ⟨193, of_decide_eq_true rfl⟩)
(.split ⟨100, of_decide_eq_true rfl⟩
(.reject ⟨194, of_decide_eq_true rfl⟩)
(.split ⟨32, of_decide_eq_true rfl⟩
(.reject ⟨275, of_decide_eq_true rfl⟩)
(.split ⟨31, of_decide_eq_true rfl⟩
(.reject ⟨284, of_decide_eq_true rfl⟩)
(.split ⟨55, of_decide_eq_true rfl⟩
(.reject ⟨320, of_decide_eq_true rfl⟩)
(.split ⟨36, of_decide_eq_true rfl⟩
(.reject ⟨311, of_decide_eq_true rfl⟩)
(.split ⟨133, of_decide_eq_true rfl⟩
(.reject ⟨312, of_decide_eq_true rfl⟩)
(.split ⟨91, of_decide_eq_true rfl⟩
(.reject ⟨323, of_decide_eq_true rfl⟩)
(.split ⟨18, of_decide_eq_true rfl⟩
(.split ⟨35, of_decide_eq_true rfl⟩
(.reject ⟨420, of_decide_eq_true rfl⟩)
(.split ⟨48, of_decide_eq_true rfl⟩
(.reject ⟨600, of_decide_eq_true rfl⟩)
(.split ⟨44, of_decide_eq_true rfl⟩
(.reject ⟨292, of_decide_eq_true rfl⟩)
(.split ⟨53, of_decide_eq_true rfl⟩
(.reject ⟨236, of_decide_eq_true rfl⟩)
(.split ⟨118, of_decide_eq_true rfl⟩
(.reject ⟨634, of_decide_eq_true rfl⟩)
(.split ⟨27, of_decide_eq_true rfl⟩
(.split ⟨2, of_decide_eq_true rfl⟩
(.split ⟨11, of_decide_eq_true rfl⟩
(.split ⟨29, of_decide_eq_true rfl⟩
(.split ⟨69, of_decide_eq_true rfl⟩
(.split ⟨61, of_decide_eq_true rfl⟩
(.split ⟨79, of_decide_eq_true rfl⟩
(.split ⟨78, of_decide_eq_true rfl⟩
(.split ⟨72, of_decide_eq_true rfl⟩
(.split ⟨98, of_decide_eq_true rfl⟩
(.split ⟨7, of_decide_eq_true rfl⟩
(.split ⟨104, of_decide_eq_true rfl⟩
(.split ⟨120, of_decide_eq_true rfl⟩
(.split ⟨123, of_decide_eq_true rfl⟩
(.accept ⟨1420, of_decide_eq_true rfl⟩)
(.reject ⟨657, of_decide_eq_true rfl⟩))
(.reject ⟨639, of_decide_eq_true rfl⟩))
(.reject ⟨546, of_decide_eq_true rfl⟩))
(.reject ⟨28, of_decide_eq_true rfl⟩))
(.reject ⟨532, of_decide_eq_true rfl⟩))
(.reject ⟨358, of_decide_eq_true rfl⟩))
(.reject ⟨389, of_decide_eq_true rfl⟩))
(.reject ⟨393, of_decide_eq_true rfl⟩))
(.reject ⟨341, of_decide_eq_true rfl⟩))
(.reject ⟨266, of_decide_eq_true rfl⟩))
(.reject ⟨151, of_decide_eq_true rfl⟩))
(.reject ⟨37, of_decide_eq_true rfl⟩))
(.reject ⟨0, of_decide_eq_true rfl⟩))
(.split ⟨123, of_decide_eq_true rfl⟩
(.reject ⟨65, of_decide_eq_true rfl⟩)
(.split ⟨126, of_decide_eq_true rfl⟩
(.reject ⟨121, of_decide_eq_true rfl⟩)
(.split ⟨7, of_decide_eq_true rfl⟩
(.reject ⟨133, of_decide_eq_true rfl⟩)
(.split ⟨98, of_decide_eq_true rfl⟩
(.reject ⟨28, of_decide_eq_true rfl⟩)
(.split ⟨79, of_decide_eq_true rfl⟩
(.reject ⟨146, of_decide_eq_true rfl⟩)
(.split ⟨78, of_decide_eq_true rfl⟩
(.reject ⟨300, of_decide_eq_true rfl⟩)
(.split ⟨72, of_decide_eq_true rfl⟩
(.reject ⟨381, of_decide_eq_true rfl⟩)
(.split ⟨138, of_decide_eq_true rfl⟩
(.reject ⟨360, of_decide_eq_true rfl⟩)
(.split ⟨0, of_decide_eq_true rfl⟩
(.reject ⟨670, of_decide_eq_true rfl⟩)
(.split ⟨1, of_decide_eq_true rfl⟩
(.reject ⟨671, of_decide_eq_true rfl⟩)
(.split ⟨140, of_decide_eq_true rfl⟩
(.reject ⟨370, of_decide_eq_true rfl⟩)
(.split ⟨8, of_decide_eq_true rfl⟩
(.reject ⟨673, of_decide_eq_true rfl⟩)
(.split ⟨11, of_decide_eq_true rfl⟩
(.reject ⟨674, of_decide_eq_true rfl⟩)
(.split ⟨54, of_decide_eq_true rfl⟩
(.reject ⟨678, of_decide_eq_true rfl⟩)
(.split ⟨57, of_decide_eq_true rfl⟩
(.reject ⟨309, of_decide_eq_true rfl⟩)
(.split ⟨58, of_decide_eq_true rfl⟩
(.reject ⟨681, of_decide_eq_true rfl⟩)
(.split ⟨131, of_decide_eq_true rfl⟩
(.reject ⟨687, of_decide_eq_true rfl⟩)
(.split ⟨132, of_decide_eq_true rfl⟩
(.reject ⟨688, of_decide_eq_true rfl⟩)
(.split ⟨137, of_decide_eq_true rfl⟩
(.reject ⟨690, of_decide_eq_true rfl⟩)
(.split ⟨42, of_decide_eq_true rfl⟩
(.reject ⟨804, of_decide_eq_true rfl⟩)
(.split ⟨107, of_decide_eq_true rfl⟩
(.reject ⟨859, of_decide_eq_true rfl⟩)
(.split ⟨69, of_decide_eq_true rfl⟩
(.accept ⟨1465, of_decide_eq_true rfl⟩)
(.accept ⟨1466, of_decide_eq_true rfl⟩)))))))))))))))))))))))))))))
(.reject ⟨411, of_decide_eq_true rfl⟩))))))))))))))
(.reject ⟨60, of_decide_eq_true rfl⟩)))))))))))))))))))))))))))))))))))))))))))
(.reject ⟨306, of_decide_eq_true rfl⟩)))))))))))))))))))))))
(.reject ⟨148, of_decide_eq_true rfl⟩))))))))))))))))))))))))))
(.reject ⟨19, of_decide_eq_true rfl⟩))
private theorem checked319 : Certificate.checkMask projection candidates clauses 35184372088832 0 cert319 = true := by
  decide +kernel
/-- The coverage subtree at node 1; `checked1` gives its partial assignment as masks of
the coordinates fixed true and of those fixed false. -/
noncomputable def cert1 : Certificate 149 1467 991 := .split ⟨45, of_decide_eq_true rfl⟩ cert2 cert319
private theorem checked1 : Certificate.checkMask projection candidates clauses 0 0 cert1 = true := by
  exact Certificate.checkMask_split projection candidates clauses 0 0 35184372088832 35184372088832 ⟨45, of_decide_eq_true rfl⟩ cert2 cert319 (by decide +kernel) checked2 checked319
theorem coverage (r : Row 149) (h : ∀ i, Satisfies (clauses i) r) :
    ∃ j, (fun i ↦ r (projection i)) = candidates j :=
  Certificate.coversMask projection candidates clauses cert1 checked1 r h
end TopologyByExample.Slices.ConnectednessSeparationCovering.Candidates
