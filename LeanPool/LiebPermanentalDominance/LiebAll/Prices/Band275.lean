/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band235

/-! # Certified payments for widths 256 through 275 -/

public section
namespace LiebAll.PricesData

/-- Checked payment for width 256, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment256Region0 : Checked :=
  ⟨⟨256, 77, 6143, 6143, 1, 100000000000000000000, 23480378367800000000,
      [(254, 34, 209984700000000), (254, 38, 102643200000000),
       (254, 40, 39384900000000), (254, 44, 201611200000000),
       (254, 156, 456912000000000), (256, 29, 222552600000000),
       (256, 39, 84000000000), (256, 41, 125500000000),
       (256, 132, 1009619100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 256 in the order of their scheduled regions. -/
@[expose] def row256 : List Checked := [payment256Region0]

/-- Checked payment for width 257, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment257Region0 : Checked :=
  ⟨⟨257, 77, 6142, 6142, 1, 100000000000000000000, 10000000000000000000,
      [(254, 28, 495937100000000), (256, 32, 5121921439500000000),
       (256, 48, 14916700000000), (256, 75, 967975500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 257 in the order of their scheduled regions. -/
@[expose] def row257 : List Checked := [payment257Region0]

/-- Checked payment for width 258, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment258Region0 : Checked :=
  ⟨⟨258, 77, 6141, 6141, 1, 100000000000000000000, 23007945023800000000,
      [(256, 19, 2081362000000000), (256, 26, 1905100000000),
       (256, 30, 113620100000000), (256, 33, 71427400000000),
       (256, 35, 90476400000000), (256, 37, 162585600000000),
       (256, 40, 240536500000000), (256, 41, 265199800000000),
       (258, 27, 3305207100000000), (258, 39, 155600000000),
       (258, 41, 225800000000), (258, 42, 193300000000),
       (258, 44, 439900000000), (258, 46, 719200000000),
       (258, 47, 563000000000), (258, 150, 1007417700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 258 in the order of their scheduled regions. -/
@[expose] def row258 : List Checked := [payment258Region0]

/-- Checked payment for width 259, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment259Region0 : Checked :=
  ⟨⟨259, 77, 6140, 6140, 1, 100000000000000000000, 98960446333500000000,
      [(258, 31, 1039453666400000000), (258, 36, 1039453666400000000),
       (258, 93, 545192300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 259 in the order of their scheduled regions. -/
@[expose] def row259 : List Checked := [payment259Region0]

/-- Checked payment for width 260, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment260Region0 : Checked :=
  ⟨⟨260, 77, 6139, 6139, 1, 100000000000000000000, 36880975846800000000,
      [(258, 27, 388316100000000), (258, 31, 159211600000000),
       (258, 33, 203128100000000), (258, 35, 290144300000000),
       (260, 28, 2456872700000000), (260, 39, 485800000000),
       (260, 40, 363800000000), (260, 44, 996500000000),
       (260, 45, 998600000000), (260, 47, 2398500000000),
       (260, 127, 1002311300000000), (260, 168, 1662500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 260 in the order of their scheduled regions. -/
@[expose] def row260 : List Checked := [payment260Region0]

/-- Checked payment for width 261, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment261Region0 : Checked :=
  ⟨⟨261, 77, 6138, 6138, 1, 100000000000000000000, 39654638045700000000,
      [(260, 30, 45316173836100000000), (260, 45, 110652900000000),
       (260, 50, 684288300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 261 in the order of their scheduled regions. -/
@[expose] def row261 : List Checked := [payment261Region0]

/-- Checked payment for width 262, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment262Region0 : Checked :=
  ⟨⟨262, 77, 6137, 6137, 1, 100000000000000000000, 21193243840100000000,
      [(260, 15, 6962406661300000000), (260, 29, 130724800000000),
       (260, 31, 141585000000000), (260, 34, 408859000000000),
       (260, 35, 75410200000000), (262, 25, 7941406600000000),
       (262, 37, 9400000000), (262, 42, 566800000000),
       (262, 43, 695200000000), (262, 45, 931400000000),
       (262, 46, 2409600000000), (262, 54, 1002991600000000),
       (262, 171, 1854000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 262 in the order of their scheduled regions. -/
@[expose] def row262 : List Checked := [payment262Region0]

/-- Checked payment for width 263, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment263Region0 : Checked :=
  ⟨⟨263, 77, 6136, 6136, 1, 100000000000000000000, 59179471785500000000,
      [(262, 29, 40820428214400000000), (262, 60, 603255600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 263 in the order of their scheduled regions. -/
@[expose] def row263 : List Checked := [payment263Region0]

/-- Checked payment for width 264, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment264Region0 : Checked :=
  ⟨⟨264, 77, 6135, 6135, 1, 100000000000000000000, 17133736339100000000,
      [(262, 10, 82866163660800000000), (262, 11, 23139289353200000000),
       (262, 26, 113308700000000), (262, 28, 125354500000000),
       (262, 30, 133120400000000), (262, 32, 381564900000000),
       (264, 26, 29551111800000000), (264, 38, 510400000000),
       (264, 167, 1008413000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 264 in the order of their scheduled regions. -/
@[expose] def row264 : List Checked := [payment264Region0]

/-- Checked payment for width 265, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment265Region0 : Checked :=
  ⟨⟨265, 77, 6134, 6134, 1, 100000000000000000000, 83053053825700000000,
      [(264, 31, 983435975000000000), (264, 41, 308808200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 265 in the order of their scheduled regions. -/
@[expose] def row265 : List Checked := [payment265Region0]

/-- Checked payment for width 266, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment266Region0 : Checked :=
  ⟨⟨266, 77, 6133, 6133, 1, 100000000000000000000, 99976731208000000000,
      [(266, 28, 23168791900000000), (266, 38, 5500100000000),
       (266, 40, 8492300000000), (266, 80, 985107600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 266 in the order of their scheduled regions. -/
@[expose] def row266 : List Checked := [payment266Region0]

/-- Checked payment for width 267, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment267Region0 : Checked :=
  ⟨⟨267, 77, 6132, 6132, 1, 100000000000000000000, 96095028986100000000,
      [(266, 29, 116289368900000000), (266, 37, 378026000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 267 in the order of their scheduled regions. -/
@[expose] def row267 : List Checked := [payment267Region0]

/-- Checked payment for width 268, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment268Region0 : Checked :=
  ⟨⟨268, 77, 6131, 6131, 1, 100000000000000000000, 14764424244900000000,
      [(266, 5, 85235475755000000000), (266, 6, 85235475755000000000),
       (266, 7, 85235475755000000000), (266, 8, 85235475755000000000),
       (266, 9, 6917447607400000000), (266, 24, 252750500000000),
       (266, 26, 263117800000000), (268, 26, 61260306400000000),
       (268, 38, 1484800000000), (268, 39, 1492700000000),
       (268, 95, 1004232500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 268 in the order of their scheduled regions. -/
@[expose] def row268 : List Checked := [payment268Region0]

/-- Checked payment for width 269, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment269Region0 : Checked :=
  ⟨⟨269, 77, 6130, 6130, 1, 100000000000000000000, 54689187629000000000,
      [(268, 29, 10616956500000000), (268, 35, 255474400000000),
       (268, 37, 299040900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 269 in the order of their scheduled regions. -/
@[expose] def row269 : List Checked := [payment269Region0]

/-- Checked payment for width 270, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment270Region0 : Checked :=
  ⟨⟨270, 77, 6129, 6129, 1, 100000000000000000000, 10000000000000000000,
      [(268, 20, 272099800000000), (268, 31, 407410200000000),
       (270, 24, 856763249000000000), (270, 38, 2088400000000),
       (270, 39, 1493700000000), (270, 42, 7608500000000),
       (270, 44, 6351800000000), (270, 109, 989172800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 270 in the order of their scheduled regions. -/
@[expose] def row270 : List Checked := [payment270Region0]

/-- Checked payment for width 271, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment271Region0 : Checked :=
  ⟨⟨271, 77, 6128, 6128, 1, 100000000000000000000, 30615509058700000000,
      [(270, 30, 324102400000000), (270, 33, 169055700000000),
       (270, 35, 207108100000000), (270, 37, 307831500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 271 in the order of their scheduled regions. -/
@[expose] def row271 : List Checked := [payment271Region0]

/-- Checked payment for width 272, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment272Region0 : Checked :=
  ⟨⟨272, 77, 6127, 6127, 1, 100000000000000000000, 10000000000000000000,
      [(270, 31, 255986000000000), (272, 26, 100206920700000000),
       (272, 37, 2570300000000), (272, 39, 4004500000000),
       (272, 60, 997690800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 272 in the order of their scheduled regions. -/
@[expose] def row272 : List Checked := [payment272Region0]

/-- Checked payment for width 273, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment273Region0 : Checked :=
  ⟨⟨273, 77, 6126, 6126, 1, 100000000000000000000, 17023916425600000000,
      [(272, 21, 2891728500000000), (272, 27, 47038400000000),
       (272, 29, 74533600000000), (272, 31, 110431300000000),
       (272, 33, 143486200000000), (272, 35, 210799500000000),
       (272, 37, 311502000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 273 in the order of their scheduled regions. -/
@[expose] def row273 : List Checked := [payment273Region0]

/-- Checked payment for width 274, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment274Region0 : Checked :=
  ⟨⟨274, 77, 6125, 6125, 1, 100000000000000000000, 10000000000000000000,
      [(274, 29, 3840017100000000), (274, 37, 4625600000000),
       (274, 39, 7394000000000), (274, 175, 987841000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 274 in the order of their scheduled regions. -/
@[expose] def row274 : List Checked := [payment274Region0]

/-- Checked payment for width 275, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment275Region0 : Checked :=
  ⟨⟨275, 77, 6124, 6124, 1, 100000000000000000000, 28056295931500000000,
      [(274, 24, 314468800000000), (274, 27, 154198300000000),
       (274, 29, 210065900000000), (274, 31, 296949700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 275 in the order of their scheduled regions. -/
@[expose] def row275 : List Checked := [payment275Region0]

end LiebAll.PricesData
