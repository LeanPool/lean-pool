/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band175

/-! # Certified payments for widths 196 through 215 -/

public section
namespace LiebAll.PricesData

/-- Checked payment for width 196, region 0 of the schedule, with height-index cap 62. -/
@[expose] def payment196Region0 : Checked :=
  ⟨⟨196, 62, 6203, 6203, 1, 100000000000000000000, 39327361345300000000,
      [(194, 27, 5098445800000000), (194, 36, 77581000000000),
       (194, 39, 152448300000000), (194, 42, 297014000000000),
       (194, 45, 314758000000000), (196, 31, 884552098700000000),
       (196, 50, 1879900000000), (196, 51, 1812100000000),
       (196, 53, 3646000000000), (196, 95, 999478800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 196 in the order of their scheduled regions. -/
@[expose] def row196 : List Checked := [payment196Region0]

/-- Checked payment for width 197, region 0 of the schedule, with height-index cap 62. -/
@[expose] def payment197Region0 : Checked :=
  ⟨⟨197, 62, 6202, 6202, 1, 100000000000000000000, 98580357911200000000,
      [(196, 33, 1419542088700000000), (196, 50, 321431700000000),
       (196, 67, 471505200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 197 in the order of their scheduled regions. -/
@[expose] def row197 : List Checked := [payment197Region0]

/-- Checked payment for width 198, region 0 of the schedule, with height-index cap 63. -/
@[expose] def payment198Region0 : Checked :=
  ⟨⟨198, 63, 6201, 6201, 1, 100000000000000000000, 99999042204500000000,
      [(196, 21, 11793600000000), (196, 24, 20983100000000),
       (196, 32, 177282700000000), (196, 37, 197963900000000),
       (196, 40, 286935500000000), (196, 43, 280106300000000),
       (198, 30, 857795400000000), (198, 31, 857795400000000),
       (198, 32, 680512600000000), (198, 33, 857795400000000),
       (198, 35, 857795400000000), (198, 38, 337320800000000),
       (198, 48, 1734800000000), (198, 62, 17607000000000),
       (198, 64, 32693900000000), (198, 89, 32711600000000),
       (198, 101, 857795400000000), (198, 110, 64211200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 198 in the order of their scheduled regions. -/
@[expose] def row198 : List Checked := [payment198Region0]

/-- Checked payment for width 199, region 0 of the schedule, with height-index cap 63. -/
@[expose] def payment199Region0 : Checked :=
  ⟨⟨199, 63, 6200, 6200, 1, 100000000000000000000, 10000000000000000000,
      [(196, 29, 403405300000000), (196, 43, 567666700000000),
       (198, 33, 1022261024100000000), (198, 52, 14695700000000),
       (198, 54, 13349000000000), (198, 85, 960844600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 199 in the order of their scheduled regions. -/
@[expose] def row199 : List Checked := [payment199Region0]

/-- Checked payment for width 200, region 0 of the schedule, with height-index cap 63. -/
@[expose] def payment200Region0 : Checked :=
  ⟨⟨200, 63, 6199, 6199, 1, 100000000000000000000, 38235593326600000000,
      [(198, 27, 3729523300000000), (198, 35, 80450000000000),
       (198, 38, 112301200000000), (198, 40, 133908900000000),
       (198, 43, 263759500000000), (198, 45, 265161900000000),
       (200, 30, 379163374900000000), (200, 60, 53031900000000),
       (200, 63, 16973400000000), (200, 78, 937968100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 200 in the order of their scheduled regions. -/
@[expose] def row200 : List Checked := [payment200Region0]

/-- Checked payment for width 201, region 0 of the schedule, with height-index cap 64. -/
@[expose] def payment201Region0 : Checked :=
  ⟨⟨201, 64, 6198, 6198, 1, 100000000000000000000, 70202781595400000000,
      [(198, 10, 29797118404500000000), (198, 11, 29797118404500000000),
       (198, 13, 16005842498800000000), (200, 34, 13114165912100000000),
       (200, 54, 70751900000000), (200, 56, 83478000000000),
       (200, 63, 730921400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 201 in the order of their scheduled regions. -/
@[expose] def row201 : List Checked := [payment201Region0]

/-- Checked payment for width 202, region 0 of the schedule, with height-index cap 64. -/
@[expose] def payment202Region0 : Checked :=
  ⟨⟨202, 64, 6197, 6197, 1, 100000000000000000000, 15934238808400000000,
      [(200, 21, 1468340700000000), (200, 32, 17735400000000),
       (200, 35, 17433100000000), (200, 39, 48021400000000),
       (200, 42, 64401400000000), (200, 45, 78001500000000),
       (200, 47, 96449700000000), (200, 50, 180011900000000),
       (200, 52, 164069200000000), (200, 54, 325680400000000),
       (202, 31, 40477876000000000), (202, 75, 1009512600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 202 in the order of their scheduled regions. -/
@[expose] def row202 : List Checked := [payment202Region0]

/-- Checked payment for width 203, region 0 of the schedule, with height-index cap 64. -/
@[expose] def payment203Region0 : Checked :=
  ⟨⟨203, 64, 6196, 6196, 1, 100000000000000000000, 10000000000000000000,
      [(200, 6, 89999910000000000000), (200, 7, 89999910000000000000),
       (200, 8, 89999910000000000000), (200, 28, 103842900000000),
       (200, 31, 140942000000000), (200, 33, 167384500000000),
       (200, 45, 371894400000000), (202, 34, 2543016609600000000),
       (202, 53, 15923400000000), (202, 78, 964259000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 203 in the order of their scheduled regions. -/
@[expose] def row203 : List Checked := [payment203Region0]

/-- Checked payment for width 204, region 0 of the schedule, with height-index cap 65. -/
@[expose] def payment204Region0 : Checked :=
  ⟨⟨204, 65, 6195, 6195, 1, 100000000000000000000, 74703757089700000000,
      [(202, 37, 444368000000000), (202, 44, 392468000000000),
       (202, 48, 356566400000000), (204, 30, 56047887200000000),
       (204, 47, 829900000000), (204, 48, 268400000000),
       (204, 93, 1007997400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 204 in the order of their scheduled regions. -/
@[expose] def row204 : List Checked := [payment204Region0]

/-- Checked payment for width 205, region 0 of the schedule, with height-index cap 65. -/
@[expose] def payment205Region0 : Checked :=
  ⟨⟨205, 65, 6194, 6194, 1, 100000000000000000000, 84420802449600000000,
      [(204, 34, 15579097550300000000), (204, 99, 863647600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 205 in the order of their scheduled regions. -/
@[expose] def row205 : List Checked := [payment205Region0]

/-- Checked payment for width 206, region 0 of the schedule, with height-index cap 65. -/
@[expose] def payment206Region0 : Checked :=
  ⟨⟨206, 65, 6193, 6193, 1, 100000000000000000000, 99998201535400000000,
      [(204, 21, 1698464500000000), (204, 24, 486939300000000),
       (204, 32, 133632100000000), (204, 35, 82129300000000),
       (204, 39, 400391300000000), (204, 42, 280502500000000),
       (206, 30, 1698464500000000), (206, 31, 1698464500000000),
       (206, 32, 1564832300000000), (206, 34, 1698464500000000),
       (206, 36, 1698464500000000), (206, 48, 2053600000000),
       (206, 50, 2346300000000), (206, 51, 2161000000000),
       (206, 53, 965500000000), (206, 59, 55456700000000),
       (206, 80, 944070900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 206 in the order of their scheduled regions. -/
@[expose] def row206 : List Checked := [payment206Region0]

/-- Checked payment for width 207, region 0 of the schedule, with height-index cap 66. -/
@[expose] def payment207Region0 : Checked :=
  ⟨⟨207, 66, 6192, 6192, 1, 100000000000000000000, 37195217587300000000,
      [(204, 12, 62804682412600000000), (204, 13, 62804682412600000000),
       (204, 14, 62804682412600000000), (204, 16, 13423976170600000000),
       (204, 34, 291249700000000), (204, 37, 138627500000000),
       (206, 34, 31654288315300000000), (206, 56, 31392300000000),
       (206, 58, 36644300000000), (206, 70, 887700900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 207 in the order of their scheduled regions. -/
@[expose] def row207 : List Checked := [payment207Region0]

/-- Checked payment for width 208, region 0 of the schedule, with height-index cap 66. -/
@[expose] def payment208Region0 : Checked :=
  ⟨⟨208, 66, 6191, 6191, 1, 100000000000000000000, 27276550965900000000,
      [(206, 37, 295199200000000), (206, 43, 62944900000000),
       (206, 45, 66642200000000), (206, 47, 99153100000000),
       (206, 50, 115886500000000), (206, 53, 548911700000000),
       (208, 31, 664993500000000), (208, 45, 282100000000),
       (208, 74, 1009527400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 208 in the order of their scheduled regions. -/
@[expose] def row208 : List Checked := [payment208Region0]

/-- Checked payment for width 209, region 0 of the schedule, with height-index cap 66. -/
@[expose] def payment209Region0 : Checked :=
  ⟨⟨209, 66, 6190, 6190, 1, 100000000000000000000, 68741191587300000000,
      [(206, 8, 31258708412600000000), (206, 9, 31258708412600000000),
       (206, 10, 31258708412600000000), (206, 11, 31258708412600000000),
       (206, 12, 28646437706600000000), (208, 35, 31258708412600000000),
       (208, 67, 841769300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 209 in the order of their scheduled regions. -/
@[expose] def row209 : List Checked := [payment209Region0]

/-- Checked payment for width 210, region 0 of the schedule, with height-index cap 67. -/
@[expose] def payment210Region0 : Checked :=
  ⟨⟨210, 67, 6189, 6189, 1, 100000000000000000000, 99966845687800000000,
      [(208, 37, 33054312100000000), (208, 114, 504168500000000),
       (210, 31, 19066029300000000), (210, 46, 333100000000),
       (210, 48, 486800000000), (210, 50, 727200000000),
       (210, 52, 1093500000000), (210, 54, 1644100000000),
       (210, 97, 1005047400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 210 in the order of their scheduled regions. -/
@[expose] def row210 : List Checked := [payment210Region0]

/-- Checked payment for width 211, region 0 of the schedule, with height-index cap 67. -/
@[expose] def payment211Region0 : Checked :=
  ⟨⟨211, 67, 6188, 6188, 1, 100000000000000000000, 21032884514000000000,
      [(208, 12, 78967015485900000000), (208, 13, 78967015485900000000),
       (208, 14, 72911356838400000000), (208, 34, 181174300000000),
       (208, 36, 173080000000000), (208, 39, 321587300000000),
       (210, 36, 2593074110600000000), (210, 55, 11652500000000),
       (210, 57, 25027600000000), (210, 88, 943986500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 211 in the order of their scheduled regions. -/
@[expose] def row211 : List Checked := [payment211Region0]

/-- Checked payment for width 212, region 0 of the schedule, with height-index cap 67. -/
@[expose] def payment212Region0 : Checked :=
  ⟨⟨212, 67, 6187, 6187, 1, 100000000000000000000, 77879530361500000000,
      [(210, 39, 1180955700000000), (210, 45, 265342000000000),
       (210, 47, 271923300000000), (212, 29, 23104720400000000),
       (212, 44, 181100000000), (212, 45, 330000000000),
       (212, 47, 767700000000), (212, 50, 1362400000000),
       (212, 51, 793600000000), (212, 53, 2030000000000),
       (212, 55, 3037900000000), (212, 111, 1000901900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 212 in the order of their scheduled regions. -/
@[expose] def row212 : List Checked := [payment212Region0]

/-- Checked payment for width 213, region 0 of the schedule, with height-index cap 68. -/
@[expose] def payment213Region0 : Checked :=
  ⟨⟨213, 68, 6186, 6186, 1, 100000000000000000000, 83090613629200000000,
      [(210, 15, 16909286370700000000), (210, 16, 16909286370700000000),
       (210, 17, 6158794027300000000), (210, 34, 222586800000000),
       (212, 35, 16909286370700000000), (212, 37, 16909286370700000000),
       (212, 58, 58282300000000), (212, 78, 851765400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 213 in the order of their scheduled regions. -/
@[expose] def row213 : List Checked := [payment213Region0]

/-- Checked payment for width 214, region 0 of the schedule, with height-index cap 68. -/
@[expose] def payment214Region0 : Checked :=
  ⟨⟨214, 68, 6185, 6185, 1, 100000000000000000000, 99970291427600000000,
      [(212, 37, 29608572300000000), (212, 51, 505794600000000),
       (214, 30, 29608572300000000), (214, 44, 112300000000),
       (214, 46, 328600000000), (214, 48, 479500000000),
       (214, 50, 727600000000), (214, 52, 376300000000),
       (214, 57, 2461800000000), (214, 59, 4321600000000),
       (214, 61, 6850500000000), (214, 70, 988066500000000),
       (214, 124, 5739400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 214 in the order of their scheduled regions. -/
@[expose] def row214 : List Checked := [payment214Region0]

/-- Checked payment for width 215, region 0 of the schedule, with height-index cap 68. -/
@[expose] def payment215Region0 : Checked :=
  ⟨⟨215, 68, 6184, 6184, 1, 100000000000000000000, 19994608202300000000,
      [(212, 12, 37293358499400000000), (212, 30, 47076900000000),
       (212, 32, 115259400000000), (212, 35, 270224100000000),
       (212, 41, 352902600000000), (214, 36, 408449850200000000),
       (214, 54, 21819700000000), (214, 55, 782200000000),
       (214, 57, 20706300000000), (214, 72, 947448900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 215 in the order of their scheduled regions. -/
@[expose] def row215 : List Checked := [payment215Region0]

end LiebAll.PricesData
