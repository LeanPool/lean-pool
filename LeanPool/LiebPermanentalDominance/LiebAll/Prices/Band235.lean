/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band195

/-! # Certified payments for widths 216 through 235 -/

public section
namespace LiebAll.PricesData

/-- Checked payment for width 216, region 0 of the schedule, with height-index cap 69. -/
@[expose] def payment216Region0 : Checked :=
  ⟨⟨216, 69, 6183, 6183, 1, 100000000000000000000, 50878711012400000000,
      [(214, 39, 14351021800000000), (214, 49, 31320100000000),
       (214, 51, 207827800000000), (214, 54, 205047600000000),
       (214, 57, 354937700000000), (216, 29, 7480609100000000),
       (216, 45, 90000000000), (216, 46, 59800000000),
       (216, 48, 133600000000), (216, 51, 454300000000),
       (216, 89, 1009132400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 216 in the order of their scheduled regions. -/
@[expose] def row216 : List Checked := [payment216Region0]

/-- Checked payment for width 217, region 0 of the schedule, with height-index cap 69. -/
@[expose] def payment217Region0 : Checked :=
  ⟨⟨217, 69, 6182, 6182, 1, 100000000000000000000, 26027372251900000000,
      [(214, 15, 33534179666900000000), (214, 34, 136971200000000),
       (214, 36, 118572600000000), (214, 40, 503741400000000),
       (216, 36, 2440452453400000000), (216, 55, 10014700000000),
       (216, 57, 15024900000000), (216, 87, 963944500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 217 in the order of their scheduled regions. -/
@[expose] def row217 : List Checked := [payment217Region0]

/-- Checked payment for width 218, region 0 of the schedule, with height-index cap 69. -/
@[expose] def payment218Region0 : Checked :=
  ⟨⟨218, 69, 6181, 6181, 1, 100000000000000000000, 99998476460800000000,
      [(216, 41, 1423539100000000), (216, 120, 503282400000000),
       (218, 29, 1423539100000000), (218, 30, 1423539100000000),
       (218, 32, 697756300000000), (218, 44, 217200000000),
       (218, 46, 313200000000), (218, 48, 477600000000),
       (218, 50, 736300000000), (218, 51, 18100000000),
       (218, 55, 1690000000000), (218, 57, 2924800000000),
       (218, 98, 1000009500000000), (218, 128, 3189700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 218 in the order of their scheduled regions. -/
@[expose] def row218 : List Checked := [payment218Region0]

/-- Checked payment for width 219, region 0 of the schedule, with height-index cap 70. -/
@[expose] def payment219Region0 : Checked :=
  ⟨⟨219, 70, 6180, 6180, 1, 100000000000000000000, 29567076507500000000,
      [(216, 18, 49989316900000000), (216, 30, 46962200000000),
       (216, 35, 189866800000000), (216, 39, 162129000000000),
       (216, 41, 181901100000000), (216, 44, 323764800000000),
       (218, 36, 1414815040900000000), (218, 55, 8441800000000),
       (218, 106, 989147000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 219 in the order of their scheduled regions. -/
@[expose] def row219 : List Checked := [payment219Region0]

/-- Checked payment for width 220, region 0 of the schedule, with height-index cap 70. -/
@[expose] def payment220Region0 : Checked :=
  ⟨⟨220, 70, 6179, 6179, 1, 100000000000000000000, 10000000000000000000,
      [(218, 38, 5771435400000000), (218, 50, 28548900000000),
       (218, 51, 17122400000000), (218, 84, 922252800000000),
       (220, 31, 181701900000000), (220, 45, 19100000000),
       (220, 47, 13700000000), (220, 49, 53400000000),
       (220, 64, 7134300000000), (220, 72, 1002753900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 220 in the order of their scheduled regions. -/
@[expose] def row220 : List Checked := [payment220Region0]

/-- Checked payment for width 221, region 0 of the schedule, with height-index cap 70. -/
@[expose] def payment221Region0 : Checked :=
  ⟨⟨221, 70, 6178, 6178, 1, 100000000000000000000, 92505989440500000000,
      [(218, 15, 5668644993000000000), (218, 30, 220906300000000),
       (218, 32, 168466800000000), (220, 34, 7493910559400000000),
       (220, 36, 7493910559400000000), (220, 55, 41625800000000),
       (220, 59, 597500000000), (220, 61, 88389700000000),
       (220, 71, 632476900000000), (220, 123, 174249900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 221 in the order of their scheduled regions. -/
@[expose] def row221 : List Checked := [payment221Region0]

/-- Checked payment for width 222, region 0 of the schedule, with height-index cap 71. -/
@[expose] def payment222Region0 : Checked :=
  ⟨⟨222, 71, 6177, 6177, 1, 100000000000000000000, 99986861111300000000,
      [(220, 42, 13038888600000000), (220, 52, 193799200000000),
       (220, 54, 212099500000000), (220, 65, 248849900000000),
       (222, 29, 1316647000000000), (222, 43, 39800000000),
       (222, 44, 64300000000), (222, 46, 99800000000),
       (222, 48, 123100000000), (222, 52, 265900000000),
       (222, 54, 304900000000), (222, 55, 575800000000),
       (222, 57, 1007600000000), (222, 59, 1397200000000),
       (222, 81, 1005628800000000), (222, 131, 394400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 222 in the order of their scheduled regions. -/
@[expose] def row222 : List Checked := [payment222Region0]

/-- Checked payment for width 223, region 0 of the schedule, with height-index cap 71. -/
@[expose] def payment223Region0 : Checked :=
  ⟨⟨223, 71, 6176, 6176, 1, 100000000000000000000, 93718354610200000000,
      [(220, 18, 6281545389700000000), (220, 20, 3225707863200000000),
       (220, 35, 375507100000000), (222, 36, 6281545389700000000),
       (222, 55, 22046800000000), (222, 86, 945124000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 223 in the order of their scheduled regions. -/
@[expose] def row223 : List Checked := [payment223Region0]

/-- Checked payment for width 224, region 0 of the schedule, with height-index cap 71. -/
@[expose] def payment224Region0 : Checked :=
  ⟨⟨224, 71, 6175, 6175, 1, 100000000000000000000, 80190535268700000000,
      [(222, 38, 42117624200000000), (222, 49, 174850300000000),
       (222, 51, 204065600000000), (222, 53, 295385900000000),
       (224, 29, 1495799100000000), (224, 43, 96600000000),
       (224, 44, 51900000000), (224, 46, 18700000000),
       (224, 47, 284000000000), (224, 80, 1009418500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 224 in the order of their scheduled regions. -/
@[expose] def row224 : List Checked := [payment224Region0]

/-- Checked payment for width 225, region 0 of the schedule, with height-index cap 72. -/
@[expose] def payment225Region0 : Checked :=
  ⟨⟨225, 72, 6174, 6174, 1, 100000000000000000000, 17540040164400000000,
      [(222, 20, 15640100345600000000), (222, 39, 62325600000000),
       (222, 41, 62915100000000), (222, 43, 8788100000000),
       (222, 45, 204801500000000), (222, 48, 234989600000000),
       (222, 51, 316836800000000), (224, 36, 51626800000000),
       (224, 56, 1488900000000), (224, 57, 2937500000000),
       (224, 94, 999291200000000), (224, 128, 5551600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 225 in the order of their scheduled regions. -/
@[expose] def row225 : List Checked := [payment225Region0]

/-- Checked payment for width 226, region 0 of the schedule, with height-index cap 72. -/
@[expose] def payment226Region0 : Checked :=
  ⟨⟨226, 72, 6173, 6173, 1, 100000000000000000000, 99888531993200000000,
      [(224, 39, 111368006700000000), (224, 51, 124658600000000),
       (224, 53, 258962000000000), (224, 66, 276035900000000),
       (226, 29, 1293256000000000), (226, 43, 53000000000),
       (226, 44, 51800000000), (226, 46, 91800000000),
       (226, 48, 140000000000), (226, 126, 1009569600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 226 in the order of their scheduled regions. -/
@[expose] def row226 : List Checked := [payment226Region0]

/-- Checked payment for width 227, region 0 of the schedule, with height-index cap 72. -/
@[expose] def payment227Region0 : Checked :=
  ⟨⟨227, 72, 6172, 6172, 1, 100000000000000000000, 97485845190300000000,
      [(224, 17, 2514054809600000000), (224, 18, 2514054809600000000),
       (224, 20, 2514054809600000000), (224, 22, 699570285700000000),
       (224, 35, 257043900000000), (226, 35, 2513797765600000000),
       (226, 114, 979969600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 227 in the order of their scheduled regions. -/
@[expose] def row227 : List Checked := [payment227Region0]

/-- Checked payment for width 228, region 0 of the schedule, with height-index cap 73. -/
@[expose] def payment228Region0 : Checked :=
  ⟨⟨228, 73, 6171, 6171, 1, 100000000000000000000, 23320204777600000000,
      [(226, 42, 1412845600000000), (226, 51, 25869900000000),
       (226, 54, 35659500000000), (226, 56, 39746600000000),
       (226, 58, 63659700000000), (226, 79, 800828300000000),
       (228, 29, 209325200000000), (228, 43, 6900000000),
       (228, 45, 7100000000), (228, 46, 11900000000),
       (228, 80, 1009960400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 228 in the order of their scheduled regions. -/
@[expose] def row228 : List Checked := [payment228Region0]

/-- Checked payment for width 229, region 0 of the schedule, with height-index cap 73. -/
@[expose] def payment229Region0 : Checked :=
  ⟨⟨229, 73, 6170, 6170, 1, 100000000000000000000, 98188616826800000000,
      [(226, 20, 270086749200000000), (226, 32, 81447300000000),
       (226, 35, 310694900000000), (226, 41, 316337200000000),
       (228, 35, 1810972478200000000), (228, 77, 926921900000000),
       (228, 129, 65484900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 229 in the order of their scheduled regions. -/
@[expose] def row229 : List Checked := [payment229Region0]

/-- Checked payment for width 230, region 0 of the schedule, with height-index cap 73. -/
@[expose] def payment230Region0 : Checked :=
  ⟨⟨230, 73, 6169, 6169, 1, 100000000000000000000, 99961812029800000000,
      [(228, 38, 38087970100000000), (228, 50, 260245900000000),
       (228, 124, 503102300000000), (230, 30, 443884900000000),
       (230, 43, 60500000000), (230, 44, 40000000000),
       (230, 46, 91200000000), (230, 100, 1009718200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 230 in the order of their scheduled regions. -/
@[expose] def row230 : List Checked := [payment230Region0]

/-- Checked payment for width 231, region 0 of the schedule, with height-index cap 73. -/
@[expose] def payment231Region0 : Checked :=
  ⟨⟨231, 73, 6168, 6168, 1, 100000000000000000000, 97506059713900000000,
      [(228, 18, 2493840286000000000), (228, 20, 2493840286000000000),
       (228, 22, 1064623265200000000), (228, 40, 185098400000000),
       (230, 35, 2493840286000000000), (230, 86, 980742600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 231 in the order of their scheduled regions. -/
@[expose] def row231 : List Checked := [payment231Region0]

/-- Checked payment for width 232, region 0 of the schedule, with height-index cap 74. -/
@[expose] def payment232Region0 : Checked :=
  ⟨⟨232, 74, 6167, 6167, 1, 100000000000000000000, 22603133756800000000,
      [(230, 41, 21886768100000000), (230, 54, 42063500000000),
       (230, 56, 38418700000000), (230, 58, 61113700000000),
       (230, 116, 802244300000000), (232, 28, 589463400000000),
       (232, 43, 6800000000), (232, 45, 8700000000),
       (232, 46, 8400000000), (232, 48, 17100000000),
       (232, 50, 25800000000), (232, 52, 27400000000),
       (232, 53, 54100000000), (232, 70, 1009838700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 232 in the order of their scheduled regions. -/
@[expose] def row232 : List Checked := [payment232Region0]

/-- Checked payment for width 233, region 0 of the schedule, with height-index cap 74. -/
@[expose] def payment233Region0 : Checked :=
  ⟨⟨233, 74, 6166, 6166, 1, 100000000000000000000, 98206506268800000000,
      [(230, 20, 147411191400000000), (230, 32, 154489000000000),
       (230, 37, 556216800000000), (230, 44, 20694300000000),
       (232, 35, 1793393731100000000), (232, 85, 992879400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 233 in the order of their scheduled regions. -/
@[expose] def row233 : List Checked := [payment233Region0]

/-- Checked payment for width 234, region 0 of the schedule, with height-index cap 74. -/
@[expose] def payment234Region0 : Checked :=
  ⟨⟨234, 74, 6165, 6165, 1, 100000000000000000000, 99855103583100000000,
      [(232, 38, 144796416800000000), (232, 50, 195679300000000),
       (232, 97, 508399900000000), (234, 30, 426408900000000),
       (234, 42, 40000000000), (234, 44, 58800000000),
       (234, 46, 88700000000), (234, 48, 102900000000),
       (234, 49, 175300000000), (234, 51, 256800000000),
       (234, 53, 402000000000), (234, 93, 1008789500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 234 in the order of their scheduled regions. -/
@[expose] def row234 : List Checked := [payment234Region0]

/-- Checked payment for width 235, region 0 of the schedule, with height-index cap 75. -/
@[expose] def payment235Region0 : Checked :=
  ⟨⟨235, 75, 6164, 6164, 1, 100000000000000000000, 10000000000000000000,
      [(232, 22, 5028502700000000), (232, 32, 234700000000),
       (232, 34, 11403100000000), (232, 37, 16337600000000),
       (232, 42, 69842800000000), (232, 45, 496000000000),
       (232, 47, 114855600000000), (232, 50, 105608700000000),
       (232, 53, 164951500000000), (232, 116, 505176000000000),
       (234, 34, 3248740700000000), (234, 50, 638000000000),
       (234, 53, 499600000000), (234, 55, 689700000000),
       (234, 57, 1004400000000), (234, 61, 4119600000000),
       (234, 63, 2413200000000), (234, 65, 4567400000000),
       (234, 70, 23461000000000), (234, 72, 50475600000000),
       (234, 94, 921725000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 235 in the order of their scheduled regions. -/
@[expose] def row235 : List Checked := [payment235Region0]

end LiebAll.PricesData
