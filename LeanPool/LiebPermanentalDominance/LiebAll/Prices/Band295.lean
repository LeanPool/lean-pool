/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band255

/-! # Certified payments for widths 276 through 295 -/

public section
namespace LiebAll.PricesData

/-- Checked payment for width 276, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment276Region0 : Checked :=
  ⟨⟨276, 77, 6123, 6123, 1, 100000000000000000000, 87342738161300000000,
      [(276, 27, 615162074100000000), (276, 37, 75612500000000),
       (276, 39, 121419000000000), (276, 43, 657585700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 276 in the order of their scheduled regions. -/
@[expose] def row276 : List Checked := [payment276Region0]

/-- Checked payment for width 277, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment277Region0 : Checked :=
  ⟨⟨277, 77, 6122, 6122, 1, 100000000000000000000, 15625137347600000000,
      [(276, 17, 67413730900000000), (276, 25, 105527900000000),
       (276, 27, 145399300000000), (276, 29, 207578200000000),
       (276, 31, 298810200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 277 in the order of their scheduled regions. -/
@[expose] def row277 : List Checked := [payment277Region0]

/-- Checked payment for width 278, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment278Region0 : Checked :=
  ⟨⟨278, 77, 6121, 6121, 1, 100000000000000000000, 10000000000000000000,
      [(278, 27, 110806586300000000), (278, 37, 16411200000000),
       (278, 92, 962192300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 278 in the order of their scheduled regions. -/
@[expose] def row278 : List Checked := [payment278Region0]

/-- Checked payment for width 279, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment279Region0 : Checked :=
  ⟨⟨279, 77, 6120, 6120, 1, 100000000000000000000, 17438339751300000000,
      [(278, 8, 312294394400000000), (278, 20, 203888700000000),
       (278, 23, 151565100000000), (278, 25, 204835200000000),
       (278, 27, 292031100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 279 in the order of their scheduled regions. -/
@[expose] def row279 : List Checked := [payment279Region0]

/-- Checked payment for width 280, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment280Region0 : Checked :=
  ⟨⟨280, 77, 6119, 6119, 1, 100000000000000000000, 10000000000000000000,
      [(280, 23, 36030691383600000000), (280, 37, 32197700000000),
       (280, 105, 922509800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 280 in the order of their scheduled regions. -/
@[expose] def row280 : List Checked := [payment280Region0]

/-- Checked payment for width 281, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment281Region0 : Checked :=
  ⟨⟨281, 77, 6118, 6118, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 281 in the order of their scheduled regions. -/
@[expose] def row281 : List Checked := [payment281Region0]

/-- Checked payment for width 282, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment282Region0 : Checked :=
  ⟨⟨282, 77, 6117, 6117, 1, 100000000000000000000, 91028308258700000000,
      [(282, 22, 8971591741200000000), (282, 23, 8971591741200000000),
       (282, 24, 8971591741200000000), (282, 118, 378950000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 282 in the order of their scheduled regions. -/
@[expose] def row282 : List Checked := [payment282Region0]

/-- Checked payment for width 283, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment283Region0 : Checked :=
  ⟨⟨283, 77, 6116, 6116, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 283 in the order of their scheduled regions. -/
@[expose] def row283 : List Checked := [payment283Region0]

/-- Checked payment for width 284, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment284Region0 : Checked :=
  ⟨⟨284, 77, 6115, 6115, 1, 100000000000000000000, 81796144888900000000,
      [(284, 22, 18203755111000000000), (284, 23, 18203755111000000000),
       (284, 24, 11440923365700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 284 in the order of their scheduled regions. -/
@[expose] def row284 : List Checked := [payment284Region0]

/-- Checked payment for width 285, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment285Region0 : Checked :=
  ⟨⟨285, 77, 6114, 6114, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 285 in the order of their scheduled regions. -/
@[expose] def row285 : List Checked := [payment285Region0]

/-- Checked payment for width 286, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment286Region0 : Checked :=
  ⟨⟨286, 77, 6113, 6113, 1, 100000000000000000000, 43837438026800000000,
      [(286, 21, 5878816792100000000), (286, 31, 208170000000000),
       (286, 33, 319088400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 286 in the order of their scheduled regions. -/
@[expose] def row286 : List Checked := [payment286Region0]

/-- Checked payment for width 287, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment287Region0 : Checked :=
  ⟨⟨287, 77, 6112, 6112, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 287 in the order of their scheduled regions. -/
@[expose] def row287 : List Checked := [payment287Region0]

/-- Checked payment for width 288, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment288Region0 : Checked :=
  ⟨⟨288, 77, 6111, 6111, 1, 100000000000000000000, 50670204939000000000,
      [(288, 19, 870919294700000000), (288, 28, 170655600000000),
       (288, 29, 336342300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 288 in the order of their scheduled regions. -/
@[expose] def row288 : List Checked := [payment288Region0]

/-- Checked payment for width 289, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment289Region0 : Checked :=
  ⟨⟨289, 77, 6110, 6110, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 289 in the order of their scheduled regions. -/
@[expose] def row289 : List Checked := [payment289Region0]

/-- Checked payment for width 290, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment290Region0 : Checked :=
  ⟨⟨290, 77, 6109, 6109, 1, 100000000000000000000, 28184180756900000000,
      [(290, 21, 53230326000000000), (290, 28, 242570200000000),
       (290, 29, 262806100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 290 in the order of their scheduled regions. -/
@[expose] def row290 : List Checked := [payment290Region0]

/-- Checked payment for width 291, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment291Region0 : Checked :=
  ⟨⟨291, 77, 6108, 6108, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 291 in the order of their scheduled regions. -/
@[expose] def row291 : List Checked := [payment291Region0]

/-- Checked payment for width 292, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment292Region0 : Checked :=
  ⟨⟨292, 77, 6107, 6107, 1, 100000000000000000000, 22069482706500000000,
      [(292, 17, 3303529800000000), (292, 22, 107983500000000),
       (292, 24, 49328900000000), (292, 25, 199746800000000),
       (292, 27, 395929700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 292 in the order of their scheduled regions. -/
@[expose] def row292 : List Checked := [payment292Region0]

/-- Checked payment for width 293, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment293Region0 : Checked :=
  ⟨⟨293, 77, 6106, 6106, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 293 in the order of their scheduled regions. -/
@[expose] def row293 : List Checked := [payment293Region0]

/-- Checked payment for width 294, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment294Region0 : Checked :=
  ⟨⟨294, 77, 6105, 6105, 1, 100000000000000000000, 24210540373800000000,
      [(294, 17, 314847600000000), (294, 20, 4170100000000),
       (294, 23, 640784500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 294 in the order of their scheduled regions. -/
@[expose] def row294 : List Checked := [payment294Region0]

/-- Checked payment for width 295, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment295Region0 : Checked :=
  ⟨⟨295, 77, 6104, 6104, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 295 in the order of their scheduled regions. -/
@[expose] def row295 : List Checked := [payment295Region0]

end LiebAll.PricesData
