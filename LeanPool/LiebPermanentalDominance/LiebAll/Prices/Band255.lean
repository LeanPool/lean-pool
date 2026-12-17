/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band215

/-! # Certified payments for widths 236 through 255 -/

public section
namespace LiebAll.PricesData

/-- Checked payment for width 236, region 0 of the schedule, with height-index cap 75. -/
@[expose] def payment236Region0 : Checked :=
  ⟨⟨236, 75, 6163, 6163, 1, 100000000000000000000, 99986398237200000000,
      [(234, 41, 13501762700000000), (234, 52, 193480900000000),
       (234, 53, 27882100000000), (234, 55, 188188000000000),
       (234, 117, 396830600000000), (236, 30, 36607100000000),
       (236, 121, 1009964800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 236 in the order of their scheduled regions. -/
@[expose] def row236 : List Checked := [payment236Region0]

/-- Checked payment for width 237, region 0 of the schedule, with height-index cap 75. -/
@[expose] def payment237Region0 : Checked :=
  ⟨⟨237, 75, 6162, 6162, 1, 100000000000000000000, 12108720831900000000,
      [(234, 20, 11228326340900000000), (234, 38, 40902200000000),
       (234, 40, 25035300000000), (234, 46, 341373600000000),
       (234, 50, 239661400000000), (234, 52, 277217300000000),
       (236, 34, 593357340500000000), (236, 53, 1345500000000),
       (236, 55, 1127800000000), (236, 56, 1872500000000),
       (236, 75, 1003601700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 237 in the order of their scheduled regions. -/
@[expose] def row237 : List Checked := [payment237Region0]

/-- Checked payment for width 238, region 0 of the schedule, with height-index cap 76. -/
@[expose] def payment238Region0 : Checked :=
  ⟨⟨238, 76, 6161, 6161, 1, 100000000000000000000, 36705312441700000000,
      [(236, 43, 25174602700000000), (236, 55, 46716200000000),
       (236, 111, 879258300000000), (238, 28, 76021500000000),
       (238, 41, 300000000), (238, 42, 7600000000),
       (238, 52, 121600000000), (238, 54, 1100000000),
       (238, 55, 70200000000), (238, 57, 100700000000),
       (238, 59, 173100000000), (238, 89, 1009516700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 238 in the order of their scheduled regions. -/
@[expose] def row238 : List Checked := [payment238Region0]

/-- Checked payment for width 239, region 0 of the schedule, with height-index cap 76. -/
@[expose] def payment239Region0 : Checked :=
  ⟨⟨239, 76, 6160, 6160, 1, 100000000000000000000, 99820696427000000000,
      [(236, 22, 179203572900000000), (236, 24, 61899640200000000),
       (236, 37, 292934900000000), (236, 40, 162903700000000),
       (236, 42, 268917800000000), (238, 35, 179203572900000000),
       (238, 90, 1003143000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 239 in the order of their scheduled regions. -/
@[expose] def row239 : List Checked := [payment239Region0]

/-- Checked payment for width 240, region 0 of the schedule, with height-index cap 76. -/
@[expose] def payment240Region0 : Checked :=
  ⟨⟨240, 76, 6159, 6159, 1, 100000000000000000000, 99902861434000000000,
      [(238, 40, 97038549400000000), (238, 52, 178319100000000),
       (238, 88, 592077100000000), (240, 29, 59207800000000),
       (240, 40, 16500000000), (240, 42, 24100000000),
       (240, 115, 1009930200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 240 in the order of their scheduled regions. -/
@[expose] def row240 : List Checked := [payment240Region0]

/-- Checked payment for width 241, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment241Region0 : Checked :=
  ⟨⟨241, 77, 6158, 6158, 1, 100000000000000000000, 32959325191800000000,
      [(238, 26, 5938500000000), (238, 39, 143180500000000),
       (238, 43, 69963800000000), (238, 45, 10721900000000),
       (238, 47, 224399700000000), (238, 50, 200675300000000),
       (238, 53, 338319300000000), (240, 34, 110655652200000000),
       (240, 51, 663600000000), (240, 53, 888200000000),
       (240, 55, 1290000000000), (240, 105, 1005842300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 241 in the order of their scheduled regions. -/
@[expose] def row241 : List Checked := [payment241Region0]

/-- Checked payment for width 242, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment242Region0 : Checked :=
  ⟨⟨242, 77, 6157, 6157, 1, 100000000000000000000, 99924245170000000000,
      [(240, 43, 75654814500000000), (240, 55, 116038900000000),
       (240, 90, 652580900000000), (242, 29, 6879900000000),
       (242, 40, 14900000000), (242, 43, 15400000000),
       (242, 137, 1009956000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 242 in the order of their scheduled regions. -/
@[expose] def row242 : List Checked := [payment242Region0]

/-- Checked payment for width 243, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment243Region0 : Checked :=
  ⟨⟨243, 77, 6156, 6156, 1, 100000000000000000000, 99530844118600000000,
      [(240, 22, 469055881300000000), (240, 24, 27823350100000000),
       (240, 35, 16829600000000), (240, 37, 288633900000000),
       (240, 40, 197111900000000), (240, 42, 206022300000000),
       (242, 34, 469055881300000000), (242, 126, 1003355000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 243 in the order of their scheduled regions. -/
@[expose] def row243 : List Checked := [payment243Region0]

/-- Checked payment for width 244, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment244Region0 : Checked :=
  ⟨⟨244, 77, 6155, 6155, 1, 100000000000000000000, 98842438249700000000,
      [(242, 40, 1157461750200000000), (242, 83, 608514400000000),
       (244, 30, 33874000000000), (244, 41, 18400000000),
       (244, 42, 15600000000), (244, 71, 1009933800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 244 in the order of their scheduled regions. -/
@[expose] def row244 : List Checked := [payment244Region0]

/-- Checked payment for width 245, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment245Region0 : Checked :=
  ⟨⟨245, 77, 6154, 6154, 1, 100000000000000000000, 24285949635500000000,
      [(242, 20, 23252956761400000000), (242, 38, 15980800000000),
       (242, 41, 304516200000000), (242, 44, 39656200000000),
       (242, 46, 473263400000000), (244, 33, 446530818100000000),
       (244, 54, 1444900000000), (244, 61, 26352000000000),
       (244, 63, 17616000000000), (244, 90, 955861500000000),
       (244, 144, 6005600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 245 in the order of their scheduled regions. -/
@[expose] def row245 : List Checked := [payment245Region0]

/-- Checked payment for width 246, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment246Region0 : Checked :=
  ⟨⟨246, 77, 6153, 6153, 1, 100000000000000000000, 11916893450500000000,
      [(244, 41, 1746237600000000), (244, 50, 20913800000000),
       (244, 52, 25414100000000), (244, 77, 923098200000000),
       (246, 27, 156196100000000), (246, 40, 2900000000),
       (246, 42, 1800000000), (246, 43, 5100000000),
       (246, 45, 11100000000), (246, 48, 20500000000),
       (246, 49, 10100000000), (246, 51, 20600000000),
       (246, 52, 42200000000), (246, 54, 56600000000),
       (246, 91, 1009821400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 246 in the order of their scheduled regions. -/
@[expose] def row246 : List Checked := [payment246Region0]

/-- Checked payment for width 247, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment247Region0 : Checked :=
  ⟨⟨247, 77, 6152, 6152, 1, 100000000000000000000, 99064803179600000000,
      [(244, 18, 935096820300000000), (244, 19, 935096820300000000),
       (244, 20, 935096820300000000), (244, 22, 935096820300000000),
       (244, 28, 78762100000000), (244, 34, 176016600000000),
       (246, 34, 934920803700000000), (246, 52, 28824800000000),
       (246, 53, 9698300000000), (246, 80, 952745600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 247 in the order of their scheduled regions. -/
@[expose] def row247 : List Checked := [payment247Region0]

/-- Checked payment for width 248, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment248Region0 : Checked :=
  ⟨⟨248, 77, 6151, 6151, 1, 100000000000000000000, 99966582927700000000,
      [(246, 38, 33317072200000000), (246, 47, 180363800000000),
       (246, 117, 423043500000000), (248, 27, 1929689500000000),
       (248, 40, 44200000000), (248, 42, 63500000000),
       (248, 47, 74500000000), (248, 49, 201200000000),
       (248, 50, 310100000000), (248, 52, 540400000000),
       (248, 54, 551300000000), (248, 55, 1471600000000),
       (248, 103, 1006206700000000), (248, 154, 447200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 248 in the order of their scheduled regions. -/
@[expose] def row248 : List Checked := [payment248Region0]

/-- Checked payment for width 249, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment249Region0 : Checked :=
  ⟨⟨249, 77, 6150, 6150, 1, 100000000000000000000, 22952163668600000000,
      [(246, 14, 77047736331300000000), (246, 16, 77047736331300000000),
       (246, 19, 6117557953100000000), (246, 35, 187179200000000),
       (246, 37, 188681000000000), (246, 39, 280536300000000),
       (248, 28, 36180700000000), (248, 42, 2612200000000),
       (248, 45, 2000100000000), (248, 49, 2189400000000),
       (248, 51, 4280500000000), (248, 53, 6905300000000),
       (248, 67, 986307700000000), (248, 150, 5087000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 249 in the order of their scheduled regions. -/
@[expose] def row249 : List Checked := [payment249Region0]

/-- Checked payment for width 250, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment250Region0 : Checked :=
  ⟨⟨250, 77, 6149, 6149, 1, 100000000000000000000, 68166554059600000000,
      [(248, 35, 6476455600000000), (248, 42, 13680400000000),
       (248, 44, 234609400000000), (248, 47, 232318400000000),
       (248, 49, 298541200000000), (250, 28, 623011100000000),
       (250, 40, 42900000000), (250, 41, 67200000000),
       (250, 75, 1009787700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 250 in the order of their scheduled regions. -/
@[expose] def row250 : List Checked := [payment250Region0]

/-- Checked payment for width 251, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment251Region0 : Checked :=
  ⟨⟨251, 77, 6148, 6148, 1, 100000000000000000000, 94797888731600000000,
      [(248, 13, 5202011268300000000), (248, 14, 5202011268300000000),
       (248, 15, 302607689100000000), (250, 33, 5202011268300000000),
       (250, 116, 958567100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 251 in the order of their scheduled regions. -/
@[expose] def row251 : List Checked := [payment251Region0]

/-- Checked payment for width 252, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment252Region0 : Checked :=
  ⟨⟨252, 77, 6147, 6147, 1, 100000000000000000000, 38779605858800000000,
      [(250, 36, 1061452100000000), (250, 46, 121629500000000),
       (250, 48, 276512500000000), (250, 151, 421665900000000),
       (252, 27, 1647369800000000), (252, 40, 63500000000),
       (252, 41, 43500000000), (252, 96, 1009794800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 252 in the order of their scheduled regions. -/
@[expose] def row252 : List Checked := [payment252Region0]

/-- Checked payment for width 253, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment253Region0 : Checked :=
  ⟨⟨253, 77, 6146, 6146, 1, 100000000000000000000, 14330709495900000000,
      [(250, 9, 85669190504000000000), (250, 10, 85669190504000000000),
       (250, 11, 85669190504000000000), (250, 12, 21193817776900000000),
       (250, 30, 209074100000000), (250, 34, 461434500000000),
       (252, 34, 280823268500000000), (252, 48, 7473600000000),
       (252, 85, 990600800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 253 in the order of their scheduled regions. -/
@[expose] def row253 : List Checked := [payment253Region0]

/-- Checked payment for width 254, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment254Region0 : Checked :=
  ⟨⟨254, 77, 6145, 6145, 1, 100000000000000000000, 23440864672100000000,
      [(252, 22, 3946300000000), (252, 24, 5452700000000),
       (252, 32, 53117900000000), (252, 37, 97377700000000),
       (252, 40, 75791800000000), (252, 42, 102197200000000),
       (252, 44, 146754900000000), (252, 46, 210770800000000),
       (252, 48, 303659000000000), (254, 28, 467549900000000),
       (254, 39, 46000000000), (254, 41, 69600000000),
       (254, 114, 1009783600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 254 in the order of their scheduled regions. -/
@[expose] def row254 : List Checked := [payment254Region0]

/-- Checked payment for width 255, region 0 of the schedule, with height-index cap 77. -/
@[expose] def payment255Region0 : Checked :=
  ⟨⟨255, 77, 6144, 6144, 1, 100000000000000000000, 16651445998300000000,
      [(252, 26, 217833200000000), (252, 29, 303736300000000),
       (254, 32, 5754687282000000000), (254, 48, 12734300000000),
       (254, 103, 970967300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 255 in the order of their scheduled regions. -/
@[expose] def row255 : List Checked := [payment255Region0]

end LiebAll.PricesData
