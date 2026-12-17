/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Basic

/-! # Certified payments for widths 12 through 27 -/

public section
namespace LiebAll.PricesData

/-- Checked payments for width 12 in the order of their scheduled regions. -/
@[expose] def row12 : List Checked := []

/-- Checked payments for width 13 in the order of their scheduled regions. -/
@[expose] def row13 : List Checked := []

/-- Checked payment for width 14, region 0 of the schedule, with height-index cap 12. -/
@[expose] def payment14Region0 : Checked :=
  ⟨⟨14, 12, 156, 0, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 14, region 1 of the schedule, with height-index cap 11. -/
@[expose] def payment14Region1 : Checked :=
  ⟨⟨14, 11, 133, 1, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 14 in the order of their scheduled regions. -/
@[expose] def row14 : List Checked := [payment14Region0, payment14Region1]

/-- Checked payment for width 15, region 0 of the schedule, with height-index cap 12. -/
@[expose] def payment15Region0 : Checked :=
  ⟨⟨15, 12, 156, 0, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 15, region 1 of the schedule, with height-index cap 11. -/
@[expose] def payment15Region1 : Checked :=
  ⟨⟨15, 11, 133, 1, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 15 in the order of their scheduled regions. -/
@[expose] def row15 : List Checked := [payment15Region0, payment15Region1]

/-- Checked payment for width 16, region 0 of the schedule, with height-index cap 13. -/
@[expose] def payment16Region0 : Checked :=
  ⟨⟨16, 13, 183, 1, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 16, region 1 of the schedule, with height-index cap 12. -/
@[expose] def payment16Region1 : Checked :=
  ⟨⟨16, 12, 158, 2, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 16, region 2 of the schedule, with height-index cap 11. -/
@[expose] def payment16Region2 : Checked :=
  ⟨⟨16, 11, 135, 3, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 16 in the order of their scheduled regions. -/
@[expose] def row16 : List Checked := [payment16Region0, payment16Region1, payment16Region2]

/-- Checked payment for width 17, region 0 of the schedule, with height-index cap 13. -/
@[expose] def payment17Region0 : Checked :=
  ⟨⟨17, 13, 183, 1, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 17, region 1 of the schedule, with height-index cap 12. -/
@[expose] def payment17Region1 : Checked :=
  ⟨⟨17, 12, 158, 2, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 17, region 2 of the schedule, with height-index cap 11. -/
@[expose] def payment17Region2 : Checked :=
  ⟨⟨17, 11, 135, 3, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 17 in the order of their scheduled regions. -/
@[expose] def row17 : List Checked := [payment17Region0, payment17Region1, payment17Region2]

/-- Checked payment for width 18, region 0 of the schedule, with height-index cap 13. -/
@[expose] def payment18Region0 : Checked :=
  ⟨⟨18, 13, 185, 3, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 18, region 1 of the schedule, with height-index cap 12. -/
@[expose] def payment18Region1 : Checked :=
  ⟨⟨18, 12, 160, 4, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 18, region 2 of the schedule, with height-index cap 11. -/
@[expose] def payment18Region2 : Checked :=
  ⟨⟨18, 11, 141, 9, 3, 100000000000000000000, 50150465403000000000,
      [(18, 1, 49849434596900000000), (18, 2, 49849434596900000000),
       (18, 3, 49849434596900000000), (18, 4, 49849434596900000000),
       (18, 5, 49849434596900000000), (18, 6, 49849434596900000000),
       (18, 7, 49849434596900000000), (18, 8, 49849434596900000000),
       (18, 9, 49849434596900000000), (18, 10, 49849434596900000000),
       (18, 11, 49849434596900000000), (18, 12, 49849434596900000000),
       (18, 13, 49849434596900000000), (18, 14, 49849434596900000000),
       (18, 15, 49849434596900000000), (18, 16, 49849434596900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 18 in the order of their scheduled regions. -/
@[expose] def row18 : List Checked := [payment18Region0, payment18Region1, payment18Region2]

/-- Checked payment for width 19, region 0 of the schedule, with height-index cap 13. -/
@[expose] def payment19Region0 : Checked :=
  ⟨⟨19, 13, 185, 3, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 19, region 1 of the schedule, with height-index cap 12. -/
@[expose] def payment19Region1 : Checked :=
  ⟨⟨19, 12, 160, 4, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 19, region 2 of the schedule, with height-index cap 11. -/
@[expose] def payment19Region2 : Checked :=
  ⟨⟨19, 11, 171, 171, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 19 in the order of their scheduled regions. -/
@[expose] def row19 : List Checked := [payment19Region0, payment19Region1, payment19Region2]

/-- Checked payment for width 20, region 0 of the schedule, with height-index cap 13. -/
@[expose] def payment20Region0 : Checked :=
  ⟨⟨20, 13, 187, 5, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 20, region 1 of the schedule, with height-index cap 12. -/
@[expose] def payment20Region1 : Checked :=
  ⟨⟨20, 12, 162, 6, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 20, region 2 of the schedule, with height-index cap 11. -/
@[expose] def payment20Region2 : Checked :=
  ⟨⟨20, 11, 170, 38, 3, 100000000000000000000, 48829500960800000000,
      [(20, 2, 51170399039100000000), (20, 3, 51170399039100000000),
       (20, 4, 51170399039100000000), (20, 5, 51170399039100000000),
       (20, 6, 51170399039100000000), (20, 7, 51170399039100000000),
       (20, 8, 51170399039100000000), (20, 9, 51170399039100000000),
       (20, 10, 51170399039100000000), (20, 11, 51170399039100000000),
       (20, 12, 51170399039100000000), (20, 13, 51170399039100000000),
       (20, 14, 51170399039100000000), (20, 15, 51170399039100000000),
       (20, 16, 51170399039100000000), (20, 17, 51170399039100000000),
       (20, 18, 51170399039100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 20 in the order of their scheduled regions. -/
@[expose] def row20 : List Checked := [payment20Region0, payment20Region1, payment20Region2]

/-- Checked payment for width 21, region 0 of the schedule, with height-index cap 13. -/
@[expose] def payment21Region0 : Checked :=
  ⟨⟨21, 13, 187, 5, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 21, region 1 of the schedule, with height-index cap 12. -/
@[expose] def payment21Region1 : Checked :=
  ⟨⟨21, 12, 231, 231, 1, 100000000000000000000, 74939087017100000000,
      [(20, 1, 25060812982800000000), (20, 2, 25060812982800000000),
       (20, 3, 25060812982800000000), (20, 4, 25060812982800000000),
       (20, 5, 25060812982800000000), (20, 6, 25060812982800000000),
       (20, 7, 25060812982800000000), (20, 8, 25060812982800000000),
       (20, 9, 25060812982800000000), (20, 10, 25060812982800000000),
       (20, 11, 25060812982800000000), (20, 12, 25060812982800000000),
       (20, 13, 25060812982800000000), (20, 14, 25060812982800000000),
       (20, 15, 25060812982800000000), (20, 16, 25060812982800000000),
       (20, 17, 25060812982800000000), (20, 18, 25060812982800000000),
       (20, 19, 25060812982800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 21 in the order of their scheduled regions. -/
@[expose] def row21 : List Checked := [payment21Region0, payment21Region1]

/-- Checked payment for width 22, region 0 of the schedule, with height-index cap 13. -/
@[expose] def payment22Region0 : Checked :=
  ⟨⟨22, 13, 189, 7, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 22, region 1 of the schedule, with height-index cap 12. -/
@[expose] def payment22Region1 : Checked :=
  ⟨⟨22, 12, 188, 32, 3, 100000000000000000000, 45184437687300000000,
      [(22, 1, 54815462312600000000), (22, 2, 54815462312600000000),
       (22, 3, 54815462312600000000), (22, 4, 54815462312600000000),
       (22, 5, 54815462312600000000), (22, 6, 54815462312600000000),
       (22, 7, 54815462312600000000), (22, 8, 54815462312600000000),
       (22, 9, 54815462312600000000), (22, 10, 54815462312600000000),
       (22, 11, 54815462312600000000), (22, 12, 54815462312600000000),
       (22, 13, 54815462312600000000), (22, 14, 54815462312600000000),
       (22, 15, 54815462312600000000), (22, 16, 54815462312600000000),
       (22, 17, 54815462312600000000), (22, 18, 54815462312600000000),
       (22, 19, 54815462312600000000), (22, 20, 54815462312600000000),
       (22, 21, 54815462312600000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 22, region 2 of the schedule, with height-index cap 11. -/
@[expose] def payment22Region2 : Checked :=
  ⟨⟨22, 11, 242, 242, 1, 100000000000000000000, 82927139306300000000,
      [(22, 1, 17072760693600000000), (22, 2, 17072760693600000000),
       (22, 3, 17072760693600000000), (22, 4, 17072760693600000000),
       (22, 5, 17072760693600000000), (22, 6, 17072760693600000000),
       (22, 7, 17072760693600000000), (22, 8, 17072760693600000000),
       (22, 9, 17072760693600000000), (22, 10, 17072760693600000000),
       (22, 11, 17072760693600000000), (22, 12, 17072760693600000000),
       (22, 13, 17072760693600000000), (22, 14, 17072760693600000000),
       (22, 15, 17072760693600000000), (22, 16, 17072760693600000000),
       (22, 17, 17072760693600000000), (22, 18, 17072760693600000000),
       (22, 19, 17072760693600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 22 in the order of their scheduled regions. -/
@[expose] def row22 : List Checked := [payment22Region0, payment22Region1, payment22Region2]

/-- Checked payment for width 23, region 0 of the schedule, with height-index cap 14. -/
@[expose] def payment23Region0 : Checked :=
  ⟨⟨23, 14, 216, 6, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 23, region 1 of the schedule, with height-index cap 13. -/
@[expose] def payment23Region1 : Checked :=
  ⟨⟨23, 13, 189, 7, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 23, region 2 of the schedule, with height-index cap 12. -/
@[expose] def payment23Region2 : Checked :=
  ⟨⟨23, 12, 276, 276, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payments for width 23 in the order of their scheduled regions. -/
@[expose] def row23 : List Checked := [payment23Region0, payment23Region1, payment23Region2]

/-- Checked payment for width 24, region 0 of the schedule, with height-index cap 14. -/
@[expose] def payment24Region0 : Checked :=
  ⟨⟨24, 14, 218, 8, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 24, region 1 of the schedule, with height-index cap 13. -/
@[expose] def payment24Region1 : Checked :=
  ⟨⟨24, 13, 209, 27, 3, 100000000000000000000, 43209773770000000000,
      [(24, 2, 17732130936800000000), (24, 3, 56790126229900000000),
       (24, 4, 56790126229900000000), (24, 5, 56790126229900000000),
       (24, 6, 56790126229900000000), (24, 7, 56790126229900000000),
       (24, 8, 56790126229900000000), (24, 9, 56790126229900000000),
       (24, 10, 56790126229900000000), (24, 11, 56790126229900000000),
       (24, 12, 56790126229900000000), (24, 13, 56790126229900000000),
       (24, 14, 56790126229900000000), (24, 15, 56790126229900000000),
       (24, 16, 56790126229900000000), (24, 17, 56790126229900000000),
       (24, 18, 56790126229900000000), (24, 19, 56790126229900000000),
       (24, 20, 56790126229900000000), (24, 21, 56790126229900000000),
       (24, 22, 56790126229900000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 24, region 2 of the schedule, with height-index cap 12. -/
@[expose] def payment24Region2 : Checked :=
  ⟨⟨24, 12, 288, 288, 3, 100000000000000000000, 75212932552800000000,
      [(24, 1, 24786967447100000000), (24, 3, 24786967447100000000),
       (24, 5, 24786967447100000000), (24, 6, 24786967447100000000),
       (24, 7, 24786967447100000000), (24, 8, 24786967447100000000),
       (24, 9, 24786967447100000000), (24, 10, 24786967447100000000),
       (24, 11, 24786967447100000000), (24, 12, 24786967447100000000),
       (24, 13, 24786967447100000000), (24, 14, 24786967447100000000),
       (24, 15, 24786967447100000000), (24, 16, 24786967447100000000),
       (24, 17, 24786967447100000000), (24, 18, 24786967447100000000),
       (24, 19, 24786967447100000000), (24, 20, 24786967447100000000),
       (24, 21, 24786967447100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 24 in the order of their scheduled regions. -/
@[expose] def row24 : List Checked := [payment24Region0, payment24Region1, payment24Region2]

/-- Checked payment for width 25, region 0 of the schedule, with height-index cap 15. -/
@[expose] def payment25Region0 : Checked :=
  ⟨⟨25, 15, 247, 7, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 25, region 1 of the schedule, with height-index cap 14. -/
@[expose] def payment25Region1 : Checked :=
  ⟨⟨25, 14, 218, 8, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 25, region 2 of the schedule, with height-index cap 13. -/
@[expose] def payment25Region2 : Checked :=
  ⟨⟨25, 13, 300, 300, 1, 100000000000000000000, 50490477985100000000,
      [(24, 1, 49509422014800000000), (24, 2, 49509422014800000000),
       (24, 3, 49509422014800000000), (24, 4, 49509422014800000000),
       (24, 5, 49509422014800000000), (24, 6, 25293669024500000000),
       (24, 8, 49509422014800000000), (24, 9, 49509422014800000000),
       (24, 10, 49509422014800000000), (24, 11, 49509422014800000000),
       (24, 13, 49509422014800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 25 in the order of their scheduled regions. -/
@[expose] def row25 : List Checked := [payment25Region0, payment25Region1, payment25Region2]

/-- Checked payment for width 26, region 0 of the schedule, with height-index cap 16. -/
@[expose] def payment26Region0 : Checked :=
  ⟨⟨26, 16, 278, 6, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 26, region 1 of the schedule, with height-index cap 15. -/
@[expose] def payment26Region1 : Checked :=
  ⟨⟨26, 15, 249, 9, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 26, region 2 of the schedule, with height-index cap 14. -/
@[expose] def payment26Region2 : Checked :=
  ⟨⟨26, 14, 221, 11, 1, 100000000000000000000, 47428405009100000000,
      [(26, 4, 52571494990800000000), (26, 6, 52571494990800000000),
       (26, 7, 30228660633200000000), (26, 8, 52571494990800000000),
       (26, 9, 52571494990800000000), (26, 10, 52571494990800000000),
       (26, 11, 52571494990800000000), (26, 12, 52571494990800000000),
       (26, 13, 52571494990800000000), (26, 14, 52571494990800000000),
       (26, 15, 52571494990800000000), (26, 16, 52571494990800000000),
       (26, 17, 52571494990800000000), (26, 18, 52571494990800000000),
       (26, 19, 52571494990800000000), (26, 20, 52571494990800000000),
       (26, 21, 52571494990800000000), (26, 22, 52571494990800000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 26, region 3 of the schedule, with height-index cap 13. -/
@[expose] def payment26Region3 : Checked :=
  ⟨⟨26, 13, 253, 71, 3, 100000000000000000000, 48645752195300000000,
      [(26, 1, 51354147804600000000), (26, 2, 51354147804600000000),
       (26, 3, 51354147804600000000), (26, 4, 51354147804600000000),
       (26, 5, 51354147804600000000), (26, 6, 51354147804600000000),
       (26, 7, 51354147804600000000), (26, 8, 51354147804600000000),
       (26, 9, 51354147804600000000), (26, 10, 51354147804600000000),
       (26, 11, 51354147804600000000), (26, 12, 51354147804600000000),
       (26, 13, 51354147804600000000), (26, 14, 51354147804600000000),
       (26, 15, 51354147804600000000), (26, 16, 51354147804600000000),
       (26, 17, 51354147804600000000), (26, 18, 51354147804600000000),
       (26, 19, 51354147804600000000), (26, 20, 51354147804600000000),
       (26, 21, 51354147804600000000), (26, 22, 51354147804600000000),
       (26, 23, 51354147804600000000), (26, 24, 51354147804600000000),
       (26, 25, 51354147804600000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 26, region 4 of the schedule, with height-index cap 12. -/
@[expose] def payment26Region4 : Checked :=
  ⟨⟨26, 12, 312, 312, 1, 100000000000000000000, 87325356027900000000,
      [(26, 1, 12674543972000000000), (26, 2, 12674543972000000000),
       (26, 3, 12674543972000000000), (26, 6, 12674543972000000000),
       (26, 7, 12674543972000000000), (26, 9, 12674543972000000000),
       (26, 11, 12674543972000000000), (26, 12, 12674543972000000000),
       (26, 13, 12674543972000000000), (26, 14, 12674543972000000000),
       (26, 15, 12674543972000000000), (26, 16, 12674543972000000000),
       (26, 17, 12674543972000000000), (26, 18, 12674543972000000000),
       (26, 19, 12674543972000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 26 in the order of their scheduled regions. -/
@[expose] def row26 : List Checked :=
  [payment26Region0, payment26Region1, payment26Region2, payment26Region3, payment26Region4]

/-- Checked payment for width 27, region 0 of the schedule, with height-index cap 16. -/
@[expose] def payment27Region0 : Checked :=
  ⟨⟨27, 16, 280, 8, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 27, region 1 of the schedule, with height-index cap 15. -/
@[expose] def payment27Region1 : Checked :=
  ⟨⟨27, 15, 249, 9, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 27, region 2 of the schedule, with height-index cap 14. -/
@[expose] def payment27Region2 : Checked :=
  ⟨⟨27, 14, 351, 351, 3, 100000000000000000000, 50661084589100000000,
      [(26, 1, 49338815410800000000), (26, 2, 49338815410800000000),
       (26, 3, 49338815410800000000), (26, 4, 49338815410800000000),
       (26, 5, 49338815410800000000), (26, 6, 49338815410800000000),
       (26, 7, 49338815410800000000), (26, 8, 49338815410800000000),
       (26, 9, 49338815410800000000), (26, 10, 49338815410800000000),
       (26, 11, 49338815410800000000), (26, 12, 49338815410800000000),
       (26, 13, 49338815410800000000), (26, 14, 27512010417400000000),
       (26, 15, 49338815410800000000), (26, 16, 49338815410800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 27 in the order of their scheduled regions. -/
@[expose] def row27 : List Checked := [payment27Region0, payment27Region1, payment27Region2]

end LiebAll.PricesData
