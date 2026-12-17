/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band27

/-! # Certified payments for widths 28 through 39 -/

public section
namespace LiebAll.PricesData

/-- Checked payment for width 28, region 0 of the schedule, with height-index cap 17. -/
@[expose] def payment28Region0 : Checked :=
  ⟨⟨28, 17, 313, 7, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 28, region 1 of the schedule, with height-index cap 16. -/
@[expose] def payment28Region1 : Checked :=
  ⟨⟨28, 16, 282, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 28, region 2 of the schedule, with height-index cap 15. -/
@[expose] def payment28Region2 : Checked :=
  ⟨⟨28, 15, 252, 12, 3, 100000000000000000000, 50831335271900000000,
      [(28, 5, 8559879693000000000), (28, 7, 49168564728000000000),
       (28, 8, 49168564728000000000), (28, 9, 49168564728000000000),
       (28, 10, 49168564728000000000), (28, 11, 49168564728000000000),
       (28, 12, 49168564728000000000), (28, 13, 49168564728000000000),
       (28, 14, 49168564728000000000), (28, 15, 49168564728000000000),
       (28, 16, 49168564728000000000), (28, 17, 49168564728000000000),
       (28, 18, 49168564728000000000), (28, 19, 49168564728000000000),
       (28, 20, 49168564728000000000), (28, 21, 49168564728000000000),
       (28, 22, 49168564728000000000), (28, 23, 49168564728000000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 28, region 3 of the schedule, with height-index cap 14. -/
@[expose] def payment28Region3 : Checked :=
  ⟨⟨28, 14, 273, 63, 3, 100000000000000000000, 39825472811700000000,
      [(28, 1, 60174427188200000000), (28, 2, 60174427188200000000),
       (28, 3, 60174427188200000000), (28, 4, 60174427188200000000),
       (28, 5, 60174427188200000000), (28, 6, 60174427188200000000),
       (28, 7, 60174427188200000000), (28, 8, 60174427188200000000),
       (28, 9, 60174427188200000000), (28, 10, 60174427188200000000),
       (28, 11, 60174427188200000000), (28, 12, 60174427188200000000),
       (28, 13, 60174427188200000000), (28, 14, 60174427188200000000),
       (28, 15, 60174427188200000000), (28, 16, 60174427188200000000),
       (28, 17, 60174427188200000000), (28, 18, 60174427188200000000),
       (28, 19, 60174427188200000000), (28, 20, 60174427188200000000),
       (28, 21, 60174427188200000000), (28, 22, 60174427188200000000),
       (28, 23, 60174427188200000000), (28, 24, 60174427188200000000),
       (28, 25, 60174427188200000000), (28, 26, 60174427188200000000),
       (28, 27, 60174427188200000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 28, region 4 of the schedule, with height-index cap 13. -/
@[expose] def payment28Region4 : Checked :=
  ⟨⟨28, 13, 364, 364, 1, 100000000000000000000, 75550387109000000000,
      [(28, 6, 24449512890900000000), (28, 7, 24449512890900000000),
       (28, 8, 24449512890900000000), (28, 9, 24449512890900000000),
       (28, 11, 24449512890900000000), (28, 12, 24449512890900000000),
       (28, 13, 24449512890900000000), (28, 14, 24449512890900000000),
       (28, 15, 24449512890900000000), (28, 16, 24449512890900000000),
       (28, 17, 24449512890900000000), (28, 18, 24449512890900000000),
       (28, 19, 24449512890900000000), (28, 20, 24449512890900000000),
       (28, 21, 24449512890900000000), (28, 22, 24449512890900000000),
       (28, 23, 24449512890900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 28 in the order of their scheduled regions. -/
@[expose] def row28 : List Checked :=
  [payment28Region0, payment28Region1, payment28Region2, payment28Region3, payment28Region4]

/-- Checked payment for width 29, region 0 of the schedule, with height-index cap 18. -/
@[expose] def payment29Region0 : Checked :=
  ⟨⟨29, 18, 350, 8, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 29, region 1 of the schedule, with height-index cap 17. -/
@[expose] def payment29Region1 : Checked :=
  ⟨⟨29, 17, 315, 9, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 29, region 2 of the schedule, with height-index cap 16. -/
@[expose] def payment29Region2 : Checked :=
  ⟨⟨29, 16, 282, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 29, region 3 of the schedule, with height-index cap 15. -/
@[expose] def payment29Region3 : Checked :=
  ⟨⟨29, 15, 251, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 29, region 4 of the schedule, with height-index cap 14. -/
@[expose] def payment29Region4 : Checked :=
  ⟨⟨29, 14, 406, 406, 1, 100000000000000000000, 80078916855400000000,
      [(28, 1, 19920983144500000000), (28, 2, 19920983144500000000),
       (28, 3, 19920983144500000000), (28, 4, 19920983144500000000),
       (28, 5, 19920983144500000000), (28, 6, 19920983144500000000),
       (28, 7, 19920983144500000000), (28, 8, 19920983144500000000),
       (28, 9, 19920983144500000000), (28, 10, 13670646616100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 29 in the order of their scheduled regions. -/
@[expose] def row29 : List Checked :=
  [payment29Region0, payment29Region1, payment29Region2, payment29Region3, payment29Region4]

/-- Checked payment for width 30, region 0 of the schedule, with height-index cap 18. -/
@[expose] def payment30Region0 : Checked :=
  ⟨⟨30, 18, 350, 8, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 30, region 1 of the schedule, with height-index cap 17. -/
@[expose] def payment30Region1 : Checked :=
  ⟨⟨30, 17, 315, 9, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 30, region 2 of the schedule, with height-index cap 16. -/
@[expose] def payment30Region2 : Checked :=
  ⟨⟨30, 16, 284, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 30, region 3 of the schedule, with height-index cap 15. -/
@[expose] def payment30Region3 : Checked :=
  ⟨⟨30, 15, 295, 55, 3, 100000000000000000000, 43165586678200000000,
      [(30, 1, 56834313321700000000), (30, 2, 56834313321700000000),
       (30, 3, 56834313321700000000), (30, 4, 56834313321700000000),
       (30, 5, 56834313321700000000), (30, 6, 56834313321700000000),
       (30, 7, 56834313321700000000), (30, 8, 56834313321700000000),
       (30, 9, 56834313321700000000), (30, 10, 56834313321700000000),
       (30, 11, 56834313321700000000), (30, 12, 56834313321700000000),
       (30, 13, 56834313321700000000), (30, 14, 56834313321700000000),
       (30, 15, 56834313321700000000), (30, 16, 56834313321700000000),
       (30, 17, 56834313321700000000), (30, 18, 56834313321700000000),
       (30, 19, 56834313321700000000), (30, 20, 56834313321700000000),
       (30, 21, 56834313321700000000), (30, 22, 56834313321700000000),
       (30, 23, 56834313321700000000), (30, 24, 56834313321700000000),
       (30, 25, 56834313321700000000), (30, 26, 56834313321700000000),
       (30, 27, 56834313321700000000), (30, 28, 56834313321700000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 30, region 4 of the schedule, with height-index cap 14. -/
@[expose] def payment30Region4 : Checked :=
  ⟨⟨30, 14, 420, 420, 3, 100000000000000000000, 36596642710200000000,
      [(30, 8, 30888520469700000000), (30, 9, 63403257289700000000),
       (30, 10, 63403257289700000000), (30, 11, 63403257289700000000),
       (30, 12, 63403257289700000000), (30, 13, 63403257289700000000),
       (30, 14, 63403257289700000000), (30, 15, 63403257289700000000),
       (30, 16, 63403257289700000000), (30, 17, 63403257289700000000),
       (30, 18, 63403257289700000000), (30, 19, 63403257289700000000),
       (30, 20, 63403257289700000000), (30, 21, 63403257289700000000),
       (30, 22, 63403257289700000000), (30, 23, 63403257289700000000),
       (30, 24, 63403257289700000000), (30, 25, 63403257289700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 30 in the order of their scheduled regions. -/
@[expose] def row30 : List Checked :=
  [payment30Region0, payment30Region1, payment30Region2, payment30Region3, payment30Region4]

/-- Checked payment for width 31, region 0 of the schedule, with height-index cap 19. -/
@[expose] def payment31Region0 : Checked :=
  ⟨⟨31, 19, 389, 9, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 31, region 1 of the schedule, with height-index cap 18. -/
@[expose] def payment31Region1 : Checked :=
  ⟨⟨31, 18, 352, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 31, region 2 of the schedule, with height-index cap 17. -/
@[expose] def payment31Region2 : Checked :=
  ⟨⟨31, 17, 317, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 31, region 3 of the schedule, with height-index cap 16. -/
@[expose] def payment31Region3 : Checked :=
  ⟨⟨31, 16, 284, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 31, region 4 of the schedule, with height-index cap 15. -/
@[expose] def payment31Region4 : Checked :=
  ⟨⟨31, 15, 434, 434, 1, 100000000000000000000, 78823638720900000000,
      [(30, 1, 21176261279000000000), (30, 2, 21176261279000000000),
       (30, 3, 21176261279000000000), (30, 4, 21176261279000000000),
       (30, 5, 21176261279000000000), (30, 6, 21176261279000000000),
       (30, 7, 21176261279000000000), (30, 8, 21176261279000000000),
       (30, 9, 21176261279000000000), (30, 10, 21176261279000000000),
       (30, 11, 21176261279000000000), (30, 12, 10216495358300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 31 in the order of their scheduled regions. -/
@[expose] def row31 : List Checked :=
  [payment31Region0, payment31Region1, payment31Region2, payment31Region3, payment31Region4]

/-- Checked payment for width 32, region 0 of the schedule, with height-index cap 20. -/
@[expose] def payment32Region0 : Checked :=
  ⟨⟨32, 20, 428, 8, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 32, region 1 of the schedule, with height-index cap 19. -/
@[expose] def payment32Region1 : Checked :=
  ⟨⟨32, 19, 389, 9, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 32, region 2 of the schedule, with height-index cap 18. -/
@[expose] def payment32Region2 : Checked :=
  ⟨⟨32, 18, 352, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 32, region 3 of the schedule, with height-index cap 17. -/
@[expose] def payment32Region3 : Checked :=
  ⟨⟨32, 17, 319, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 32, region 4 of the schedule, with height-index cap 16. -/
@[expose] def payment32Region4 : Checked :=
  ⟨⟨32, 16, 287, 15, 1, 100000000000000000000, 41926922700000000000,
      [(32, 11, 58072977299900000000), (32, 12, 58072977299900000000),
       (32, 13, 7137576015600000000), (32, 14, 58072977299900000000),
       (32, 15, 58072977299900000000), (32, 16, 58072977299900000000),
       (32, 17, 58072977299900000000), (32, 18, 58072977299900000000),
       (32, 19, 58072977299900000000), (32, 20, 58072977299900000000),
       (32, 21, 58072977299900000000), (32, 22, 58072977299900000000),
       (32, 23, 58072977299900000000), (32, 24, 58072977299900000000),
       (32, 25, 58072977299900000000), (32, 26, 58072977299900000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 32, region 5 of the schedule, with height-index cap 15. -/
@[expose] def payment32Region5 : Checked :=
  ⟨⟨32, 15, 356, 116, 3, 100000000000000000000, 39629095773000000000,
      [(32, 1, 60370804226900000000), (32, 2, 60370804226900000000),
       (32, 3, 60370804226900000000), (32, 4, 60370804226900000000),
       (32, 5, 60370804226900000000), (32, 6, 60370804226900000000),
       (32, 7, 60370804226900000000), (32, 8, 60370804226900000000),
       (32, 9, 60370804226900000000), (32, 10, 60370804226900000000),
       (32, 11, 60370804226900000000), (32, 12, 60370804226900000000),
       (32, 13, 60370804226900000000), (32, 14, 60370804226900000000),
       (32, 15, 60370804226900000000), (32, 16, 60370804226900000000),
       (32, 17, 60370804226900000000), (32, 18, 60370804226900000000),
       (32, 19, 60370804226900000000), (32, 20, 60370804226900000000),
       (32, 21, 60370804226900000000), (32, 22, 60370804226900000000),
       (32, 23, 60370804226900000000), (32, 24, 60370804226900000000),
       (32, 25, 60370804226900000000), (32, 26, 60370804226900000000),
       (32, 27, 60370804226900000000), (32, 28, 60370804226900000000),
       (32, 29, 60370804226900000000), (32, 30, 60370804226900000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 32, region 6 of the schedule, with height-index cap 14. -/
@[expose] def payment32Region6 : Checked :=
  ⟨⟨32, 14, 448, 448, 1, 100000000000000000000, 75291322594100000000,
      [(32, 10, 24708577405800000000), (32, 11, 21824894520900000000),
       (32, 12, 24708577405800000000), (32, 16, 24708577405800000000),
       (32, 17, 24708577405800000000), (32, 21, 24708577405800000000),
       (32, 22, 24708577405800000000), (32, 23, 24708577405800000000),
       (32, 24, 24708577405800000000), (32, 25, 24708577405900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 32 in the order of their scheduled regions. -/
@[expose] def row32 : List Checked :=
  [payment32Region0, payment32Region1, payment32Region2, payment32Region3, payment32Region4,
   payment32Region5, payment32Region6]

/-- Checked payment for width 33, region 0 of the schedule, with height-index cap 20. -/
@[expose] def payment33Region0 : Checked :=
  ⟨⟨33, 20, 430, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 33, region 1 of the schedule, with height-index cap 19. -/
@[expose] def payment33Region1 : Checked :=
  ⟨⟨33, 19, 391, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 33, region 2 of the schedule, with height-index cap 18. -/
@[expose] def payment33Region2 : Checked :=
  ⟨⟨33, 18, 354, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 33, region 3 of the schedule, with height-index cap 17. -/
@[expose] def payment33Region3 : Checked :=
  ⟨⟨33, 17, 319, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 33, region 4 of the schedule, with height-index cap 16. -/
@[expose] def payment33Region4 : Checked :=
  ⟨⟨33, 16, 495, 495, 3, 100000000000000000000, 80133393598900000000,
      [(32, 1, 19866506401000000000), (32, 2, 19866506401000000000),
       (32, 3, 19866506401000000000), (32, 4, 19866506401000000000),
       (32, 5, 19866506401000000000), (32, 6, 19866506401000000000),
       (32, 7, 19866506401000000000), (32, 8, 19866506401000000000),
       (32, 9, 19866506401000000000), (32, 10, 19866506401000000000),
       (32, 11, 19866506401000000000), (32, 12, 19866506401000000000),
       (32, 13, 19866506401000000000), (32, 14, 19866506401000000000),
       (32, 15, 19866506401000000000), (32, 16, 19866506401000000000),
       (32, 17, 19866506401000000000), (32, 18, 19866506401000000000),
       (32, 19, 19866506401000000000), (32, 20, 19866506401000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 33 in the order of their scheduled regions. -/
@[expose] def row33 : List Checked :=
  [payment33Region0, payment33Region1, payment33Region2, payment33Region3, payment33Region4]

/-- Checked payment for width 34, region 0 of the schedule, with height-index cap 21. -/
@[expose] def payment34Region0 : Checked :=
  ⟨⟨34, 21, 471, 9, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 34, region 1 of the schedule, with height-index cap 20. -/
@[expose] def payment34Region1 : Checked :=
  ⟨⟨34, 20, 430, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 34, region 2 of the schedule, with height-index cap 19. -/
@[expose] def payment34Region2 : Checked :=
  ⟨⟨34, 19, 391, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 34, region 3 of the schedule, with height-index cap 18. -/
@[expose] def payment34Region3 : Checked :=
  ⟨⟨34, 18, 354, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 34, region 4 of the schedule, with height-index cap 17. -/
@[expose] def payment34Region4 : Checked :=
  ⟨⟨34, 17, 322, 16, 1, 100000000000000000000, 51578006880800000000,
      [(32, 1, 48421893119100000000), (32, 2, 48421893119100000000),
       (32, 3, 48421893119100000000), (32, 4, 48421893119100000000),
       (32, 5, 48421893119100000000), (32, 6, 48421893119100000000),
       (32, 7, 48421893119100000000), (32, 8, 48421893119100000000),
       (32, 9, 17974155668300000000), (34, 10, 48421893119100000000),
       (34, 11, 48421893119100000000), (34, 12, 48421893119100000000),
       (34, 13, 48421893119100000000), (34, 14, 48421893119100000000),
       (34, 15, 48421893119100000000), (34, 16, 48421893119100000000),
       (34, 17, 48421893119100000000), (34, 18, 48421893119100000000),
       (34, 19, 48421893119100000000), (34, 20, 48421893119100000000),
       (34, 21, 48421893119100000000), (34, 22, 48421893119100000000),
       (34, 23, 48421893119100000000), (34, 24, 48421893119100000000),
       (34, 25, 48421893119100000000), (34, 26, 48421893119100000000),
       (34, 27, 48421893119100000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 34, region 5 of the schedule, with height-index cap 16. -/
@[expose] def payment34Region5 : Checked :=
  ⟨⟨34, 16, 375, 103, 3, 100000000000000000000, 41173037656900000000,
      [(34, 1, 58826862343000000000), (34, 2, 58826862343000000000),
       (34, 3, 58826862343000000000), (34, 4, 58826862343000000000),
       (34, 5, 58826862343000000000), (34, 6, 58826862343000000000),
       (34, 7, 58826862343000000000), (34, 8, 58826862343000000000),
       (34, 9, 58826862343000000000), (34, 10, 58826862343000000000),
       (34, 11, 58826862343000000000), (34, 12, 58826862343000000000),
       (34, 13, 58826862343000000000), (34, 14, 58826862343000000000),
       (34, 15, 58826862343000000000), (34, 16, 58826862343000000000),
       (34, 17, 58826862343000000000), (34, 18, 58826862343000000000),
       (34, 19, 58826862343000000000), (34, 20, 58826862343000000000),
       (34, 21, 58826862343000000000), (34, 22, 58826862343000000000),
       (34, 23, 58826862343000000000), (34, 24, 58826862343000000000),
       (34, 25, 58826862343000000000), (34, 26, 58826862343000000000),
       (34, 27, 58826862343000000000), (34, 28, 58826862343000000000),
       (34, 29, 58826862343000000000), (34, 30, 58826862343000000000),
       (34, 31, 58826862343000000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 34, region 6 of the schedule, with height-index cap 15. -/
@[expose] def payment34Region6 : Checked :=
  ⟨⟨34, 15, 510, 510, 1, 100000000000000000000, 44338541220500000000,
      [(34, 11, 31803057275800000000), (34, 12, 55661358779400000000),
       (34, 14, 55661358779400000000), (34, 15, 55661358779400000000),
       (34, 16, 55661358779400000000), (34, 18, 55661358779400000000),
       (34, 19, 55661358779400000000), (34, 20, 55661358779400000000),
       (34, 21, 55661358779400000000), (34, 22, 55661358779400000000),
       (34, 23, 55661358779400000000), (34, 24, 55661358779400000000),
       (34, 25, 55661358779400000000), (34, 26, 55661358779400000000),
       (34, 27, 55661358779400000000), (34, 28, 55661358779400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 34 in the order of their scheduled regions. -/
@[expose] def row34 : List Checked :=
  [payment34Region0, payment34Region1, payment34Region2, payment34Region3, payment34Region4,
   payment34Region5, payment34Region6]

/-- Checked payment for width 35, region 0 of the schedule, with height-index cap 22. -/
@[expose] def payment35Region0 : Checked :=
  ⟨⟨35, 22, 514, 8, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 35, region 1 of the schedule, with height-index cap 21. -/
@[expose] def payment35Region1 : Checked :=
  ⟨⟨35, 21, 471, 9, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 35, region 2 of the schedule, with height-index cap 20. -/
@[expose] def payment35Region2 : Checked :=
  ⟨⟨35, 20, 432, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 35, region 3 of the schedule, with height-index cap 19. -/
@[expose] def payment35Region3 : Checked :=
  ⟨⟨35, 19, 393, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 35, region 4 of the schedule, with height-index cap 18. -/
@[expose] def payment35Region4 : Checked :=
  ⟨⟨35, 18, 356, 14, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 35, region 5 of the schedule, with height-index cap 17. -/
@[expose] def payment35Region5 : Checked :=
  ⟨⟨35, 17, 321, 15, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 35, region 6 of the schedule, with height-index cap 16. -/
@[expose] def payment35Region6 : Checked :=
  ⟨⟨35, 16, 560, 560, 1, 100000000000000000000, 79379935874400000000,
      [(34, 1, 20619964125500000000), (34, 2, 20619964125500000000),
       (34, 3, 20619964125500000000), (34, 4, 20619964125500000000),
       (34, 5, 20619964125500000000), (34, 6, 20619964125500000000),
       (34, 7, 20619964125500000000), (34, 8, 20619964125500000000),
       (34, 9, 20619964125500000000), (34, 10, 20619964125500000000),
       (34, 11, 20619964125500000000), (34, 12, 20619964125500000000),
       (34, 13, 20619964125500000000), (34, 14, 17477999250400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 35 in the order of their scheduled regions. -/
@[expose] def row35 : List Checked :=
  [payment35Region0, payment35Region1, payment35Region2, payment35Region3, payment35Region4,
   payment35Region5, payment35Region6]

/-- Checked payment for width 36, region 0 of the schedule, with height-index cap 22. -/
@[expose] def payment36Region0 : Checked :=
  ⟨⟨36, 22, 516, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 36, region 1 of the schedule, with height-index cap 21. -/
@[expose] def payment36Region1 : Checked :=
  ⟨⟨36, 21, 473, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 36, region 2 of the schedule, with height-index cap 20. -/
@[expose] def payment36Region2 : Checked :=
  ⟨⟨36, 20, 432, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 36, region 3 of the schedule, with height-index cap 19. -/
@[expose] def payment36Region3 : Checked :=
  ⟨⟨36, 19, 393, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 36, region 4 of the schedule, with height-index cap 18. -/
@[expose] def payment36Region4 : Checked :=
  ⟨⟨36, 18, 358, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 36, region 5 of the schedule, with height-index cap 17. -/
@[expose] def payment36Region5 : Checked :=
  ⟨⟨36, 17, 360, 54, 1, 100000000000000000000, 38902825136000000000,
      [(36, 13, 17453743891900000000), (36, 14, 61097074863900000000),
       (36, 15, 61097074863900000000), (36, 16, 61097074863900000000),
       (36, 17, 61097074863900000000), (36, 18, 61097074863900000000),
       (36, 19, 61097074863900000000), (36, 20, 61097074863900000000),
       (36, 21, 61097074863900000000), (36, 22, 61097074863900000000),
       (36, 23, 61097074863900000000), (36, 24, 61097074863900000000),
       (36, 25, 61097074863900000000), (36, 26, 61097074863900000000),
       (36, 27, 61097074863900000000), (36, 28, 61097074863900000000),
       (36, 29, 61097074863900000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 36, region 6 of the schedule, with height-index cap 16. -/
@[expose] def payment36Region6 : Checked :=
  ⟨⟨36, 16, 576, 576, 3, 100000000000000000000, 37684440967800000000,
      [(36, 8, 62315459032100000000), (36, 9, 62315459032100000000),
       (36, 10, 62315459032100000000), (36, 11, 62315459032100000000),
       (36, 12, 62315459032100000000), (36, 13, 62315459032100000000),
       (36, 14, 62315459032100000000), (36, 15, 62315459032100000000),
       (36, 16, 62315459032100000000), (36, 17, 62315459032100000000),
       (36, 18, 62315459032100000000), (36, 19, 62315459032100000000),
       (36, 20, 62315459032100000000), (36, 21, 62315459032100000000),
       (36, 22, 62315459032100000000), (36, 23, 62315459032100000000),
       (36, 24, 62315459032100000000), (36, 25, 62315459032100000000),
       (36, 26, 62315459032100000000), (36, 27, 62315459032100000000),
       (36, 28, 62315459032100000000), (36, 29, 62315459032100000000),
       (36, 30, 62315459032100000000), (36, 31, 62315459032100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 36 in the order of their scheduled regions. -/
@[expose] def row36 : List Checked :=
  [payment36Region0, payment36Region1, payment36Region2, payment36Region3, payment36Region4,
   payment36Region5, payment36Region6]

/-- Checked payment for width 37, region 0 of the schedule, with height-index cap 23. -/
@[expose] def payment37Region0 : Checked :=
  ⟨⟨37, 23, 561, 9, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 37, region 1 of the schedule, with height-index cap 22. -/
@[expose] def payment37Region1 : Checked :=
  ⟨⟨37, 22, 516, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 37, region 2 of the schedule, with height-index cap 21. -/
@[expose] def payment37Region2 : Checked :=
  ⟨⟨37, 21, 475, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 37, region 3 of the schedule, with height-index cap 20. -/
@[expose] def payment37Region3 : Checked :=
  ⟨⟨37, 20, 434, 14, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 37, region 4 of the schedule, with height-index cap 19. -/
@[expose] def payment37Region4 : Checked :=
  ⟨⟨37, 19, 395, 15, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 37, region 5 of the schedule, with height-index cap 18. -/
@[expose] def payment37Region5 : Checked :=
  ⟨⟨37, 18, 358, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 37, region 6 of the schedule, with height-index cap 17. -/
@[expose] def payment37Region6 : Checked :=
  ⟨⟨37, 17, 592, 592, 1, 100000000000000000000, 79513479410100000000,
      [(36, 1, 20486420589800000000), (36, 2, 20486420589800000000),
       (36, 3, 20486420589800000000), (36, 4, 20486420589800000000),
       (36, 5, 20486420589800000000), (36, 6, 20486420589800000000),
       (36, 7, 20486420589800000000), (36, 8, 20486420589800000000),
       (36, 9, 20486420589800000000), (36, 10, 20486420589800000000),
       (36, 11, 20486420589800000000), (36, 12, 14431419981600000000),
       (36, 13, 20486420589800000000), (36, 14, 20486420589800000000),
       (36, 15, 20486420589800000000), (36, 18, 20486420589800000000),
       (36, 21, 20486420589800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 37 in the order of their scheduled regions. -/
@[expose] def row37 : List Checked :=
  [payment37Region0, payment37Region1, payment37Region2, payment37Region3, payment37Region4,
   payment37Region5, payment37Region6]

/-- Checked payment for width 38, region 0 of the schedule, with height-index cap 24. -/
@[expose] def payment38Region0 : Checked :=
  ⟨⟨38, 24, 610, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 38, region 1 of the schedule, with height-index cap 23. -/
@[expose] def payment38Region1 : Checked :=
  ⟨⟨38, 23, 563, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 38, region 2 of the schedule, with height-index cap 22. -/
@[expose] def payment38Region2 : Checked :=
  ⟨⟨38, 22, 518, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 38, region 3 of the schedule, with height-index cap 21. -/
@[expose] def payment38Region3 : Checked :=
  ⟨⟨38, 21, 475, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 38, region 4 of the schedule, with height-index cap 20. -/
@[expose] def payment38Region4 : Checked :=
  ⟨⟨38, 20, 434, 14, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 38, region 5 of the schedule, with height-index cap 19. -/
@[expose] def payment38Region5 : Checked :=
  ⟨⟨38, 19, 395, 15, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 38, region 6 of the schedule, with height-index cap 18. -/
@[expose] def payment38Region6 : Checked :=
  ⟨⟨38, 18, 375, 33, 1, 100000000000000000000, 44466416196700000000,
      [(36, 1, 55533483803200000000), (36, 2, 55533483803200000000),
       (36, 3, 55533483803200000000), (36, 4, 55533483803200000000),
       (36, 5, 55533483803200000000), (36, 6, 55533483803200000000),
       (36, 7, 55533483803200000000), (36, 8, 55533483803200000000),
       (36, 9, 55533483803200000000), (36, 10, 55533483803200000000),
       (36, 11, 55533483803200000000), (36, 12, 55533483803200000000),
       (36, 13, 55533483803200000000), (36, 14, 10551486930100000000),
       (38, 14, 44981996873100000000), (38, 16, 55533483803200000000),
       (38, 17, 55533483803200000000), (38, 18, 55533483803200000000),
       (38, 19, 55533483803200000000), (38, 20, 55533483803200000000),
       (38, 21, 55533483803200000000), (38, 22, 55533483803200000000),
       (38, 23, 55533483803200000000), (38, 24, 55533483803200000000),
       (38, 25, 55533483803200000000), (38, 26, 55533483803200000000),
       (38, 27, 55533483803200000000), (38, 28, 55533483803200000000),
       (38, 29, 55533483803200000000), (38, 30, 55533483803200000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 38, region 7 of the schedule, with height-index cap 17. -/
@[expose] def payment38Region7 : Checked :=
  ⟨⟨38, 17, 477, 171, 3, 100000000000000000000, 41822139994700000000,
      [(38, 1, 58177760005200000000), (38, 2, 58177760005200000000),
       (38, 3, 58177760005200000000), (38, 4, 58177760005200000000),
       (38, 5, 58177760005200000000), (38, 6, 58177760005200000000),
       (38, 7, 58177760005200000000), (38, 8, 58177760005200000000),
       (38, 9, 58177760005200000000), (38, 10, 58177760005200000000),
       (38, 11, 58177760005200000000), (38, 12, 58177760005200000000),
       (38, 13, 58177760005200000000), (38, 14, 58177760005200000000),
       (38, 15, 58177760005200000000), (38, 16, 58177760005200000000),
       (38, 17, 58177760005200000000), (38, 18, 58177760005200000000),
       (38, 19, 58177760005200000000), (38, 20, 58177760005200000000),
       (38, 21, 58177760005200000000), (38, 22, 58177760005200000000),
       (38, 23, 58177760005200000000), (38, 24, 58177760005200000000),
       (38, 25, 58177760005200000000), (38, 26, 58177760005200000000),
       (38, 27, 58177760005200000000), (38, 28, 58177760005200000000),
       (38, 29, 58177760005200000000), (38, 30, 58177760005200000000),
       (38, 31, 58177760005200000000), (38, 32, 58177760005200000000),
       (38, 33, 58177760005200000000), (38, 34, 58177760005200000000),
       (38, 35, 58177760005200000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 38, region 8 of the schedule, with height-index cap 16. -/
@[expose] def payment38Region8 : Checked :=
  ⟨⟨38, 16, 608, 608, 1, 100000000000000000000, 19293350816000000000,
      [(38, 13, 80706549183900000000), (38, 15, 27210074663900000000),
       (38, 16, 80706549183900000000), (38, 17, 80706549183900000000),
       (38, 18, 80706549183900000000), (38, 19, 80706549183900000000),
       (38, 21, 80706549183900000000), (38, 22, 80706549183900000000),
       (38, 23, 80706549183900000000), (38, 24, 80706549183900000000),
       (38, 25, 80706549183900000000), (38, 26, 80706549183900000000),
       (38, 27, 80706549183900000000), (38, 28, 80706549183900000000),
       (38, 29, 80706549183900000000), (38, 30, 80706549183900000000),
       (38, 31, 80706549183900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 38 in the order of their scheduled regions. -/
@[expose] def row38 : List Checked :=
  [payment38Region0, payment38Region1, payment38Region2, payment38Region3, payment38Region4,
   payment38Region5, payment38Region6, payment38Region7, payment38Region8]

/-- Checked payment for width 39, region 0 of the schedule, with height-index cap 24. -/
@[expose] def payment39Region0 : Checked :=
  ⟨⟨39, 24, 610, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 39, region 1 of the schedule, with height-index cap 23. -/
@[expose] def payment39Region1 : Checked :=
  ⟨⟨39, 23, 563, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 39, region 2 of the schedule, with height-index cap 22. -/
@[expose] def payment39Region2 : Checked :=
  ⟨⟨39, 22, 518, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 39, region 3 of the schedule, with height-index cap 21. -/
@[expose] def payment39Region3 : Checked :=
  ⟨⟨39, 21, 477, 15, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 39, region 4 of the schedule, with height-index cap 20. -/
@[expose] def payment39Region4 : Checked :=
  ⟨⟨39, 20, 436, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 39, region 5 of the schedule, with height-index cap 19. -/
@[expose] def payment39Region5 : Checked :=
  ⟨⟨39, 19, 397, 17, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 39, region 6 of the schedule, with height-index cap 18. -/
@[expose] def payment39Region6 : Checked :=
  ⟨⟨39, 18, 663, 663, 3, 100000000000000000000, 68758332427900000000,
      [(38, 1, 31241567572000000000), (38, 2, 31241567572000000000),
       (38, 3, 31241567572000000000), (38, 4, 31241567572000000000),
       (38, 5, 31241567572000000000), (38, 6, 31241567572000000000),
       (38, 7, 31241567572000000000), (38, 8, 31241567572000000000),
       (38, 9, 31241567572000000000), (38, 10, 31241567572000000000),
       (38, 11, 31241567572000000000), (38, 12, 31241567572000000000),
       (38, 13, 31241567572000000000), (38, 14, 31241567572000000000),
       (38, 15, 31241567572000000000), (38, 16, 31241567572000000000),
       (38, 17, 31241567572000000000), (38, 18, 31241567572000000000),
       (38, 19, 31241567572000000000), (38, 20, 31241567572000000000),
       (38, 21, 31241567572000000000), (38, 22, 31241567572000000000),
       (38, 23, 31241567572000000000), (38, 24, 31241567572000000000),
       (38, 25, 31241567572000000000), (38, 26, 31241567572000000000),
       (38, 27, 31241567572000000000), (38, 28, 31241567572000000000),
       (38, 29, 31241567572000000000), (38, 30, 31241567572000000000),
       (38, 31, 31241567572000000000), (38, 32, 31241567572000000000),
       (38, 33, 31241567572000000000), (38, 34, 31241567572000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 39 in the order of their scheduled regions. -/
@[expose] def row39 : List Checked :=
  [payment39Region0, payment39Region1, payment39Region2, payment39Region3, payment39Region4,
   payment39Region5, payment39Region6]

end LiebAll.PricesData
