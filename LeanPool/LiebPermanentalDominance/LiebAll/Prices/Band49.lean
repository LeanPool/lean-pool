/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Basic

/-! # Certified payments for widths 40 through 49 -/

public section
namespace LiebAll.PricesData

/-- Checked payment for width 40, region 0 of the schedule, with height-index cap 25. -/
@[expose] def payment40Region0 : Checked :=
  ⟨⟨40, 25, 659, 9, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 40, region 1 of the schedule, with height-index cap 24. -/
@[expose] def payment40Region1 : Checked :=
  ⟨⟨40, 24, 612, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 40, region 2 of the schedule, with height-index cap 23. -/
@[expose] def payment40Region2 : Checked :=
  ⟨⟨40, 23, 565, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 40, region 3 of the schedule, with height-index cap 22. -/
@[expose] def payment40Region3 : Checked :=
  ⟨⟨40, 22, 520, 14, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 40, region 4 of the schedule, with height-index cap 21. -/
@[expose] def payment40Region4 : Checked :=
  ⟨⟨40, 21, 477, 15, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 40, region 5 of the schedule, with height-index cap 20. -/
@[expose] def payment40Region5 : Checked :=
  ⟨⟨40, 20, 436, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 40, region 6 of the schedule, with height-index cap 19. -/
@[expose] def payment40Region6 : Checked :=
  ⟨⟨40, 19, 400, 20, 1, 100000000000000000000, 65506615832700000000,
      [(38, 1, 34493284167200000000), (38, 2, 34493284167200000000),
       (38, 3, 34493284167200000000), (38, 4, 34493284167200000000),
       (38, 5, 34493284167200000000), (38, 6, 34493284167200000000),
       (38, 7, 34493284167200000000), (38, 8, 34493284167200000000),
       (38, 9, 34493284167200000000), (38, 10, 34493284167200000000),
       (38, 11, 34493284167200000000), (38, 12, 34493284167200000000),
       (38, 13, 34493284167200000000), (38, 14, 16576170730100000000),
       (40, 14, 17917113437100000000), (40, 15, 34493284167200000000),
       (40, 16, 34493284167200000000), (40, 17, 34493284167200000000),
       (40, 18, 34493284167200000000), (40, 19, 34493284167200000000),
       (40, 20, 34493284167200000000), (40, 21, 34493284167200000000),
       (40, 22, 34493284167200000000), (40, 23, 34493284167200000000),
       (40, 24, 34493284167200000000), (40, 25, 34493284167200000000),
       (40, 26, 34493284167200000000), (40, 27, 34493284167200000000),
       (40, 28, 34493284167200000000), (40, 29, 34493284167200000000),
       (40, 30, 34493284167200000000), (40, 31, 34493284167200000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 40, region 7 of the schedule, with height-index cap 18. -/
@[expose] def payment40Region7 : Checked :=
  ⟨⟨40, 18, 496, 154, 3, 100000000000000000000, 42964996984100000000,
      [(40, 1, 57034903015800000000), (40, 2, 57034903015800000000),
       (40, 3, 57034903015800000000), (40, 4, 57034903015800000000),
       (40, 5, 57034903015800000000), (40, 6, 57034903015800000000),
       (40, 7, 57034903015800000000), (40, 8, 57034903015800000000),
       (40, 9, 57034903015800000000), (40, 10, 57034903015800000000),
       (40, 11, 57034903015800000000), (40, 12, 57034903015800000000),
       (40, 13, 57034903015800000000), (40, 14, 57034903015800000000),
       (40, 15, 57034903015800000000), (40, 16, 57034903015800000000),
       (40, 17, 57034903015800000000), (40, 18, 57034903015800000000),
       (40, 19, 57034903015800000000), (40, 20, 57034903015800000000),
       (40, 21, 57034903015800000000), (40, 22, 57034903015800000000),
       (40, 23, 57034903015800000000), (40, 24, 57034903015800000000),
       (40, 25, 57034903015800000000), (40, 26, 57034903015800000000),
       (40, 27, 57034903015800000000), (40, 28, 57034903015800000000),
       (40, 29, 57034903015800000000), (40, 30, 57034903015800000000),
       (40, 31, 57034903015800000000), (40, 32, 57034903015800000000),
       (40, 33, 57034903015800000000), (40, 34, 57034903015800000000),
       (40, 35, 57034903015800000000), (40, 36, 57034903015800000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 40, region 8 of the schedule, with height-index cap 17. -/
@[expose] def payment40Region8 : Checked :=
  ⟨⟨40, 17, 680, 680, 1, 100000000000000000000, 33130591849000000000,
      [(40, 14, 66869308150900000000), (40, 16, 66869308150900000000),
       (40, 17, 66869308150900000000), (40, 18, 66869308150900000000),
       (40, 19, 66869308150900000000), (40, 20, 60441504472700000000),
       (40, 21, 66869308150900000000), (40, 22, 66869308150900000000),
       (40, 23, 66869308150900000000), (40, 24, 66869308150900000000),
       (40, 25, 66869308150900000000), (40, 26, 66869308150900000000),
       (40, 27, 66869308150900000000), (40, 28, 66869308150900000000),
       (40, 29, 66869308150900000000), (40, 30, 66869308150900000000),
       (40, 31, 66869308150900000000), (40, 32, 66869308150900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 40 in the order of their scheduled regions. -/
@[expose] def row40 : List Checked :=
  [payment40Region0, payment40Region1, payment40Region2, payment40Region3, payment40Region4,
   payment40Region5, payment40Region6, payment40Region7, payment40Region8]

/-- Checked payment for width 41, region 0 of the schedule, with height-index cap 26. -/
@[expose] def payment41Region0 : Checked :=
  ⟨⟨41, 26, 712, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 41, region 1 of the schedule, with height-index cap 25. -/
@[expose] def payment41Region1 : Checked :=
  ⟨⟨41, 25, 661, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 41, region 2 of the schedule, with height-index cap 24. -/
@[expose] def payment41Region2 : Checked :=
  ⟨⟨41, 24, 612, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 41, region 3 of the schedule, with height-index cap 23. -/
@[expose] def payment41Region3 : Checked :=
  ⟨⟨41, 23, 565, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 41, region 4 of the schedule, with height-index cap 22. -/
@[expose] def payment41Region4 : Checked :=
  ⟨⟨41, 22, 522, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 41, region 5 of the schedule, with height-index cap 21. -/
@[expose] def payment41Region5 : Checked :=
  ⟨⟨41, 21, 479, 17, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 41, region 6 of the schedule, with height-index cap 20. -/
@[expose] def payment41Region6 : Checked :=
  ⟨⟨41, 20, 438, 18, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 41, region 7 of the schedule, with height-index cap 19. -/
@[expose] def payment41Region7 : Checked :=
  ⟨⟨41, 19, 399, 19, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 41, region 8 of the schedule, with height-index cap 18. -/
@[expose] def payment41Region8 : Checked :=
  ⟨⟨41, 18, 738, 738, 1, 100000000000000000000, 80598730774200000000,
      [(40, 1, 19401169225700000000), (40, 2, 19401169225700000000),
       (40, 3, 19401169225700000000), (40, 4, 19401169225700000000),
       (40, 5, 19401169225700000000), (40, 6, 19401169225700000000),
       (40, 7, 19401169225700000000), (40, 8, 19401169225700000000),
       (40, 9, 19401169225700000000), (40, 10, 19401169225700000000),
       (40, 11, 19401169225700000000), (40, 12, 19401169225700000000),
       (40, 13, 19401169225700000000), (40, 14, 19401169225700000000),
       (40, 15, 19401169225700000000), (40, 16, 16195129217900000000),
       (40, 17, 19401169225700000000), (40, 18, 19401169225700000000),
       (40, 19, 19401169225700000000), (40, 22, 19401169225700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 41 in the order of their scheduled regions. -/
@[expose] def row41 : List Checked :=
  [payment41Region0, payment41Region1, payment41Region2, payment41Region3, payment41Region4,
   payment41Region5, payment41Region6, payment41Region7, payment41Region8]

/-- Checked payment for width 42, region 0 of the schedule, with height-index cap 26. -/
@[expose] def payment42Region0 : Checked :=
  ⟨⟨42, 26, 712, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 42, region 1 of the schedule, with height-index cap 25. -/
@[expose] def payment42Region1 : Checked :=
  ⟨⟨42, 25, 663, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 42, region 2 of the schedule, with height-index cap 24. -/
@[expose] def payment42Region2 : Checked :=
  ⟨⟨42, 24, 614, 14, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 42, region 3 of the schedule, with height-index cap 23. -/
@[expose] def payment42Region3 : Checked :=
  ⟨⟨42, 23, 567, 15, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 42, region 4 of the schedule, with height-index cap 22. -/
@[expose] def payment42Region4 : Checked :=
  ⟨⟨42, 22, 522, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 42, region 5 of the schedule, with height-index cap 21. -/
@[expose] def payment42Region5 : Checked :=
  ⟨⟨42, 21, 479, 17, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 42, region 6 of the schedule, with height-index cap 20. -/
@[expose] def payment42Region6 : Checked :=
  ⟨⟨42, 20, 438, 18, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 42, region 7 of the schedule, with height-index cap 19. -/
@[expose] def payment42Region7 : Checked :=
  ⟨⟨42, 19, 462, 82, 1, 100000000000000000000, 45823736631500000000,
      [(40, 1, 54176163368400000000), (40, 2, 54176163368400000000),
       (40, 6, 6950951039500000000), (42, 16, 54176163368400000000),
       (42, 17, 54176163368400000000), (42, 18, 41218441880600000000),
       (42, 20, 54176163368400000000), (42, 21, 54176163368400000000),
       (42, 22, 54176163368400000000), (42, 23, 54176163368400000000),
       (42, 24, 54176163368400000000), (42, 25, 54176163368400000000),
       (42, 26, 54176163368400000000), (42, 27, 54176163368400000000),
       (42, 28, 54176163368400000000), (42, 29, 54176163368400000000),
       (42, 30, 54176163368400000000), (42, 31, 54176163368400000000),
       (42, 32, 54176163368400000000), (42, 33, 54176163368400000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 42, region 8 of the schedule, with height-index cap 18. -/
@[expose] def payment42Region8 : Checked :=
  ⟨⟨42, 18, 756, 756, 3, 100000000000000000000, 42534729716900000000,
      [(42, 13, 57465170283000000000), (42, 14, 57465170283000000000),
       (42, 15, 57465170283000000000), (42, 16, 47722847976500000000),
       (42, 17, 57465170283000000000), (42, 18, 57465170283000000000),
       (42, 19, 57465170283000000000), (42, 20, 57465170283000000000),
       (42, 21, 57465170283000000000), (42, 22, 57465170283000000000),
       (42, 23, 57465170283000000000), (42, 24, 57465170283000000000),
       (42, 25, 57465170283000000000), (42, 26, 57465170283000000000),
       (42, 27, 57465170283000000000), (42, 28, 57465170283000000000),
       (42, 29, 57465170283000000000), (42, 30, 57465170283000000000),
       (42, 31, 57465170283000000000), (42, 32, 57465170283000000000),
       (42, 33, 57465170283000000000), (42, 34, 57465170283000000000),
       (42, 35, 57465170283000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 42 in the order of their scheduled regions. -/
@[expose] def row42 : List Checked :=
  [payment42Region0, payment42Region1, payment42Region2, payment42Region3, payment42Region4,
   payment42Region5, payment42Region6, payment42Region7, payment42Region8]

/-- Checked payment for width 43, region 0 of the schedule, with height-index cap 27. -/
@[expose] def payment43Region0 : Checked :=
  ⟨⟨43, 27, 767, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 43, region 1 of the schedule, with height-index cap 26. -/
@[expose] def payment43Region1 : Checked :=
  ⟨⟨43, 26, 714, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 43, region 2 of the schedule, with height-index cap 25. -/
@[expose] def payment43Region2 : Checked :=
  ⟨⟨43, 25, 663, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 43, region 3 of the schedule, with height-index cap 24. -/
@[expose] def payment43Region3 : Checked :=
  ⟨⟨43, 24, 614, 14, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 43, region 4 of the schedule, with height-index cap 23. -/
@[expose] def payment43Region4 : Checked :=
  ⟨⟨43, 23, 569, 17, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 43, region 5 of the schedule, with height-index cap 22. -/
@[expose] def payment43Region5 : Checked :=
  ⟨⟨43, 22, 524, 18, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 43, region 6 of the schedule, with height-index cap 21. -/
@[expose] def payment43Region6 : Checked :=
  ⟨⟨43, 21, 481, 19, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 43, region 7 of the schedule, with height-index cap 20. -/
@[expose] def payment43Region7 : Checked :=
  ⟨⟨43, 20, 440, 20, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 43, region 8 of the schedule, with height-index cap 19. -/
@[expose] def payment43Region8 : Checked :=
  ⟨⟨43, 19, 774, 774, 1, 100000000000000000000, 82684212001200000000,
      [(42, 2, 17315687998700000000), (42, 3, 17315687998700000000),
       (42, 4, 17315687998700000000), (42, 5, 17315687998700000000),
       (42, 6, 17315687998700000000), (42, 7, 17315687998700000000),
       (42, 8, 17315687998700000000), (42, 9, 17315687998700000000),
       (42, 10, 17315687998700000000), (42, 11, 17315687998700000000),
       (42, 12, 17315687998700000000), (42, 13, 17315687998700000000),
       (42, 14, 17315687998700000000), (42, 15, 17315687998700000000),
       (42, 16, 17315687998700000000), (42, 17, 17315687998700000000),
       (42, 18, 17315687998700000000), (42, 19, 17315687998700000000),
       (42, 20, 5951751888300000000), (42, 21, 17315687998700000000),
       (42, 23, 17315687998700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 43 in the order of their scheduled regions. -/
@[expose] def row43 : List Checked :=
  [payment43Region0, payment43Region1, payment43Region2, payment43Region3, payment43Region4,
   payment43Region5, payment43Region6, payment43Region7, payment43Region8]

/-- Checked payment for width 44, region 0 of the schedule, with height-index cap 28. -/
@[expose] def payment44Region0 : Checked :=
  ⟨⟨44, 28, 822, 10, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 44, region 1 of the schedule, with height-index cap 27. -/
@[expose] def payment44Region1 : Checked :=
  ⟨⟨44, 27, 767, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 44, region 2 of the schedule, with height-index cap 26. -/
@[expose] def payment44Region2 : Checked :=
  ⟨⟨44, 26, 716, 14, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 44, region 3 of the schedule, with height-index cap 25. -/
@[expose] def payment44Region3 : Checked :=
  ⟨⟨44, 25, 665, 15, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 44, region 4 of the schedule, with height-index cap 24. -/
@[expose] def payment44Region4 : Checked :=
  ⟨⟨44, 24, 616, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 44, region 5 of the schedule, with height-index cap 23. -/
@[expose] def payment44Region5 : Checked :=
  ⟨⟨44, 23, 569, 17, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 44, region 6 of the schedule, with height-index cap 22. -/
@[expose] def payment44Region6 : Checked :=
  ⟨⟨44, 22, 524, 18, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 44, region 7 of the schedule, with height-index cap 21. -/
@[expose] def payment44Region7 : Checked :=
  ⟨⟨44, 21, 481, 19, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 44, region 8 of the schedule, with height-index cap 20. -/
@[expose] def payment44Region8 : Checked :=
  ⟨⟨44, 20, 479, 59, 1, 100000000000000000000, 53777122095000000000,
      [(42, 1, 46222777904900000000), (42, 4, 46222777904900000000),
       (42, 5, 46222777904900000000), (42, 6, 46222777904900000000),
       (42, 7, 46222777904900000000), (42, 8, 46222777904900000000),
       (42, 9, 46222777904900000000), (42, 10, 46222777904900000000),
       (42, 11, 46222777904900000000), (42, 12, 46222777904900000000),
       (42, 13, 46222777904900000000), (42, 14, 46222777904900000000),
       (42, 15, 46222777904900000000), (42, 16, 46222777904900000000),
       (44, 17, 41811091183400000000), (44, 19, 46222777904900000000),
       (44, 20, 46222777904900000000), (44, 21, 46222777904900000000),
       (44, 22, 46222777904900000000), (44, 23, 46222777904900000000),
       (44, 24, 46222777904900000000), (44, 25, 46222777904900000000),
       (44, 26, 46222777904900000000), (44, 27, 46222777904900000000),
       (44, 28, 46222777904900000000), (44, 29, 46222777904900000000),
       (44, 30, 46222777904900000000), (44, 31, 46222777904900000000),
       (44, 32, 46222777904900000000), (44, 33, 46222777904900000000),
       (44, 34, 46222777904900000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 44, region 9 of the schedule, with height-index cap 19. -/
@[expose] def payment44Region9 : Checked :=
  ⟨⟨44, 19, 616, 236, 3, 100000000000000000000, 44026962885200000000,
      [(44, 1, 55972937114700000000), (44, 2, 55972937114700000000),
       (44, 3, 55972937114700000000), (44, 4, 55972937114700000000),
       (44, 5, 55972937114700000000), (44, 6, 55972937114700000000),
       (44, 7, 55972937114700000000), (44, 8, 55972937114700000000),
       (44, 9, 55972937114700000000), (44, 10, 55972937114700000000),
       (44, 11, 55972937114700000000), (44, 12, 55972937114700000000),
       (44, 13, 55972937114700000000), (44, 14, 55972937114700000000),
       (44, 15, 55972937114700000000), (44, 16, 55972937114700000000),
       (44, 17, 55972937114700000000), (44, 18, 55972937114700000000),
       (44, 19, 55972937114700000000), (44, 20, 55972937114700000000),
       (44, 21, 55972937114700000000), (44, 22, 55972937114700000000),
       (44, 23, 55972937114700000000), (44, 24, 55972937114700000000),
       (44, 25, 55972937114700000000), (44, 26, 55972937114700000000),
       (44, 27, 55972937114700000000), (44, 28, 55972937114700000000),
       (44, 29, 55972937114700000000), (44, 30, 55972937114700000000),
       (44, 31, 55972937114700000000), (44, 32, 55972937114700000000),
       (44, 33, 55972937114700000000), (44, 34, 55972937114700000000),
       (44, 35, 55972937114700000000), (44, 36, 55972937114700000000),
       (44, 37, 55972937114700000000), (44, 38, 55972937114700000000),
       (44, 39, 55972937114700000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 44, region 10 of the schedule, with height-index cap 18. -/
@[expose] def payment44Region10 : Checked :=
  ⟨⟨44, 18, 792, 792, 1, 100000000000000000000, 64809586346900000000,
      [(44, 19, 35190313653000000000), (44, 20, 35190313653000000000),
       (44, 21, 3907122975200000000), (44, 23, 35190313653000000000),
       (44, 25, 35190313653000000000), (44, 26, 35190313653000000000),
       (44, 27, 35190313653000000000), (44, 28, 35190313653000000000),
       (44, 29, 35190313653000000000), (44, 30, 35190313653000000000),
       (44, 31, 35190313653000000000), (44, 32, 35190313653000000000),
       (44, 33, 35190313653000000000), (44, 34, 35190313653000000000),
       (44, 35, 35190313653000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 44 in the order of their scheduled regions. -/
@[expose] def row44 : List Checked :=
  [payment44Region0, payment44Region1, payment44Region2, payment44Region3, payment44Region4,
   payment44Region5, payment44Region6, payment44Region7, payment44Region8, payment44Region9,
   payment44Region10]

/-- Checked payment for width 45, region 0 of the schedule, with height-index cap 28. -/
@[expose] def payment45Region0 : Checked :=
  ⟨⟨45, 28, 824, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 45, region 1 of the schedule, with height-index cap 27. -/
@[expose] def payment45Region1 : Checked :=
  ⟨⟨45, 27, 769, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 45, region 2 of the schedule, with height-index cap 26. -/
@[expose] def payment45Region2 : Checked :=
  ⟨⟨45, 26, 716, 14, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 45, region 3 of the schedule, with height-index cap 25. -/
@[expose] def payment45Region3 : Checked :=
  ⟨⟨45, 25, 665, 15, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 45, region 4 of the schedule, with height-index cap 24. -/
@[expose] def payment45Region4 : Checked :=
  ⟨⟨45, 24, 616, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 45, region 5 of the schedule, with height-index cap 23. -/
@[expose] def payment45Region5 : Checked :=
  ⟨⟨45, 23, 571, 19, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 45, region 6 of the schedule, with height-index cap 22. -/
@[expose] def payment45Region6 : Checked :=
  ⟨⟨45, 22, 526, 20, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 45, region 7 of the schedule, with height-index cap 21. -/
@[expose] def payment45Region7 : Checked :=
  ⟨⟨45, 21, 483, 21, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 45, region 8 of the schedule, with height-index cap 20. -/
@[expose] def payment45Region8 : Checked :=
  ⟨⟨45, 20, 478, 58, 1, 100000000000000000000, 80902812418200000000,
      [(44, 8, 19097087581700000000), (44, 9, 19097087581700000000),
       (44, 12, 19097087581700000000), (44, 13, 19097087581700000000),
       (44, 14, 19097087581700000000), (44, 15, 19097087581700000000),
       (44, 16, 19097087581700000000), (44, 17, 19097087581700000000),
       (44, 18, 19097087581700000000), (44, 19, 19097087581700000000),
       (44, 20, 19097087581700000000), (44, 21, 19097087581700000000),
       (44, 22, 19097087581700000000), (44, 23, 19097087581700000000),
       (44, 24, 19097087581700000000), (44, 25, 19097087581700000000),
       (44, 26, 19097087581700000000), (44, 27, 19097087581700000000),
       (44, 28, 19097087581700000000), (44, 29, 19097087581700000000),
       (44, 30, 19097087581700000000), (44, 31, 19097087581700000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 45, region 9 of the schedule, with height-index cap 19. -/
@[expose] def payment45Region9 : Checked :=
  ⟨⟨45, 19, 855, 855, 1, 100000000000000000000, 84331944770600000000,
      [(44, 1, 15667955229300000000), (44, 2, 15667955229300000000),
       (44, 3, 15667955229300000000), (44, 4, 15667955229300000000),
       (44, 5, 15667955229300000000), (44, 6, 15667955229300000000),
       (44, 7, 15667955229300000000), (44, 8, 15667955229300000000),
       (44, 9, 15667955229300000000), (44, 10, 15667955229300000000),
       (44, 11, 15667955229300000000), (44, 12, 15667955229300000000),
       (44, 13, 15667955229300000000), (44, 14, 1632928247200000000),
       (44, 15, 15667955229300000000), (44, 16, 15667955229300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 45 in the order of their scheduled regions. -/
@[expose] def row45 : List Checked :=
  [payment45Region0, payment45Region1, payment45Region2, payment45Region3, payment45Region4,
   payment45Region5, payment45Region6, payment45Region7, payment45Region8, payment45Region9]

/-- Checked payment for width 46, region 0 of the schedule, with height-index cap 29. -/
@[expose] def payment46Region0 : Checked :=
  ⟨⟨46, 29, 881, 11, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 46, region 1 of the schedule, with height-index cap 28. -/
@[expose] def payment46Region1 : Checked :=
  ⟨⟨46, 28, 824, 12, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 46, region 2 of the schedule, with height-index cap 27. -/
@[expose] def payment46Region2 : Checked :=
  ⟨⟨46, 27, 769, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 46, region 3 of the schedule, with height-index cap 26. -/
@[expose] def payment46Region3 : Checked :=
  ⟨⟨46, 26, 718, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 46, region 4 of the schedule, with height-index cap 25. -/
@[expose] def payment46Region4 : Checked :=
  ⟨⟨46, 25, 667, 17, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 46, region 5 of the schedule, with height-index cap 24. -/
@[expose] def payment46Region5 : Checked :=
  ⟨⟨46, 24, 618, 18, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 46, region 6 of the schedule, with height-index cap 23. -/
@[expose] def payment46Region6 : Checked :=
  ⟨⟨46, 23, 571, 19, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 46, region 7 of the schedule, with height-index cap 22. -/
@[expose] def payment46Region7 : Checked :=
  ⟨⟨46, 22, 526, 20, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 46, region 8 of the schedule, with height-index cap 21. -/
@[expose] def payment46Region8 : Checked :=
  ⟨⟨46, 21, 500, 38, 1, 100000000000000000000, 39381811638500000000,
      [(44, 1, 60618088361400000000), (44, 2, 60618088361400000000),
       (44, 3, 60618088361400000000), (44, 4, 60618088361400000000),
       (44, 5, 60618088361400000000), (44, 6, 60618088361400000000),
       (44, 7, 60618088361400000000), (44, 8, 60618088361400000000),
       (44, 9, 60618088361400000000), (44, 10, 60618088361400000000),
       (44, 13, 43632723900800000000), (44, 14, 60618088361400000000),
       (44, 15, 60618088361400000000), (44, 16, 60618088361400000000),
       (44, 18, 60618088361400000000), (44, 19, 60618088361400000000),
       (46, 17, 60618088361400000000), (46, 20, 60618088361400000000),
       (46, 21, 60618088361400000000), (46, 23, 60618088361400000000),
       (46, 24, 60618088361400000000), (46, 25, 60618088361400000000),
       (46, 26, 60618088361400000000), (46, 27, 60618088361400000000),
       (46, 28, 60618088361400000000), (46, 29, 60618088361400000000),
       (46, 30, 60618088361400000000), (46, 31, 60618088361400000000),
       (46, 32, 60618088361400000000), (46, 33, 60618088361400000000),
       (46, 34, 60618088361400000000), (46, 35, 60618088361400000000),
       (46, 36, 60618088361400000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 46, region 9 of the schedule, with height-index cap 20. -/
@[expose] def payment46Region9 : Checked :=
  ⟨⟨46, 20, 636, 216, 3, 100000000000000000000, 45032359784600000000,
      [(46, 1, 54967540215300000000), (46, 2, 54967540215300000000),
       (46, 3, 54967540215300000000), (46, 4, 54967540215300000000),
       (46, 5, 54967540215300000000), (46, 6, 54967540215300000000),
       (46, 7, 54967540215300000000), (46, 8, 54967540215300000000),
       (46, 9, 54967540215300000000), (46, 10, 54967540215300000000),
       (46, 11, 54967540215300000000), (46, 12, 54967540215300000000),
       (46, 13, 54967540215300000000), (46, 14, 54967540215300000000),
       (46, 15, 54967540215300000000), (46, 16, 54967540215300000000),
       (46, 17, 54967540215300000000), (46, 18, 54967540215300000000),
       (46, 19, 54967540215300000000), (46, 20, 54967540215300000000),
       (46, 21, 54967540215300000000), (46, 22, 54967540215300000000),
       (46, 23, 54967540215300000000), (46, 24, 54967540215300000000),
       (46, 25, 54967540215300000000), (46, 26, 54967540215300000000),
       (46, 27, 54967540215300000000), (46, 28, 54967540215300000000),
       (46, 29, 54967540215300000000), (46, 30, 54967540215300000000),
       (46, 31, 54967540215300000000), (46, 32, 54967540215300000000),
       (46, 33, 54967540215300000000), (46, 34, 54967540215300000000),
       (46, 35, 54967540215300000000), (46, 36, 54967540215300000000),
       (46, 37, 54967540215300000000), (46, 38, 54967540215300000000),
       (46, 39, 54967540215300000000), (46, 40, 54967540215300000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 46, region 10 of the schedule, with height-index cap 19. -/
@[expose] def payment46Region10 : Checked :=
  ⟨⟨46, 19, 874, 874, 1, 100000000000000000000, 75435620938600000000,
      [(46, 14, 24564279061300000000), (46, 15, 24564279061300000000),
       (46, 16, 24564279061300000000), (46, 17, 24564279061300000000),
       (46, 18, 24564279061300000000), (46, 20, 24564279061300000000),
       (46, 21, 24564279061300000000), (46, 22, 24564279061300000000),
       (46, 23, 24564279061300000000), (46, 24, 24564279061300000000),
       (46, 25, 24564279061300000000), (46, 26, 24564279061300000000),
       (46, 27, 24564279061300000000), (46, 28, 24564279061300000000),
       (46, 29, 24564279061300000000), (46, 30, 24564279061300000000),
       (46, 31, 24564279061300000000), (46, 32, 24564279061300000000),
       (46, 33, 24564279061300000000), (46, 34, 24564279061300000000),
       (46, 35, 24564279061300000000), (46, 36, 24564279061300000000),
       (46, 37, 24564279061300000000), (46, 38, 24564279061300000000),
       (46, 39, 24564279061300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 46 in the order of their scheduled regions. -/
@[expose] def row46 : List Checked :=
  [payment46Region0, payment46Region1, payment46Region2, payment46Region3, payment46Region4,
   payment46Region5, payment46Region6, payment46Region7, payment46Region8, payment46Region9,
   payment46Region10]

/-- Checked payment for width 47, region 0 of the schedule, with height-index cap 29. -/
@[expose] def payment47Region0 : Checked :=
  ⟨⟨47, 29, 883, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 47, region 1 of the schedule, with height-index cap 28. -/
@[expose] def payment47Region1 : Checked :=
  ⟨⟨47, 28, 826, 14, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 47, region 2 of the schedule, with height-index cap 27. -/
@[expose] def payment47Region2 : Checked :=
  ⟨⟨47, 27, 771, 15, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 47, region 3 of the schedule, with height-index cap 26. -/
@[expose] def payment47Region3 : Checked :=
  ⟨⟨47, 26, 718, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 47, region 4 of the schedule, with height-index cap 25. -/
@[expose] def payment47Region4 : Checked :=
  ⟨⟨47, 25, 667, 17, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 47, region 5 of the schedule, with height-index cap 24. -/
@[expose] def payment47Region5 : Checked :=
  ⟨⟨47, 24, 620, 20, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 47, region 6 of the schedule, with height-index cap 23. -/
@[expose] def payment47Region6 : Checked :=
  ⟨⟨47, 23, 573, 21, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 47, region 7 of the schedule, with height-index cap 22. -/
@[expose] def payment47Region7 : Checked :=
  ⟨⟨47, 22, 528, 22, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 47, region 8 of the schedule, with height-index cap 21. -/
@[expose] def payment47Region8 : Checked :=
  ⟨⟨47, 21, 499, 37, 1, 100000000000000000000, 68418581802800000000,
      [(46, 15, 8396515881900000000), (46, 16, 31581318197100000000),
       (46, 17, 31581318197100000000), (46, 18, 31581318197100000000),
       (46, 19, 31581318197100000000), (46, 20, 31581318197100000000),
       (46, 21, 31581318197100000000), (46, 22, 31581318197100000000),
       (46, 23, 31581318197100000000), (46, 24, 31581318197100000000),
       (46, 25, 31581318197100000000), (46, 26, 31581318197100000000),
       (46, 27, 31581318197100000000), (46, 28, 31581318197100000000),
       (46, 29, 31581318197100000000), (46, 30, 31581318197100000000),
       (46, 31, 31581318197100000000), (46, 32, 31581318197100000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 47, region 9 of the schedule, with height-index cap 20. -/
@[expose] def payment47Region9 : Checked :=
  ⟨⟨47, 20, 913, 913, 1, 100000000000000000000, 68527785248000000000,
      [(46, 2, 31472114751900000000), (46, 3, 31472114751900000000),
       (46, 4, 31472114751900000000), (46, 5, 31472114751900000000),
       (46, 6, 31472114751900000000), (46, 7, 31472114751900000000),
       (46, 8, 31472114751900000000), (46, 9, 31472114751900000000),
       (46, 10, 31472114751900000000), (46, 11, 31472114751900000000),
       (46, 12, 31472114751900000000), (46, 13, 31472114751900000000),
       (46, 14, 31472114751900000000), (46, 15, 31472114751900000000),
       (46, 16, 31472114751900000000), (46, 17, 31472114751900000000),
       (46, 18, 31472114751900000000), (46, 19, 31472114751900000000),
       (46, 20, 31472114751900000000), (46, 21, 31472114751900000000),
       (46, 22, 31472114751900000000), (46, 23, 31472114751900000000),
       (46, 24, 31472114751900000000), (46, 25, 31472114751900000000),
       (46, 26, 31472114751900000000), (46, 27, 31472114751900000000),
       (46, 28, 31472114751900000000), (46, 29, 31472114751900000000),
       (46, 30, 31472114751900000000), (46, 31, 31472114751900000000),
       (46, 32, 31472114751900000000), (46, 33, 31472114751900000000),
       (46, 34, 31472114751900000000), (46, 35, 31472114751900000000),
       (46, 36, 31472114751900000000), (46, 37, 31472114751900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 47 in the order of their scheduled regions. -/
@[expose] def row47 : List Checked :=
  [payment47Region0, payment47Region1, payment47Region2, payment47Region3, payment47Region4,
   payment47Region5, payment47Region6, payment47Region7, payment47Region8, payment47Region9]

/-- Checked payment for width 48, region 0 of the schedule, with height-index cap 29. -/
@[expose] def payment48Region0 : Checked :=
  ⟨⟨48, 29, 883, 13, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 48, region 1 of the schedule, with height-index cap 28. -/
@[expose] def payment48Region1 : Checked :=
  ⟨⟨48, 28, 826, 14, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 48, region 2 of the schedule, with height-index cap 27. -/
@[expose] def payment48Region2 : Checked :=
  ⟨⟨48, 27, 773, 17, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 48, region 3 of the schedule, with height-index cap 26. -/
@[expose] def payment48Region3 : Checked :=
  ⟨⟨48, 26, 720, 18, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 48, region 4 of the schedule, with height-index cap 25. -/
@[expose] def payment48Region4 : Checked :=
  ⟨⟨48, 25, 669, 19, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 48, region 5 of the schedule, with height-index cap 24. -/
@[expose] def payment48Region5 : Checked :=
  ⟨⟨48, 24, 620, 20, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 48, region 6 of the schedule, with height-index cap 23. -/
@[expose] def payment48Region6 : Checked :=
  ⟨⟨48, 23, 573, 21, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 48, region 7 of the schedule, with height-index cap 22. -/
@[expose] def payment48Region7 : Checked :=
  ⟨⟨48, 22, 528, 22, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 48, region 8 of the schedule, with height-index cap 21. -/
@[expose] def payment48Region8 : Checked :=
  ⟨⟨48, 21, 584, 122, 1, 100000000000000000000, 56659708531800000000,
      [(46, 1, 43340191468100000000), (46, 2, 43340191468100000000),
       (46, 3, 43340191468100000000), (46, 4, 43340191468100000000),
       (46, 5, 43340191468100000000), (46, 6, 43340191468100000000),
       (46, 7, 43340191468100000000), (46, 8, 43340191468100000000),
       (46, 9, 43340191468100000000), (46, 10, 43340191468100000000),
       (46, 12, 23002373970500000000), (48, 19, 12268891100100000000),
       (48, 20, 43340191468100000000), (48, 21, 43340191468100000000),
       (48, 22, 43340191468100000000), (48, 23, 43340191468100000000),
       (48, 24, 43340191468100000000), (48, 25, 43340191468100000000),
       (48, 26, 43340191468100000000), (48, 27, 43340191468100000000),
       (48, 28, 43340191468100000000), (48, 29, 43340191468100000000),
       (48, 30, 43340191468100000000), (48, 31, 43340191468100000000),
       (48, 32, 43340191468100000000), (48, 33, 43340191468100000000),
       (48, 34, 43340191468100000000), (48, 35, 43340191468100000000),
       (48, 36, 43340191468100000000), (48, 37, 43340191468100000000)]⟩, by decide +kernel⟩

/-- Checked payment for width 48, region 9 of the schedule, with height-index cap 20. -/
@[expose] def payment48Region9 : Checked :=
  ⟨⟨48, 20, 912, 912, 3, 100000000000000000000, 67549706460700000000,
      [(48, 9, 32450193539200000000), (48, 10, 32450193539200000000),
       (48, 11, 32450193539200000000), (48, 12, 32450193539200000000),
       (48, 13, 32450193539200000000), (48, 14, 32450193539200000000),
       (48, 15, 32450193539200000000), (48, 16, 32450193539200000000),
       (48, 17, 32450193539200000000), (48, 18, 32450193539200000000),
       (48, 19, 32450193539200000000), (48, 20, 32450193539200000000),
       (48, 21, 32450193539200000000), (48, 22, 32450193539200000000),
       (48, 23, 32450193539200000000), (48, 24, 32450193539200000000),
       (48, 25, 32450193539200000000), (48, 26, 32450193539200000000),
       (48, 27, 32450193539200000000), (48, 28, 32450193539200000000),
       (48, 29, 32450193539200000000), (48, 30, 32450193539200000000),
       (48, 31, 32450193539200000000), (48, 32, 32450193539200000000),
       (48, 33, 32450193539200000000), (48, 34, 32450193539200000000),
       (48, 35, 32450193539200000000), (48, 36, 32450193539200000000),
       (48, 37, 32450193539200000000), (48, 38, 32450193539200000000),
       (48, 39, 32450193539200000000), (48, 40, 32450193539200000000),
       (48, 41, 32450193539200000000), (48, 42, 32450193539200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 48 in the order of their scheduled regions. -/
@[expose] def row48 : List Checked :=
  [payment48Region0, payment48Region1, payment48Region2, payment48Region3, payment48Region4,
   payment48Region5, payment48Region6, payment48Region7, payment48Region8, payment48Region9]

/-- Checked payment for width 49, region 0 of the schedule, with height-index cap 29. -/
@[expose] def payment49Region0 : Checked :=
  ⟨⟨49, 29, 885, 15, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 49, region 1 of the schedule, with height-index cap 28. -/
@[expose] def payment49Region1 : Checked :=
  ⟨⟨49, 28, 828, 16, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 49, region 2 of the schedule, with height-index cap 27. -/
@[expose] def payment49Region2 : Checked :=
  ⟨⟨49, 27, 773, 17, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 49, region 3 of the schedule, with height-index cap 26. -/
@[expose] def payment49Region3 : Checked :=
  ⟨⟨49, 26, 720, 18, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 49, region 4 of the schedule, with height-index cap 25. -/
@[expose] def payment49Region4 : Checked :=
  ⟨⟨49, 25, 669, 19, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 49, region 5 of the schedule, with height-index cap 24. -/
@[expose] def payment49Region5 : Checked :=
  ⟨⟨49, 24, 622, 22, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 49, region 6 of the schedule, with height-index cap 23. -/
@[expose] def payment49Region6 : Checked :=
  ⟨⟨49, 23, 575, 23, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 49, region 7 of the schedule, with height-index cap 22. -/
@[expose] def payment49Region7 : Checked :=
  ⟨⟨49, 22, 530, 24, 1, 100000000000000000000, 100000000000000000000,
      []⟩, by decide +kernel⟩

/-- Checked payment for width 49, region 8 of the schedule, with height-index cap 21. -/
@[expose] def payment49Region8 : Checked :=
  ⟨⟨49, 21, 911, 911, 1, 100000000000000000000, 50459195966700000000,
      [(48, 5, 49540704033200000000), (48, 6, 49540704033200000000),
       (48, 7, 49540704033200000000), (48, 8, 49540704033200000000),
       (48, 9, 49540704033200000000), (48, 10, 49540704033200000000),
       (48, 11, 49540704033200000000), (48, 12, 49540704033200000000),
       (48, 13, 49540704033200000000), (48, 14, 49540704033200000000),
       (48, 15, 49540704033200000000), (48, 16, 49540704033200000000),
       (48, 17, 49540704033200000000), (48, 18, 49540704033200000000),
       (48, 19, 49540704033200000000), (48, 20, 49540704033200000000),
       (48, 21, 49540704033200000000), (48, 22, 49540704033200000000),
       (48, 23, 49540704033200000000), (48, 24, 49540704033200000000),
       (48, 25, 49540704033200000000), (48, 26, 49540704033200000000),
       (48, 27, 49540704033200000000), (48, 28, 49540704033200000000),
       (48, 29, 49540704033200000000), (48, 30, 49540704033200000000),
       (48, 31, 49540704033200000000), (48, 32, 49540704033200000000),
       (48, 33, 49540704033200000000), (48, 34, 49540704033200000000),
       (48, 35, 49540704033200000000), (48, 36, 49540704033200000000),
       (48, 37, 49540704033200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 49 in the order of their scheduled regions. -/
@[expose] def row49 : List Checked :=
  [payment49Region0, payment49Region1, payment49Region2, payment49Region3, payment49Region4,
   payment49Region5, payment49Region6, payment49Region7, payment49Region8]

end LiebAll.PricesData
