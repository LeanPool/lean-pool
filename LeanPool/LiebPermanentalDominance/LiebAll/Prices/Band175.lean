/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band135

/-! # Certified payments for widths 156 through 175 -/

public section
namespace LiebAll.PricesData

/-- Checked payment for width 156, region 0 of the schedule, with height-index cap 49. -/
@[expose] def payment156Region0 : Checked :=
  ⟨⟨156, 49, 6243, 6243, 1, 100000000000000000000, 65868231888300000000,
      [(156, 26, 34131668111600000000), (156, 71, 914668800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 156 in the order of their scheduled regions. -/
@[expose] def row156 : List Checked := [payment156Region0]

/-- Checked payment for width 157, region 0 of the schedule, with height-index cap 49. -/
@[expose] def payment157Region0 : Checked :=
  ⟨⟨157, 49, 6242, 6242, 1, 100000000000000000000, 39813404506300000000,
      [(156, 26, 1065113400000000), (156, 33, 85711900000000),
       (156, 35, 97296300000000), (156, 37, 133352900000000),
       (156, 39, 81797000000000), (156, 41, 450041500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 157 in the order of their scheduled regions. -/
@[expose] def row157 : List Checked := [payment157Region0]

/-- Checked payment for width 158, region 0 of the schedule, with height-index cap 50. -/
@[expose] def payment158Region0 : Checked :=
  ⟨⟨158, 50, 6241, 6241, 1, 100000000000000000000, 95634781419000000000,
      [(156, 5, 4365118580900000000), (156, 6, 4365118580900000000),
       (156, 7, 4365118580900000000), (156, 8, 4365118580900000000),
       (156, 9, 4365118580900000000), (156, 10, 3601414077100000000),
       (158, 30, 4365118580900000000), (158, 78, 891912700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 158 in the order of their scheduled regions. -/
@[expose] def row158 : List Checked := [payment158Region0]

/-- Checked payment for width 159, region 0 of the schedule, with height-index cap 50. -/
@[expose] def payment159Region0 : Checked :=
  ⟨⟨159, 50, 6240, 6240, 1, 100000000000000000000, 15002960569100000000,
      [(158, 26, 156797600000000), (158, 36, 75492300000000),
       (158, 40, 55275200000000), (158, 42, 46308100000000),
       (158, 44, 114698600000000), (158, 47, 156287800000000),
       (158, 50, 154499700000000), (158, 52, 377081500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 159 in the order of their scheduled regions. -/
@[expose] def row159 : List Checked := [payment159Region0]

/-- Checked payment for width 160, region 0 of the schedule, with height-index cap 50. -/
@[expose] def payment160Region0 : Checked :=
  ⟨⟨160, 50, 6239, 6239, 1, 100000000000000000000, 93296719630900000000,
      [(160, 28, 6703180369000000000), (160, 67, 880309100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 160 in the order of their scheduled regions. -/
@[expose] def row160 : List Checked := [payment160Region0]

/-- Checked payment for width 161, region 0 of the schedule, with height-index cap 51. -/
@[expose] def payment161Region0 : Checked :=
  ⟨⟨161, 51, 6238, 6238, 1, 100000000000000000000, 80870817522600000000,
      [(160, 29, 745944100000000), (160, 36, 36399000000000),
       (160, 43, 813611800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 161 in the order of their scheduled regions. -/
@[expose] def row161 : List Checked := [payment161Region0]

/-- Checked payment for width 162, region 0 of the schedule, with height-index cap 51. -/
@[expose] def payment162Region0 : Checked :=
  ⟨⟨162, 51, 6237, 6237, 1, 100000000000000000000, 76262981484100000000,
      [(160, 5, 23736918515800000000), (160, 6, 23736918515800000000),
       (160, 7, 23736918515800000000), (160, 9, 23736918515800000000),
       (160, 10, 8691741724800000000), (162, 28, 23736918515800000000),
       (162, 54, 383694400000000), (162, 64, 537184900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 162 in the order of their scheduled regions. -/
@[expose] def row162 : List Checked := [payment162Region0]

/-- Checked payment for width 163, region 0 of the schedule, with height-index cap 51. -/
@[expose] def payment163Region0 : Checked :=
  ⟨⟨163, 51, 6236, 6236, 1, 100000000000000000000, 22570048219100000000,
      [(162, 26, 2651493900000000), (162, 35, 11206800000000),
       (162, 38, 134992800000000), (162, 41, 33617900000000),
       (162, 43, 220369400000000), (162, 46, 123775000000000),
       (162, 48, 410856100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 163 in the order of their scheduled regions. -/
@[expose] def row163 : List Checked := [payment163Region0]

/-- Checked payment for width 164, region 0 of the schedule, with height-index cap 52. -/
@[expose] def payment164Region0 : Checked :=
  ⟨⟨164, 52, 6235, 6235, 1, 100000000000000000000, 50474177153600000000,
      [(162, 27, 985190600000000), (162, 34, 154428000000000),
       (164, 28, 49525722846300000000), (164, 30, 2603057528400000000),
       (164, 51, 28320600000000), (164, 70, 931829700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 164 in the order of their scheduled regions. -/
@[expose] def row164 : List Checked := [payment164Region0]

/-- Checked payment for width 165, region 0 of the schedule, with height-index cap 52. -/
@[expose] def payment165Region0 : Checked :=
  ⟨⟨165, 52, 6234, 6234, 1, 100000000000000000000, 81348697741000000000,
      [(164, 27, 20758363100000000), (164, 37, 96251300000000),
       (164, 39, 47115900000000), (164, 41, 319274600000000),
       (164, 44, 321983600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 165 in the order of their scheduled regions. -/
@[expose] def row165 : List Checked := [payment165Region0]

/-- Checked payment for width 166, region 0 of the schedule, with height-index cap 52. -/
@[expose] def payment166Region0 : Checked :=
  ⟨⟨166, 52, 6233, 6233, 1, 100000000000000000000, 78186619524000000000,
      [(164, 7, 21813280475900000000), (164, 8, 21813280475900000000),
       (164, 9, 21813280475900000000), (164, 10, 4941576309000000000),
       (166, 28, 21813280475900000000), (166, 30, 455935636400000000),
       (166, 49, 92901600000000), (166, 50, 20516200000000),
       (166, 52, 98978000000000), (166, 58, 699016100000000),
       (166, 60, 11396800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 166 in the order of their scheduled regions. -/
@[expose] def row166 : List Checked := [payment166Region0]

/-- Checked payment for width 167, region 0 of the schedule, with height-index cap 53. -/
@[expose] def payment167Region0 : Checked :=
  ⟨⟨167, 53, 6232, 6232, 1, 100000000000000000000, 20904791481100000000,
      [(166, 32, 532705500000000), (166, 40, 25596500000000),
       (166, 42, 28232700000000), (166, 44, 15624400000000),
       (166, 46, 91466400000000), (166, 49, 107765200000000),
       (166, 52, 154300900000000), (166, 55, 216322700000000),
       (166, 58, 321807800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 167 in the order of their scheduled regions. -/
@[expose] def row167 : List Checked := [payment167Region0]

/-- Checked payment for width 168, region 0 of the schedule, with height-index cap 53. -/
@[expose] def payment168Region0 : Checked :=
  ⟨⟨168, 53, 6231, 6231, 1, 100000000000000000000, 85656726866300000000,
      [(166, 9, 14343173133600000000), (166, 10, 14343173133600000000),
       (166, 11, 14343173133600000000), (166, 13, 11594616983000000000),
       (168, 28, 14343173133600000000), (168, 30, 14343173133600000000),
       (168, 70, 929256200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 168 in the order of their scheduled regions. -/
@[expose] def row168 : List Checked := [payment168Region0]

/-- Checked payment for width 169, region 0 of the schedule, with height-index cap 53. -/
@[expose] def payment169Region0 : Checked :=
  ⟨⟨169, 53, 6230, 6230, 1, 100000000000000000000, 18512930561400000000,
      [(168, 27, 2586890000000000), (168, 38, 62290100000000),
       (168, 41, 32537800000000), (168, 43, 84294700000000),
       (168, 46, 114432600000000), (168, 48, 136689300000000),
       (168, 51, 255906300000000), (168, 53, 280193300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 169 in the order of their scheduled regions. -/
@[expose] def row169 : List Checked := [payment169Region0]

/-- Checked payment for width 170, region 0 of the schedule, with height-index cap 54. -/
@[expose] def payment170Region0 : Checked :=
  ⟨⟨170, 54, 6229, 6229, 1, 100000000000000000000, 72877566201100000000,
      [(168, 13, 27122333798800000000), (168, 29, 197571800000000),
       (168, 34, 266975600000000), (170, 31, 22050786780700000000),
       (170, 53, 34413700000000), (170, 68, 917332600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 170 in the order of their scheduled regions. -/
@[expose] def row170 : List Checked := [payment170Region0]

/-- Checked payment for width 171, region 0 of the schedule, with height-index cap 54. -/
@[expose] def payment171Region0 : Checked :=
  ⟨⟨171, 54, 6228, 6228, 1, 100000000000000000000, 45881435043400000000,
      [(170, 29, 9457583700000000), (170, 39, 31375500000000),
       (170, 41, 87684400000000), (170, 44, 112397200000000),
       (170, 46, 136427300000000), (170, 49, 262685500000000),
       (170, 51, 276463200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 171 in the order of their scheduled regions. -/
@[expose] def row171 : List Checked := [payment171Region0]

/-- Checked payment for width 172, region 0 of the schedule, with height-index cap 54. -/
@[expose] def payment172Region0 : Checked :=
  ⟨⟨172, 54, 6227, 6227, 1, 100000000000000000000, 21761654171300000000,
      [(170, 10, 49196367776000000000), (170, 28, 153319300000000),
       (170, 32, 154317000000000), (170, 35, 476287700000000),
       (172, 30, 4212713048400000000), (172, 50, 12171100000000),
       (172, 82, 978281400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 172 in the order of their scheduled regions. -/
@[expose] def row172 : List Checked := [payment172Region0]

/-- Checked payment for width 173, region 0 of the schedule, with height-index cap 55. -/
@[expose] def payment173Region0 : Checked :=
  ⟨⟨173, 55, 6226, 6226, 1, 100000000000000000000, 99994285026300000000,
      [(172, 32, 5614973600000000), (172, 43, 243948500000000),
       (172, 47, 239635400000000), (172, 49, 240364200000000),
       (172, 55, 121680700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 173 in the order of their scheduled regions. -/
@[expose] def row173 : List Checked := [payment173Region0]

/-- Checked payment for width 174, region 0 of the schedule, with height-index cap 55. -/
@[expose] def payment174Region0 : Checked :=
  ⟨⟨174, 55, 6225, 6225, 1, 100000000000000000000, 78211243813900000000,
      [(172, 11, 21788656186000000000), (172, 12, 21788656186000000000),
       (172, 13, 21788656186000000000), (172, 14, 21788656186000000000),
       (172, 16, 2003021870300000000), (172, 32, 228462200000000),
       (174, 31, 21788656186000000000), (174, 33, 90658646900000000),
       (174, 52, 34587600000000), (174, 65, 917698800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 174 in the order of their scheduled regions. -/
@[expose] def row174 : List Checked := [payment174Region0]

/-- Checked payment for width 175, region 0 of the schedule, with height-index cap 55. -/
@[expose] def payment175Region0 : Checked :=
  ⟨⟨175, 55, 6224, 6224, 1, 100000000000000000000, 61703762170300000000,
      [(174, 28, 196128652800000000), (174, 41, 55363300000000),
       (174, 48, 242505300000000), (174, 96, 513944500000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 175 in the order of their scheduled regions. -/
@[expose] def row175 : List Checked := [payment175Region0]

end LiebAll.PricesData
