/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Prices.Band155

/-! # Certified payments for widths 176 through 195 -/

public section
namespace LiebAll.PricesData

/-- Checked payment for width 176, region 0 of the schedule, with height-index cap 56. -/
@[expose] def payment176Region0 : Checked :=
  ⟨⟨176, 56, 6223, 6223, 1, 100000000000000000000, 99469892270200000000,
      [(174, 14, 530007729700000000), (174, 15, 530007729700000000),
       (174, 16, 530007729700000000), (174, 18, 530007729700000000),
       (174, 21, 530007729700000000), (174, 28, 172122400000000),
       (174, 36, 173336000000000), (176, 32, 530007729700000000),
       (176, 35, 530007729700000000), (176, 53, 28474500000000),
       (176, 55, 31854900000000), (176, 62, 292315200000000),
       (176, 69, 173413200000000), (176, 76, 193816900000000),
       (176, 87, 246269000000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 176 in the order of their scheduled regions. -/
@[expose] def row176 : List Checked := [payment176Region0]

/-- Checked payment for width 177, region 0 of the schedule, with height-index cap 56. -/
@[expose] def payment177Region0 : Checked :=
  ⟨⟨177, 56, 6222, 6222, 1, 100000000000000000000, 99985775738800000000,
      [(176, 33, 14124261100000000), (176, 43, 168171000000000),
       (176, 46, 201750300000000), (176, 48, 248034000000000),
       (176, 59, 160906400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 177 in the order of their scheduled regions. -/
@[expose] def row177 : List Checked := [payment177Region0]

/-- Checked payment for width 178, region 0 of the schedule, with height-index cap 56. -/
@[expose] def payment178Region0 : Checked :=
  ⟨⟨178, 56, 6221, 6221, 1, 100000000000000000000, 27180673960600000000,
      [(176, 13, 48717940053200000000), (176, 31, 113754800000000),
       (176, 35, 414572900000000), (176, 42, 207534400000000),
       (178, 31, 3827223586000000000), (178, 51, 15028200000000),
       (178, 54, 17564000000000), (178, 56, 21720900000000),
       (178, 58, 32009100000000), (178, 73, 908239700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 178 in the order of their scheduled regions. -/
@[expose] def row178 : List Checked := [payment178Region0]

/-- Checked payment for width 179, region 0 of the schedule, with height-index cap 57. -/
@[expose] def payment179Region0 : Checked :=
  ⟨⟨179, 57, 6220, 6220, 1, 100000000000000000000, 99899128412100000000,
      [(178, 35, 100771587800000000), (178, 48, 186532800000000),
       (178, 80, 520619300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 179 in the order of their scheduled regions. -/
@[expose] def row179 : List Checked := [payment179Region0]

/-- Checked payment for width 180, region 0 of the schedule, with height-index cap 57. -/
@[expose] def payment180Region0 : Checked :=
  ⟨⟨180, 57, 6219, 6219, 1, 100000000000000000000, 36875589541800000000,
      [(178, 15, 63124310458100000000), (178, 16, 3756075003700000000),
       (178, 34, 160529500000000), (178, 36, 84856100000000),
       (178, 38, 359359400000000), (178, 44, 96008600000000),
       (180, 33, 6973100293600000000), (180, 54, 11615900000000),
       (180, 56, 18353600000000), (180, 77, 957449200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 180 in the order of their scheduled regions. -/
@[expose] def row180 : List Checked := [payment180Region0]

/-- Checked payment for width 181, region 0 of the schedule, with height-index cap 57. -/
@[expose] def payment181Region0 : Checked :=
  ⟨⟨181, 57, 6218, 6218, 1, 100000000000000000000, 99730790530600000000,
      [(180, 32, 269109469300000000), (180, 45, 196988100000000),
       (180, 48, 322771100000000), (180, 71, 123359400000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 181 in the order of their scheduled regions. -/
@[expose] def row181 : List Checked := [payment181Region0]

/-- Checked payment for width 182, region 0 of the schedule, with height-index cap 58. -/
@[expose] def payment182Region0 : Checked :=
  ⟨⟨182, 58, 6217, 6217, 1, 100000000000000000000, 62996494726200000000,
      [(180, 16, 29722552657500000000), (180, 34, 151379700000000),
       (180, 36, 13349300000000), (180, 38, 444619100000000),
       (180, 43, 88316600000000), (182, 33, 8898541417600000000),
       (182, 57, 3316400000000), (182, 59, 17410100000000),
       (182, 61, 39499100000000), (182, 81, 891154100000000),
       (182, 99, 36439200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 182 in the order of their scheduled regions. -/
@[expose] def row182 : List Checked := [payment182Region0]

/-- Checked payment for width 183, region 0 of the schedule, with height-index cap 58. -/
@[expose] def payment183Region0 : Checked :=
  ⟨⟨183, 58, 6216, 6216, 1, 100000000000000000000, 96911384833300000000,
      [(182, 31, 3088515166600000000), (182, 54, 700992700000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 183 in the order of their scheduled regions. -/
@[expose] def row183 : List Checked := [payment183Region0]

/-- Checked payment for width 184, region 0 of the schedule, with height-index cap 58. -/
@[expose] def payment184Region0 : Checked :=
  ⟨⟨184, 58, 6215, 6215, 1, 100000000000000000000, 97195377972400000000,
      [(182, 14, 2804522027500000000), (182, 15, 2804522027500000000),
       (182, 17, 2804522027500000000), (182, 26, 7365478600000000),
       (182, 37, 171607900000000), (184, 35, 2804522027500000000),
       (184, 66, 953170900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 184 in the order of their scheduled regions. -/
@[expose] def row184 : List Checked := [payment184Region0]

/-- Checked payment for width 185, region 0 of the schedule, with height-index cap 59. -/
@[expose] def payment185Region0 : Checked :=
  ⟨⟨185, 59, 6214, 6214, 1, 100000000000000000000, 65224123146800000000,
      [(184, 34, 548893055300000000), (184, 50, 102621300000000),
       (184, 96, 745764600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 185 in the order of their scheduled regions. -/
@[expose] def row185 : List Checked := [payment185Region0]

/-- Checked payment for width 186, region 0 of the schedule, with height-index cap 59. -/
@[expose] def payment186Region0 : Checked :=
  ⟨⟨186, 59, 6213, 6213, 1, 100000000000000000000, 45363304200200000000,
      [(184, 16, 21730535532100000000), (184, 34, 119584500000000),
       (184, 36, 127607900000000), (184, 40, 477116200000000),
       (184, 44, 59123800000000), (186, 35, 175394095800000000),
       (186, 52, 6084000000000), (186, 54, 7856100000000),
       (186, 81, 662362300000000), (186, 96, 323312200000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 186 in the order of their scheduled regions. -/
@[expose] def row186 : List Checked := [payment186Region0]

/-- Checked payment for width 187, region 0 of the schedule, with height-index cap 59. -/
@[expose] def payment187Region0 : Checked :=
  ⟨⟨187, 59, 6212, 6212, 1, 100000000000000000000, 99953795071500000000,
      [(186, 31, 46104928400000000), (186, 46, 334213100000000),
       (186, 101, 542763600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 187 in the order of their scheduled regions. -/
@[expose] def row187 : List Checked := [payment187Region0]

/-- Checked payment for width 188, region 0 of the schedule, with height-index cap 60. -/
@[expose] def payment188Region0 : Checked :=
  ⟨⟨188, 60, 6211, 6211, 1, 100000000000000000000, 89125083332200000000,
      [(186, 32, 358160700000000), (186, 36, 162817900000000),
       (186, 42, 466776200000000), (188, 35, 246831054000000000),
       (188, 52, 5840200000000), (188, 54, 9164700000000),
       (188, 76, 983360600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 188 in the order of their scheduled regions. -/
@[expose] def row188 : List Checked := [payment188Region0]

/-- Checked payment for width 189, region 0 of the schedule, with height-index cap 60. -/
@[expose] def payment189Region0 : Checked :=
  ⟨⟨189, 60, 6210, 6210, 1, 100000000000000000000, 99992886672800000000,
      [(188, 29, 7013327100000000), (188, 30, 7013327100000000),
       (188, 31, 7013327100000000), (188, 32, 7013327100000000),
       (188, 33, 7013327100000000), (188, 34, 7013327100000000),
       (188, 38, 7013327100000000), (188, 48, 104304400000000),
       (188, 50, 118437400000000), (188, 52, 127665300000000),
       (188, 54, 307299400000000), (188, 66, 167475100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 189 in the order of their scheduled regions. -/
@[expose] def row189 : List Checked := [payment189Region0]

/-- Checked payment for width 190, region 0 of the schedule, with height-index cap 60. -/
@[expose] def payment190Region0 : Checked :=
  ⟨⟨190, 60, 6209, 6209, 1, 100000000000000000000, 97065472713500000000,
      [(188, 17, 2934427286400000000), (188, 19, 1916122332500000000),
       (188, 36, 519365400000000), (190, 31, 2934427286400000000),
       (190, 51, 19401400000000), (190, 87, 976270300000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 190 in the order of their scheduled regions. -/
@[expose] def row190 : List Checked := [payment190Region0]

/-- Checked payment for width 191, region 0 of the schedule, with height-index cap 61. -/
@[expose] def payment191Region0 : Checked :=
  ⟨⟨191, 61, 6208, 6208, 1, 100000000000000000000, 11175545764900000000,
      [(188, 6, 88824354235000000000), (188, 28, 127871400000000),
       (188, 43, 673590500000000), (190, 33, 927710500600000000),
       (190, 52, 14669900000000), (190, 87, 972591800000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 191 in the order of their scheduled regions. -/
@[expose] def row191 : List Checked := [payment191Region0]

/-- Checked payment for width 192, region 0 of the schedule, with height-index cap 61. -/
@[expose] def payment192Region0 : Checked :=
  ⟨⟨192, 61, 6207, 6207, 1, 100000000000000000000, 97835844093900000000,
      [(190, 27, 13838863900000000), (190, 36, 192636200000000),
       (190, 39, 255040800000000), (190, 40, 145692800000000),
       (192, 31, 2164055906000000000), (192, 62, 174449800000000),
       (192, 69, 302721100000000), (192, 94, 524522900000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 192 in the order of their scheduled regions. -/
@[expose] def row192 : List Checked := [payment192Region0]

/-- Checked payment for width 193, region 0 of the schedule, with height-index cap 61. -/
@[expose] def payment193Region0 : Checked :=
  ⟨⟨193, 61, 6206, 6206, 1, 100000000000000000000, 95199285047100000000,
      [(192, 31, 4800614952800000000), (192, 34, 4800614952800000000),
       (192, 51, 61885600000000), (192, 53, 374299400000000),
       (192, 58, 231497600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 193 in the order of their scheduled regions. -/
@[expose] def row193 : List Checked := [payment193Region0]

/-- Checked payment for width 194, region 0 of the schedule, with height-index cap 61. -/
@[expose] def payment194Region0 : Checked :=
  ⟨⟨194, 61, 6205, 6205, 1, 100000000000000000000, 98892133856700000000,
      [(192, 16, 1107766143200000000), (192, 17, 121680931200000000),
       (192, 32, 435102300000000), (192, 38, 283282200000000),
       (194, 32, 1107331040800000000), (194, 77, 996039600000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 194 in the order of their scheduled regions. -/
@[expose] def row194 : List Checked := [payment194Region0]

/-- Checked payment for width 195, region 0 of the schedule, with height-index cap 62. -/
@[expose] def payment195Region0 : Checked :=
  ⟨⟨195, 62, 6204, 6204, 1, 100000000000000000000, 90561106236800000000,
      [(194, 33, 9438793763100000000), (194, 91, 814213100000000)]⟩, by decide +kernel⟩

/-- Checked payments for width 195 in the order of their scheduled regions. -/
@[expose] def row195 : List Checked := [payment195Region0]

end LiebAll.PricesData
