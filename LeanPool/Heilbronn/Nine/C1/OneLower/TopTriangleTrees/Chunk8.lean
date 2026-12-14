/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block7

public import LeanPool.Heilbronn.Nine.C1.OneLower.TopTriangleModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Top-triangle one-lower cover, chunk 8 (generated)

54 cells, 1761 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerTopTriangle.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(2, 3, 7)`. -/
noncomputable def coverTree275 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate988)

/-- The tree of the cell `(2, 3, 8)`. -/
noncomputable def coverTree276 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate989)

/-- The tree of the cell `(2, 3, 15)`. -/
noncomputable def coverTree277 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate951)

/-- The tree of the cell `(3, 0, 1)`. -/
noncomputable def coverTree278 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate995)

/-- The tree of the cell `(3, 0, 2)`. -/
noncomputable def coverTree279 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate996)

/-- The tree of the cell `(3, 0, 5)`. -/
noncomputable def coverTree280 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate997)

/-- The tree of the cell `(3, 0, 6)`. -/
noncomputable def coverTree281 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate998)

/-- The tree of the cell `(3, 0, 7)`. -/
noncomputable def coverTree282 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate999)

/-- The tree of the cell `(3, 0, 8)`. -/
noncomputable def coverTree283 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1000)

/-- The tree of the cell `(3, 0, 9)`. -/
noncomputable def coverTree284 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1001)

/-- The tree of the cell `(3, 0, 10)`. -/
noncomputable def coverTree285 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate990)

/-- The tree of the cell `(3, 0, 11)`. -/
noncomputable def coverTree286 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate991)

/-- The tree of the cell `(3, 0, 12)`. -/
noncomputable def coverTree287 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate992)

/-- The tree of the cell `(3, 0, 13)`. -/
noncomputable def coverTree288 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate993)

/-- The tree of the cell `(3, 0, 14)`. -/
noncomputable def coverTree289 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate994)

/-- The tree of the cell `(3, 1, 0)`. -/
noncomputable def coverTree290 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1002)

/-- The tree of the cell `(3, 1, 1)`. -/
noncomputable def coverTree291 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1008)

/-- The tree of the cell `(3, 1, 2)`. -/
noncomputable def coverTree292 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1009)

/-- The tree of the cell `(3, 1, 3)`. -/
noncomputable def coverTree293 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1010)

/-- The tree of the cell `(3, 1, 4)`. -/
noncomputable def coverTree294 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1011)

/-- The tree of the cell `(3, 1, 5)`. -/
noncomputable def coverTree295 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1012)

/-- The tree of the cell `(3, 1, 6)`. -/
noncomputable def coverTree296 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1013)

/-- The tree of the cell `(3, 1, 7)`. -/
noncomputable def coverTree297 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1014)

/-- The tree of the cell `(3, 1, 8)`. -/
noncomputable def coverTree298 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1015)

/-- The tree of the cell `(3, 1, 9)`. -/
noncomputable def coverTree299 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1016)

/-- The tree of the cell `(3, 1, 10)`. -/
noncomputable def coverTree300 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1003)

/-- The tree of the cell `(3, 1, 11)`. -/
noncomputable def coverTree301 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1004)

/-- The tree of the cell `(3, 1, 12)`. -/
noncomputable def coverTree302 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1005)

/-- The tree of the cell `(3, 1, 13)`. -/
noncomputable def coverTree303 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1006)

/-- The tree of the cell `(3, 1, 14)`. -/
noncomputable def coverTree304 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1007)

/-- The tree of the cell `(3, 2, 0)`. -/
noncomputable def coverTree305 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1017)

/-- The tree of the cell `(3, 2, 1)`. -/
noncomputable def coverTree306 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1022)

/-- The tree of the cell `(3, 2, 2)`. -/
noncomputable def coverTree307 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1023)

/-- The tree of the cell `(3, 2, 3)`. -/
noncomputable def coverTree308 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1024)

/-- The tree of the cell `(3, 2, 4)`. -/
noncomputable def coverTree309 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1025)

/-- The tree of the cell `(3, 2, 5)`. -/
noncomputable def coverTree310 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1026)

/-- The tree of the cell `(3, 2, 6)`. -/
noncomputable def coverTree311 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1027)

/-- The tree of the cell `(3, 2, 7)`. -/
noncomputable def coverTree312 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1028)

/-- The tree of the cell `(3, 2, 8)`. -/
noncomputable def coverTree313 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1029)

/-- The tree of the cell `(3, 2, 10)`. -/
noncomputable def coverTree314 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1018)

/-- The tree of the cell `(3, 2, 11)`. -/
noncomputable def coverTree315 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1019)

/-- The tree of the cell `(3, 2, 13)`. -/
noncomputable def coverTree316 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1020)

/-- The tree of the cell `(3, 2, 14)`. -/
noncomputable def coverTree317 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1021)

/-- The tree of the cell `(3, 3, 0)`. -/
noncomputable def coverTree318 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1030)

/-- The tree of the cell `(3, 3, 1)`. -/
noncomputable def coverTree319 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1032)

/-- The tree of the cell `(3, 3, 2)`. -/
noncomputable def coverTree320 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1033)

/-- The tree of the cell `(3, 3, 3)`. -/
noncomputable def coverTree321 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1034)

/-- The tree of the cell `(3, 3, 4)`. -/
noncomputable def coverTree322 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1035)

/-- The tree of the cell `(3, 3, 5)`. -/
noncomputable def coverTree323 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1036)

/-- The tree of the cell `(3, 3, 6)`. -/
noncomputable def coverTree324 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1037)

/-- The tree of the cell `(3, 3, 7)`. -/
noncomputable def coverTree325 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1038)

/-- The tree of the cell `(3, 3, 8)`. -/
noncomputable def coverTree326 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1039)

/-- The tree of the cell `(3, 3, 9)`. -/
noncomputable def coverTree327 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1040)

/-- The tree of the cell `(3, 3, 12)`. -/
noncomputable def coverTree328 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate1031)

/-- The cells of chunk 8 with their trees. -/
noncomputable def chunk8 : List ((ℕ × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((2, 3, 7), coverTree275),
    ((2, 3, 8), coverTree276),
    ((2, 3, 15), coverTree277),
    ((3, 0, 1), coverTree278),
    ((3, 0, 2), coverTree279),
    ((3, 0, 5), coverTree280),
    ((3, 0, 6), coverTree281),
    ((3, 0, 7), coverTree282),
    ((3, 0, 8), coverTree283),
    ((3, 0, 9), coverTree284),
    ((3, 0, 10), coverTree285),
    ((3, 0, 11), coverTree286),
    ((3, 0, 12), coverTree287),
    ((3, 0, 13), coverTree288),
    ((3, 0, 14), coverTree289),
    ((3, 1, 0), coverTree290),
    ((3, 1, 1), coverTree291),
    ((3, 1, 2), coverTree292),
    ((3, 1, 3), coverTree293),
    ((3, 1, 4), coverTree294),
    ((3, 1, 5), coverTree295),
    ((3, 1, 6), coverTree296),
    ((3, 1, 7), coverTree297),
    ((3, 1, 8), coverTree298),
    ((3, 1, 9), coverTree299),
    ((3, 1, 10), coverTree300),
    ((3, 1, 11), coverTree301),
    ((3, 1, 12), coverTree302),
    ((3, 1, 13), coverTree303),
    ((3, 1, 14), coverTree304),
    ((3, 2, 0), coverTree305),
    ((3, 2, 1), coverTree306),
    ((3, 2, 2), coverTree307),
    ((3, 2, 3), coverTree308),
    ((3, 2, 4), coverTree309),
    ((3, 2, 5), coverTree310),
    ((3, 2, 6), coverTree311),
    ((3, 2, 7), coverTree312),
    ((3, 2, 8), coverTree313),
    ((3, 2, 10), coverTree314),
    ((3, 2, 11), coverTree315),
    ((3, 2, 13), coverTree316),
    ((3, 2, 14), coverTree317),
    ((3, 3, 0), coverTree318),
    ((3, 3, 1), coverTree319),
    ((3, 3, 2), coverTree320),
    ((3, 3, 3), coverTree321),
    ((3, 3, 4), coverTree322),
    ((3, 3, 5), coverTree323),
    ((3, 3, 6), coverTree324),
    ((3, 3, 7), coverTree325),
    ((3, 3, 8), coverTree326),
    ((3, 3, 9), coverTree327),
    ((3, 3, 12), coverTree328)]

theorem chunk8_ok : chunk8.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerTopTriangle.Model
