/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block2

public import LeanPool.Heilbronn.Nine.C1.OneLower.ConvexTopModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Convex-top one-lower cover, chunk 8 (generated)

36 cells, 2593 certificate terms, checked by the kernel. -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerConvexTop.Model

open Heilbronn.CertificateData

open Cover

/-- The tree of the cell `(false, 3, 17)`. -/
noncomputable def coverTree275 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 2 7 8) [.node (.tri 3 7 8) [.cert (certificate163), .cert (certificate165)], .node
    (.tri 3 7 8) [.cert (certificate164), .cert (certificate166)]]

/-- The tree of the cell `(false, 3, 18)`. -/
noncomputable def coverTree276 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate167)

/-- The tree of the cell `(false, 3, 19)`. -/
noncomputable def coverTree277 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate168)

/-- The tree of the cell `(false, 3, 20)`. -/
noncomputable def coverTree278 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate170)

/-- The tree of the cell `(false, 3, 21)`. -/
noncomputable def coverTree279 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate171)

/-- The tree of the cell `(false, 3, 22)`. -/
noncomputable def coverTree280 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate172)

/-- The tree of the cell `(false, 3, 23)`. -/
noncomputable def coverTree281 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate173)

/-- The tree of the cell `(false, 3, 24)`. -/
noncomputable def coverTree282 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate174)

/-- The tree of the cell `(false, 3, 25)`. -/
noncomputable def coverTree283 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate175)

/-- The tree of the cell `(false, 3, 26)`. -/
noncomputable def coverTree284 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate176)

/-- The tree of the cell `(false, 3, 27)`. -/
noncomputable def coverTree285 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate177)

/-- The tree of the cell `(false, 3, 28)`. -/
noncomputable def coverTree286 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate178)

/-- The tree of the cell `(false, 3, 29)`. -/
noncomputable def coverTree287 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate179)

/-- The tree of the cell `(false, 3, 30)`. -/
noncomputable def coverTree288 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate181)

/-- The tree of the cell `(false, 3, 31)`. -/
noncomputable def coverTree289 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate182)

/-- The tree of the cell `(false, 3, 32)`. -/
noncomputable def coverTree290 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate183)

/-- The tree of the cell `(false, 4, 0)`. -/
noncomputable def coverTree291 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate192)

/-- The tree of the cell `(false, 4, 1)`. -/
noncomputable def coverTree292 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate203)

/-- The tree of the cell `(false, 4, 2)`. -/
noncomputable def coverTree293 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate213)

/-- The tree of the cell `(false, 4, 3)`. -/
noncomputable def coverTree294 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate214)

/-- The tree of the cell `(false, 4, 4)`. -/
noncomputable def coverTree295 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate215)

/-- The tree of the cell `(false, 4, 5)`. -/
noncomputable def coverTree296 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate216)

/-- The tree of the cell `(false, 4, 6)`. -/
noncomputable def coverTree297 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate217)

/-- The tree of the cell `(false, 4, 7)`. -/
noncomputable def coverTree298 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate218)

/-- The tree of the cell `(false, 4, 8)`. -/
noncomputable def coverTree299 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate219)

/-- The tree of the cell `(false, 4, 9)`. -/
noncomputable def coverTree300 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate220)

/-- The tree of the cell `(false, 4, 10)`. -/
noncomputable def coverTree301 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate193)

/-- The tree of the cell `(false, 4, 11)`. -/
noncomputable def coverTree302 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate194)

/-- The tree of the cell `(false, 4, 12)`. -/
noncomputable def coverTree303 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate195)

/-- The tree of the cell `(false, 4, 13)`. -/
noncomputable def coverTree304 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate196)

/-- The tree of the cell `(false, 4, 14)`. -/
noncomputable def coverTree305 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate197)

/-- The tree of the cell `(false, 4, 15)`. -/
noncomputable def coverTree306 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate198)

/-- The tree of the cell `(false, 4, 16)`. -/
noncomputable def coverTree307 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate199)

/-- The tree of the cell `(false, 4, 17)`. -/
noncomputable def coverTree308 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate200)

/-- The tree of the cell `(false, 4, 18)`. -/
noncomputable def coverTree309 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate201)

/-- The tree of the cell `(false, 4, 19)`. -/
noncomputable def coverTree310 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate202)

/-- The cells of chunk 8 with their trees. -/
noncomputable def chunk8 : List ((Bool × ℕ × ℕ) × Cover.Tree C1ZeroLower.Model.Split) :=
  [((false, 3, 17), coverTree275),
    ((false, 3, 18), coverTree276),
    ((false, 3, 19), coverTree277),
    ((false, 3, 20), coverTree278),
    ((false, 3, 21), coverTree279),
    ((false, 3, 22), coverTree280),
    ((false, 3, 23), coverTree281),
    ((false, 3, 24), coverTree282),
    ((false, 3, 25), coverTree283),
    ((false, 3, 26), coverTree284),
    ((false, 3, 27), coverTree285),
    ((false, 3, 28), coverTree286),
    ((false, 3, 29), coverTree287),
    ((false, 3, 30), coverTree288),
    ((false, 3, 31), coverTree289),
    ((false, 3, 32), coverTree290),
    ((false, 4, 0), coverTree291),
    ((false, 4, 1), coverTree292),
    ((false, 4, 2), coverTree293),
    ((false, 4, 3), coverTree294),
    ((false, 4, 4), coverTree295),
    ((false, 4, 5), coverTree296),
    ((false, 4, 6), coverTree297),
    ((false, 4, 7), coverTree298),
    ((false, 4, 8), coverTree299),
    ((false, 4, 9), coverTree300),
    ((false, 4, 10), coverTree301),
    ((false, 4, 11), coverTree302),
    ((false, 4, 12), coverTree303),
    ((false, 4, 13), coverTree304),
    ((false, 4, 14), coverTree305),
    ((false, 4, 15), coverTree306),
    ((false, 4, 16), coverTree307),
    ((false, 4, 17), coverTree308),
    ((false, 4, 18), coverTree309),
    ((false, 4, 19), coverTree310)]

theorem chunk8_ok : chunk8.all (fun p => checkTree ((fun k => spec k.1 k.2.1 k.2.2) p.1) [] p.2) =
    true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerConvexTop.Model
