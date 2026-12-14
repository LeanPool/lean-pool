/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block4
public import LeanPool.Heilbronn.Nine.CertificateData.Block5

public import LeanPool.Heilbronn.Nine.C1.OneLower.RightPairModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # The right-pair sign trees

Kernel checks of the seven case trees (1525 terms). -/

@[expose] public section

namespace Heilbronn.Nine.C1OneLowerRightPair.Model

open Heilbronn.CertificateData

open Cover C1OneLower

/-- The sign tree of the case [upper, 0, 0]. -/
noncomputable def coverTree5 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 5 6 8) [.node (.tri 3 6 8) [.cert (certificate367), .node (.tri 0 7 8) [.node (.tri
    4 5 6) [.cert (certificate368), .cert (certificate369)], .cert (certificate370)]], .node (.tri
    0 7 8) [.cert (certificate371), .cert (certificate372)]]

theorem tree_upper_0_0_ok : checkTree (spec false 0 0) [] coverTree5 = true := by
  tree_decide

/-- The sign tree of the case [upper, 0, 1]. -/
noncomputable def coverTree7 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate373)

theorem tree_upper_0_1_ok : checkTree (spec false 0 1) [] coverTree7 = true := by
  tree_decide

/-- The sign tree of the case [upper, 0, 2]. -/
noncomputable def coverTree9 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate374)

theorem tree_upper_0_2_ok : checkTree (spec false 0 2) [] coverTree9 = true := by
  tree_decide

/-- The sign tree of the case [upper, 1, 0]. -/
noncomputable def coverTree47 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 5 6 8) [.cert (certificate375), .cert (certificate376)]

theorem tree_upper_1_0_ok : checkTree (spec false 1 0) [] coverTree47 = true := by
  tree_decide

/-- The sign tree of the case [upper, 1, 1]. -/
noncomputable def coverTree49 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 4 5 6) [.cert (certificate377), .cert (certificate378)]

theorem tree_upper_1_1_ok : checkTree (spec false 1 1) [] coverTree49 = true := by
  tree_decide

/-- The sign tree of the case [top, 0, 0]. -/
noncomputable def coverTree4 : Cover.Tree C1ZeroLower.Model.Split :=
  .node (.tri 4 5 6) [.cert (certificate379), .cert (certificate380)]

theorem tree_top_0_0_ok : checkTree (spec true 0 0) [] coverTree4 = true := by
  tree_decide

/-- The sign tree of the case [top, 1, 0]. -/
noncomputable def coverTree46 : Cover.Tree C1ZeroLower.Model.Split :=
  .cert (certificate381)

theorem tree_top_1_0_ok : checkTree (spec true 1 0) [] coverTree46 = true := by
  tree_decide

end Heilbronn.Nine.C1OneLowerRightPair.Model
