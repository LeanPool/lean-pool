/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block17

public import LeanPool.Heilbronn.Nine.SixBoundary.SideOppositeModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Side/opposite certificates, chunk 8 (2500 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundarySideOpposite.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 84 `[5, 4, 4, 3, 3, 2, 3, 4]`, split on `x - z`, `w - h`. -/
noncomputable def tree84 : Cover.Tree Split :=
  .node (.cut (v 6 - v 8) 0) [.cert (certificate3060), .node (.cut (v 9 - v 1) 0) [.cert
    (certificate3061), .cert (certificate3059)]]

theorem tree84_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 84) tree84 = true := by
  tree_decide

/-- Word 85 `[5, 4, 4, 4, 3, 2, 3, 3]`. -/
noncomputable def tree85 : Cover.Tree Split :=
  .cert (certificate3062)

theorem tree85_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 85) tree85 = true := by
  tree_decide

/-- Word 86 `[5, 4, 5, 4, 3, 2, 3, 2]`. -/
noncomputable def tree86 : Cover.Tree Split :=
  .cert (certificate3063)

theorem tree86_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 86) tree86 = true := by
  tree_decide

/-- Word 87 `[5, 5, 4, 3, 2, 1, 2, 6]`. -/
noncomputable def tree87 : Cover.Tree Split :=
  .cert (certificate3064)

theorem tree87_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 87) tree87 = true := by
  tree_decide

/-- Word 88 `[5, 5, 4, 3, 2, 2, 2, 5]`. -/
noncomputable def tree88 : Cover.Tree Split :=
  .cert (certificate3065)

theorem tree88_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 88) tree88 = true := by
  tree_decide

/-- Word 89 `[5, 5, 4, 3, 3, 2, 2, 4]`. -/
noncomputable def tree89 : Cover.Tree Split :=
  .cert (certificate3066)

theorem tree89_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 89) tree89 = true := by
  tree_decide

/-- Word 90 `[5, 5, 4, 4, 3, 2, 2, 3]`. -/
noncomputable def tree90 : Cover.Tree Split :=
  .cert (certificate3068)

theorem tree90_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 90) tree90 = true := by
  tree_decide

/-- Word 91 `[5, 5, 5, 4, 3, 2, 2, 2]`. -/
noncomputable def tree91 : Cover.Tree Split :=
  .cert (certificate3069)

theorem tree91_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 91) tree91 = true := by
  tree_decide

/-- Word 92 `[6, 5, 4, 3, 2, 1, 1, 6]`. -/
noncomputable def tree92 : Cover.Tree Split :=
  .cert (certificate3070)

theorem tree92_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 92) tree92 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundarySideOpposite.Model
