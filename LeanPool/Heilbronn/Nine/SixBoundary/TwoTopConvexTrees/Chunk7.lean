/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block29

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoTopConvexModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Convex two-top certificates, chunk 7 (466 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopConvex.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 85 `[5, 5, 4, 4, 3, 2, 2, 3]`. -/
noncomputable def tree85 : Cover.Tree Split :=
  .cert (certificate4691)

theorem tree85_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 85) tree85 = true := by
  tree_decide

/-- Word 86 `[5, 5, 5, 4, 3, 2, 2, 2]`. -/
noncomputable def tree86 : Cover.Tree Split :=
  .cert (certificate4692)

theorem tree86_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 86) tree86 = true := by
  tree_decide

/-- Word 87 `[5, 6, 5, 4, 3, 2, 2, 1]`. -/
noncomputable def tree87 : Cover.Tree Split :=
  .cert (certificate4693)

theorem tree87_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 87) tree87 = true := by
  tree_decide

/-- Word 88 `[6, 5, 4, 3, 2, 1, 1, 6]`. -/
noncomputable def tree88 : Cover.Tree Split :=
  .cert (certificate4694)

theorem tree88_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 88) tree88 = true := by
  tree_decide

/-- Word 89 `[6, 5, 4, 3, 2, 2, 1, 5]`. -/
noncomputable def tree89 : Cover.Tree Split :=
  .cert (certificate4695)

theorem tree89_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 89) tree89 = true := by
  tree_decide

/-- Word 90 `[6, 5, 4, 3, 3, 2, 1, 4]`. -/
noncomputable def tree90 : Cover.Tree Split :=
  .cert (certificate4697)

theorem tree90_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 90) tree90 = true := by
  tree_decide

/-- Word 91 `[6, 5, 4, 4, 3, 2, 1, 3]`. -/
noncomputable def tree91 : Cover.Tree Split :=
  .cert (certificate4698)

theorem tree91_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 91) tree91 = true := by
  tree_decide

/-- Word 92 `[6, 5, 5, 4, 3, 2, 1, 2]`. -/
noncomputable def tree92 : Cover.Tree Split :=
  .cert (certificate4699)

theorem tree92_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 92) tree92 = true := by
  tree_decide

/-- Word 93 `[6, 6, 5, 4, 3, 2, 1, 1]`. -/
noncomputable def tree93 : Cover.Tree Split :=
  .cert (certificate4700)

theorem tree93_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 93) tree93 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopConvex.Model
