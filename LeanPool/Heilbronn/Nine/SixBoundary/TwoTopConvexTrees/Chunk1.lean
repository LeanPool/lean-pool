/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block27
public import LeanPool.Heilbronn.Nine.CertificateData.Block28

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoTopConvexModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Convex two-top certificates, chunk 1 (2481 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopConvex.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 17 `[2, 3, 3, 5, 4, 4, 4, 3]`. -/
noncomputable def tree17 : Cover.Tree Split :=
  .cert (certificate4610)

theorem tree17_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 17) tree17 = true := by
  tree_decide

/-- Word 18 `[2, 3, 4, 5, 4, 4, 3, 3]`. -/
noncomputable def tree18 : Cover.Tree Split :=
  .cert (certificate4611)

theorem tree18_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 18) tree18 = true := by
  tree_decide

/-- Word 19 `[2, 3, 5, 5, 4, 4, 3, 2]`. -/
noncomputable def tree19 : Cover.Tree Split :=
  .cert (certificate4612)

theorem tree19_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 19) tree19 = true := by
  tree_decide

/-- Word 20 `[2, 4, 3, 5, 4, 3, 4, 3]`. -/
noncomputable def tree20 : Cover.Tree Split :=
  .cert (certificate4614)

theorem tree20_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 20) tree20 = true := by
  tree_decide

/-- Word 21 `[2, 4, 4, 5, 4, 3, 3, 3]`. -/
noncomputable def tree21 : Cover.Tree Split :=
  .cert (certificate4615)

theorem tree21_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 21) tree21 = true := by
  tree_decide

/-- Word 22 `[2, 4, 5, 5, 4, 3, 3, 2]`. -/
noncomputable def tree22 : Cover.Tree Split :=
  .cert (certificate4616)

theorem tree22_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 22) tree22 = true := by
  tree_decide

/-- Word 23 `[2, 5, 4, 5, 4, 3, 2, 3]`. -/
noncomputable def tree23 : Cover.Tree Split :=
  .cert (certificate4617)

theorem tree23_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 23) tree23 = true := by
  tree_decide

/-- Word 24 `[2, 5, 5, 5, 4, 3, 2, 2]`. -/
noncomputable def tree24 : Cover.Tree Split :=
  .cert (certificate4618)

theorem tree24_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 24) tree24 = true := by
  tree_decide

/-- Word 25 `[2, 6, 5, 5, 4, 3, 2, 1]`. -/
noncomputable def tree25 : Cover.Tree Split :=
  .cert (certificate4619)

theorem tree25_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 25) tree25 = true := by
  tree_decide

/-- Word 26 `[3, 2, 1, 3, 6, 5, 4, 4]`. -/
noncomputable def tree26 : Cover.Tree Split :=
  .cert (certificate4620)

theorem tree26_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 26) tree26 = true := by
  tree_decide

/-- Word 27 `[3, 2, 1, 4, 6, 5, 4, 3]`. -/
noncomputable def tree27 : Cover.Tree Split :=
  .cert (certificate4621)

theorem tree27_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 27) tree27 = true := by
  tree_decide

/-- Word 28 `[3, 2, 2, 3, 5, 5, 4, 4]`. -/
noncomputable def tree28 : Cover.Tree Split :=
  .cert (certificate4622)

theorem tree28_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 28) tree28 = true := by
  tree_decide

/-- Word 29 `[3, 2, 2, 4, 5, 5, 4, 3]`. -/
noncomputable def tree29 : Cover.Tree Split :=
  .cert (certificate4623)

theorem tree29_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 29) tree29 = true := by
  tree_decide

/-- Word 30 `[3, 2, 3, 3, 5, 4, 4, 4]`. -/
noncomputable def tree30 : Cover.Tree Split :=
  .cert (certificate4625)

theorem tree30_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 30) tree30 = true := by
  tree_decide

/-- Word 31, branch `l_low`. -/
noncomputable def residualTree8 : Cover.Tree Split :=
  .cert (certificate4630)

theorem res31_0_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 31 ++ [Sum.inr (res31.getD 0
    0)]) residualTree8 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopConvex.Model
