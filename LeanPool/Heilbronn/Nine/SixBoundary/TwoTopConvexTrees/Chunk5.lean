/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/
module

-- Modified for Lean Pool from vltanh/lean4-heilbronn.

public import LeanPool.Heilbronn.Nine.CertificateData.Block28

public import LeanPool.Heilbronn.Nine.SixBoundary.TwoTopConvexModel
public import LeanPool.Heilbronn.Common.DataReader

/-! # Convex two-top certificates, chunk 5 (2415 certificate terms; generated) -/

@[expose] public section

namespace Heilbronn.Nine.SixBoundaryTwoTopConvex.Model

open Heilbronn.CertificateData

open Cert Cert.Expr Cover SixRadial

/-- Word 61 `[4, 4, 3, 3, 2, 3, 4, 5]`. -/
noncomputable def tree61 : Cover.Tree Split :=
  .cert (certificate4664)

theorem tree61_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 61) tree61 = true := by
  tree_decide

/-- Word 62 `[4, 4, 3, 3, 3, 3, 4, 4]`. -/
noncomputable def tree62 : Cover.Tree Split :=
  .cert (certificate4665)

theorem tree62_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 62) tree62 = true := by
  tree_decide

/-- Word 63 `[4, 4, 3, 4, 3, 3, 4, 3]`. -/
noncomputable def tree63 : Cover.Tree Split :=
  .cert (certificate4666)

theorem tree63_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 63) tree63 = true := by
  tree_decide

/-- Word 64 `[4, 4, 4, 3, 2, 3, 3, 5]`. -/
noncomputable def tree64 : Cover.Tree Split :=
  .cert (certificate4667)

theorem tree64_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 64) tree64 = true := by
  tree_decide

/-- Word 65 `[4, 4, 4, 3, 3, 3, 3, 4]`. -/
noncomputable def tree65 : Cover.Tree Split :=
  .cert (certificate4668)

theorem tree65_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 65) tree65 = true := by
  tree_decide

/-- Word 66 `[4, 4, 4, 4, 3, 3, 3, 3]`, split on `x` at `1/2`. -/
noncomputable def tree66 : Cover.Tree Split :=
  .node (.cut (v 10) (1 / 2)) [.cert (certificate4670), .cert (certificate4669)]

theorem tree66_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 66) tree66 = true := by
  tree_decide

/-- Word 67 `[4, 4, 5, 4, 3, 3, 3, 2]`. -/
noncomputable def tree67 : Cover.Tree Split :=
  .cert (certificate4671)

theorem tree67_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 67) tree67 = true := by
  tree_decide

/-- Word 68 `[4, 5, 4, 3, 2, 3, 2, 5]`. -/
noncomputable def tree68 : Cover.Tree Split :=
  .cert (certificate4672)

theorem tree68_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 68) tree68 = true := by
  tree_decide

/-- Word 69 `[4, 5, 4, 3, 3, 3, 2, 4]`. -/
noncomputable def tree69 : Cover.Tree Split :=
  .cert (certificate4673)

theorem tree69_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 69) tree69 = true := by
  tree_decide

/-- Word 70 `[4, 5, 4, 4, 3, 3, 2, 3]`. -/
noncomputable def tree70 : Cover.Tree Split :=
  .cert (certificate4675)

theorem tree70_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 70) tree70 = true := by
  tree_decide

/-- Word 71 `[4, 5, 5, 4, 3, 3, 2, 2]`. -/
noncomputable def tree71 : Cover.Tree Split :=
  .cert (certificate4676)

theorem tree71_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 71) tree71 = true := by
  tree_decide

/-- Word 72 `[4, 6, 5, 4, 3, 3, 2, 1]`. -/
noncomputable def tree72 : Cover.Tree Split :=
  .cert (certificate4677)

theorem tree72_ok : checkTree (pkg.spec Pkg.noClosed) (leafFacts 72) tree72 = true := by
  tree_decide

end Heilbronn.Nine.SixBoundaryTwoTopConvex.Model
